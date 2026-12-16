"""WeakMemCert v1.0.0 — Read-Only Rust & C++20 Atomic Protocol Source Extractor.

Parses `std::sync::atomic` (Rust) and `<atomic>` (C++20) memory operations strictly
read-only (0 writes to audited source repositories), extracts a faithful WeakMemCert
execution graph + configurable repair slots, and checks SC-robustness & minimal repair
across all target prefix-closed KAT models.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from pathlib import Path

from weakmemcert.ir import (
    CheckVerdict,
    Event,
    ExecGraph,
    FenceKind,
    MemOrder,
    ModelKind,
    OpKind,
    RepairSlot,
    eval_kat_graph_py,
)
from weakmemcert.z3_synth import SynthesisResult, synthesize_minimal_fences_z3

# Canonical read-only mirror of the dual-atomic generation/sequence handshake pattern
# used when auditing in offline CI environments without external workspace siblings.
SYNTHETIC_KEYMEND_HANDSHAKE_RS = """\
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

static CLIPBOARD_RESTORE_GEN: AtomicU64 = AtomicU64::new(0);
static LAST_KEYMEND_CLIP_SEQ: AtomicU32 = AtomicU32::new(0);

pub fn restore_producer(seq_after_write: u32) -> u64 {
    let my_gen = CLIPBOARD_RESTORE_GEN.fetch_add(1, Ordering::AcqRel).wrapping_add(1);
    LAST_KEYMEND_CLIP_SEQ.store(seq_after_write, Ordering::Release);
    let _check = CLIPBOARD_RESTORE_GEN.load(Ordering::Acquire);
    my_gen
}

pub fn restore_consumer(expected_seq: u32) -> (u32, u64) {
    let seq = LAST_KEYMEND_CLIP_SEQ.load(Ordering::Acquire);
    let _cas = LAST_KEYMEND_CLIP_SEQ.compare_exchange(
        expected_seq,
        0,
        Ordering::AcqRel,
        Ordering::Acquire,
    );
    let gen = CLIPBOARD_RESTORE_GEN.load(Ordering::Acquire);
    (seq, gen)
}
"""


@dataclass(frozen=True)
class ExtractedAtomicOp:
    line_no: int
    symbol: str
    method: str
    kind: OpKind
    order: MemOrder
    fail_order: MemOrder | None = None
    fence_kind: FenceKind = FenceKind.NONE


@dataclass(frozen=True)
class ExtractedProtocol:
    source_name: str
    language: str
    source_sha256: str
    symbols: tuple[str, ...]
    operations: tuple[ExtractedAtomicOp, ...]
    has_non_atomic_shared_access: bool
    protocol_pattern: str
    graph: ExecGraph
    repair_slots: tuple[RepairSlot, ...]


@dataclass(frozen=True)
class SourceAuditReport:
    source_name: str
    language: str
    source_sha256: str
    protocol_pattern: str
    symbols: tuple[str, ...]
    operation_count: int
    has_non_atomic_shared_access: bool
    all_models_robust: bool
    per_model: dict[str, dict[str, object]]
    extracted_graph: ExecGraph
    repair_slots: tuple[RepairSlot, ...]


_RUST_ORD_MAP: dict[str, MemOrder] = {
    "Relaxed": MemOrder.RELAXED,
    "Acquire": MemOrder.ACQUIRE,
    "Release": MemOrder.RELEASE,
    "AcqRel": MemOrder.ACQ_REL,
    "SeqCst": MemOrder.SEQ_CST,
}

_CPP_ORD_MAP: dict[str, MemOrder] = {
    "memory_order_relaxed": MemOrder.RELAXED,
    "memory_order_consume": MemOrder.ACQUIRE,
    "memory_order_acquire": MemOrder.ACQUIRE,
    "memory_order_release": MemOrder.RELEASE,
    "memory_order_acq_rel": MemOrder.ACQ_REL,
    "memory_order_seq_cst": MemOrder.SEQ_CST,
    "relaxed": MemOrder.RELAXED,
    "acquire": MemOrder.ACQUIRE,
    "release": MemOrder.RELEASE,
    "acq_rel": MemOrder.ACQ_REL,
    "seq_cst": MemOrder.SEQ_CST,
}

_RUST_STATIC_ATOMIC_RE = re.compile(
    r"\b(?:pub\s+)?static\s+([A-Z0-9_]+)\s*:\s*Atomic(?:Bool|I8|U8|I16|U16|I32|U32|I64|U64|Isize|Usize|Ptr)\b"
)
_RUST_STATIC_MUT_RE = re.compile(r"\bstatic\s+mut\s+([A-Za-z0-9_]+)\b")
_RUST_CALL_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*"
    r"(load|store|fetch_add|fetch_sub|swap|compare_exchange|compare_exchange_weak)\s*\(([^;{}]*?)\)",
    re.DOTALL,
)
_RUST_ORD_RE = re.compile(r"Ordering::(Relaxed|Acquire|Release|AcqRel|SeqCst)")
_RUST_FENCE_RE = re.compile(r"\bfence\s*\(\s*Ordering::(Acquire|Release|AcqRel|SeqCst)\s*\)")

_CPP_ATOMIC_DECL_RE = re.compile(r"std::atomic\s*<[^>]+>\s+([A-Za-z_][A-Za-z0-9_]*)")
_CPP_CALL_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*"
    r"(load|store|fetch_add|fetch_sub|exchange|compare_exchange_strong|compare_exchange_weak)"
    r"\s*\(([^;{}]*?)\)",
    re.DOTALL,
)
_CPP_ORD_RE = re.compile(
    r"std::memory_order(?:_|::)(relaxed|consume|acquire|release|acq_rel|seq_cst)"
)
_CPP_FENCE_RE = re.compile(
    r"std::atomic_thread_fence\s*\(\s*std::memory_order(?:_|::)"
    r"(acquire|release|acq_rel|seq_cst)\s*\)"
)


def _line_number_of_offset(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _strip_comments(source: str) -> str:
    # Preserve newlines so line numbers stay accurate.
    def _repl(match: re.Match[str]) -> str:
        s = match.group(0)
        return "\n" * s.count("\n")

    no_block = re.sub(r"/\*.*?\*/", _repl, source, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def _order_to_fence(o: MemOrder) -> FenceKind:
    if o == MemOrder.SEQ_CST:
        return FenceKind.SC_FENCE
    if o == MemOrder.ACQ_REL:
        return FenceKind.MFENCE
    if o == MemOrder.RELEASE:
        return FenceKind.SFENCE
    if o == MemOrder.ACQUIRE:
        return FenceKind.LFENCE
    return FenceKind.NONE


def _extract_rust_ops(source: str) -> tuple[list[str], list[ExtractedAtomicOp], bool]:
    clean = _strip_comments(source)
    declared = list(dict.fromkeys(_RUST_STATIC_ATOMIC_RE.findall(clean)))
    has_non_atomic = bool(_RUST_STATIC_MUT_RE.search(clean))
    ops: list[ExtractedAtomicOp] = []

    for m in _RUST_CALL_RE.finditer(clean):
        sym, method, args = m.group(1), m.group(2), m.group(3)
        ords = _RUST_ORD_RE.findall(args)
        if not ords:
            continue
        if sym not in declared:
            declared.append(sym)
        line_no = _line_number_of_offset(clean, m.start())
        if method == "load":
            kind = OpKind.READ
        elif method == "store":
            kind = OpKind.WRITE
        else:
            kind = OpKind.RMW
        primary = _RUST_ORD_MAP[ords[0]]
        fail = _RUST_ORD_MAP[ords[1]] if len(ords) > 1 else None
        ops.append(
            ExtractedAtomicOp(
                line_no=line_no,
                symbol=sym,
                method=method,
                kind=kind,
                order=primary,
                fail_order=fail,
            )
        )

    for m in _RUST_FENCE_RE.finditer(clean):
        o = _RUST_ORD_MAP[m.group(1)]
        ops.append(
            ExtractedAtomicOp(
                line_no=_line_number_of_offset(clean, m.start()),
                symbol="__fence__",
                method="fence",
                kind=OpKind.FENCE,
                order=o,
                fence_kind=_order_to_fence(o),
            )
        )

    ops.sort(key=lambda op: op.line_no)
    return declared, ops, has_non_atomic


def _extract_cpp_ops(source: str) -> tuple[list[str], list[ExtractedAtomicOp], bool]:
    clean = _strip_comments(source)
    declared = list(dict.fromkeys(_CPP_ATOMIC_DECL_RE.findall(clean)))
    has_non_atomic = bool(re.search(r"\bvolatile\b|\bNON_ATOMIC_DATA\b", clean))
    ops: list[ExtractedAtomicOp] = []

    for m in _CPP_CALL_RE.finditer(clean):
        sym, method, args = m.group(1), m.group(2), m.group(3)
        ords = _CPP_ORD_RE.findall(args)
        if not ords:
            continue
        if sym not in declared:
            declared.append(sym)
        line_no = _line_number_of_offset(clean, m.start())
        if method == "load":
            kind = OpKind.READ
        elif method == "store":
            kind = OpKind.WRITE
        else:
            kind = OpKind.RMW
        primary = _CPP_ORD_MAP[ords[0]]
        fail = _CPP_ORD_MAP[ords[1]] if len(ords) > 1 else None
        ops.append(
            ExtractedAtomicOp(
                line_no=line_no,
                symbol=sym,
                method=method,
                kind=kind,
                order=primary,
                fail_order=fail,
            )
        )

    for m in _CPP_FENCE_RE.finditer(clean):
        o = _CPP_ORD_MAP[m.group(1)]
        ops.append(
            ExtractedAtomicOp(
                line_no=_line_number_of_offset(clean, m.start()),
                symbol="__fence__",
                method="atomic_thread_fence",
                kind=OpKind.FENCE,
                order=o,
                fence_kind=_order_to_fence(o),
            )
        )

    ops.sort(key=lambda op: op.line_no)
    return declared, ops, has_non_atomic


def _weakest_release_order(orders: list[MemOrder]) -> MemOrder:
    """Conservatively pick the weakest write-side release ordering across publishers."""
    if not orders:
        return MemOrder.RELAXED
    # A Release/AcqRel/SeqCst ordering synchronizes; Acquire or Relaxed does NOT release!
    non_rel = [o for o in orders if o not in (MemOrder.RELEASE, MemOrder.ACQ_REL, MemOrder.SEQ_CST)]
    if non_rel:
        return min(non_rel, key=int)
    return min(orders, key=int)


def _weakest_acquire_order(orders: list[MemOrder]) -> MemOrder:
    """Conservatively pick the weakest read-side acquire ordering across consumers."""
    if not orders:
        return MemOrder.RELAXED
    non_acq = [o for o in orders if o not in (MemOrder.ACQUIRE, MemOrder.ACQ_REL, MemOrder.SEQ_CST)]
    if non_acq:
        return min(non_acq, key=int)
    return min(orders, key=int)


def extract_atomic_protocol(
    source: str,
    language: str = "rust",
    source_name: str = "<snippet>",
) -> ExtractedProtocol:
    """Extract a canonical WeakMemCert `ExecGraph` and `RepairSlot`s from Rust/C++20 source."""
    lang = language.strip().lower()
    src_sha = hashlib.sha256(source.encode("utf-8")).hexdigest()
    if lang in ("rust", "rs"):
        lang = "rust"
        declared, ops, has_non_atomic = _extract_rust_ops(source)
    elif lang in ("cpp", "c++", "c++20", "cc", "cxx"):
        lang = "cpp"
        declared, ops, has_non_atomic = _extract_cpp_ops(source)
    else:
        raise ValueError(f"Unsupported source language: {language!r}")

    # Filter out fence sentinel from symbol list
    syms = [s for s in declared if s != "__fence__"]
    fences = [op for op in ops if op.kind == OpKind.FENCE]
    mem_ops = [op for op in ops if op.kind != OpKind.FENCE]

    if has_non_atomic:
        # Build explicit RC11 non-atomic data-race execution graph so RC11 fails closed
        g = ExecGraph(
            num_events=3,
            name=f"{source_name}_non_atomic_race",
            events=(
                Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(shared)"),
                Event(1, 1, 0, OpKind.WRITE, MemOrder.NON_ATOMIC, FenceKind.NONE, "W1(non_atomic)"),
                Event(2, 2, 0, OpKind.READ, MemOrder.NON_ATOMIC, FenceKind.NONE, "R2(non_atomic)"),
            ),
            po=(),
            rf=((0, 2),),
            co=((0, 1),),
        )
        return ExtractedProtocol(
            source_name=source_name,
            language=lang,
            source_sha256=src_sha,
            symbols=tuple(syms),
            operations=tuple(ops),
            has_non_atomic_shared_access=True,
            protocol_pattern="non_atomic_data_race",
            graph=g,
            repair_slots=(),
        )

    # Detect dual-atomic KeyMend-style handshake or general producer-consumer MP handshake
    if len(syms) >= 2:
        # Identify synchronization flag symbol (prefer sequence/flag/head/tail/ready/top or 2nd sym)
        flag_sym = syms[1]
        data_sym = syms[0]
        for s in syms:
            sl = s.lower()
            if any(tok in sl for tok in ("seq", "flag", "ready", "top", "tail", "head")):
                flag_sym = s
                data_sym = next((x for x in syms if x != flag_sym), syms[0])
                break

        flag_writes = [op for op in mem_ops if op.symbol == flag_sym and op.kind != OpKind.READ]
        flag_reads = [op for op in mem_ops if op.symbol == flag_sym and op.kind != OpKind.WRITE]
        data_writes = [op for op in mem_ops if op.symbol == data_sym and op.kind != OpKind.READ]
        data_reads = [op for op in mem_ops if op.symbol == data_sym and op.kind != OpKind.WRITE]

        # KeyMend & RMW-handshake subtlety: check ALL write-like ops on BOTH the flag and the
        # generation/payload counter (e.g., `fetch_add(1, AcqRel)` on CLIPBOARD_RESTORE_GEN
        # followed by `store(..., Release)` on LAST_KEYMEND_CLIP_SEQ). If an RMW publisher was
        # downgraded to Acquire-only (ATK-10), flag it on the publisher event!
        rmw_ops = [op for op in mem_ops if op.kind == OpKind.RMW]
        pub_orders = [op.order for op in flag_writes]
        if not pub_orders:
            pub_orders = [op.order for op in data_writes]
        # Include any RMW on data_sym that acts as a publishing generation bump
        data_rmw_orders = [op.order for op in data_writes if op.kind == OpKind.RMW]
        cons_orders = [op.order for op in flag_reads]
        if not cons_orders:
            cons_orders = [op.order for op in data_reads]

        w_ord = _weakest_release_order(pub_orders + data_rmw_orders)
        r_ord = _weakest_acquire_order(cons_orders)
        data_w_ord = (
            _weakest_release_order([op.order for op in data_writes])
            if data_writes
            else MemOrder.RELAXED
        )
        data_r_ord = (
            _weakest_acquire_order([op.order for op in data_reads])
            if data_reads
            else MemOrder.RELAXED
        )

        pub_kind = OpKind.RMW if any(op.kind == OpKind.RMW for op in flag_writes) else OpKind.WRITE
        # If there are no dedicated flag writes and an RMW publishes data_sym, model as RMW publish
        if not flag_writes and rmw_ops:
            pub_kind = OpKind.RMW

        prod_fence = fences[0].fence_kind if fences else FenceKind.NONE
        cons_fence = fences[1].fence_kind if len(fences) > 1 else FenceKind.NONE

        # Construct canonical 8-event MP/handshake execution graph with explicit InitW(0,1)
        g = ExecGraph(
            num_events=8,
            name=f"{source_name}_handshake",
            events=(
                Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, f"Init({data_sym})"),
                Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, f"Init({flag_sym})"),
                Event(2, 1, 0, OpKind.WRITE, data_w_ord, FenceKind.NONE, f"W1({data_sym})"),
                Event(3, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, prod_fence, "F_prod"),
                Event(4, 1, 1, pub_kind, w_ord, FenceKind.NONE, f"Pub1({flag_sym})"),
                Event(5, 2, 1, OpKind.READ, r_ord, FenceKind.NONE, f"Cons2({flag_sym})"),
                Event(6, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, cons_fence, "F_cons"),
                Event(7, 2, 0, OpKind.READ, data_r_ord, FenceKind.NONE, f"R2({data_sym})=stale"),
            ),
            po=((2, 3), (3, 4), (5, 6), (6, 7)),
            rf=((4, 5), (0, 7)),
            co=((0, 2), (1, 4)),
        )
        slots = (
            RepairSlot("pub_release", 4, "order", target_order=MemOrder.RELEASE, cost=1),
            RepairSlot("pub_acqrel", 4, "order", target_order=MemOrder.ACQ_REL, cost=2),
            RepairSlot("cons_acquire", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
            RepairSlot("prod_sfence", 3, "fence", target_fence=FenceKind.SFENCE, cost=2),
            RepairSlot("cons_lfence", 6, "fence", target_fence=FenceKind.LFENCE, cost=2),
        )
        pattern = (
            "keymend_gen_seq_handshake"
            if ("CLIPBOARD_RESTORE_GEN" in syms and "LAST_KEYMEND_CLIP_SEQ" in syms)
            else "producer_consumer_handshake"
        )
        return ExtractedProtocol(
            source_name=source_name,
            language=lang,
            source_sha256=src_sha,
            symbols=tuple(syms),
            operations=tuple(ops),
            has_non_atomic_shared_access=False,
            protocol_pattern=pattern,
            graph=g,
            repair_slots=slots,
        )

    # Single-atomic-variable RMW/load-store protocol (e.g., ATK-10 Acquire-only RMW check)
    sym0 = syms[0] if syms else "atomic_var"
    writes = [op for op in mem_ops if op.kind != OpKind.READ]
    reads = [op for op in mem_ops if op.kind != OpKind.WRITE]
    w_ord = _weakest_release_order([op.order for op in writes])
    r_ord = _weakest_acquire_order([op.order for op in reads])
    pub_kind = OpKind.RMW if any(op.kind == OpKind.RMW for op in writes) else OpKind.WRITE
    g_single = ExecGraph(
        num_events=6,
        name=f"{source_name}_single_sync",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(payload)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, f"Init({sym0})"),
            Event(2, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(payload)"),
            Event(3, 1, 1, pub_kind, w_ord, FenceKind.NONE, f"Pub1({sym0})"),
            Event(4, 2, 1, OpKind.READ, r_ord, FenceKind.NONE, f"R2({sym0})"),
            Event(5, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(payload)=stale"),
        ),
        po=((2, 3), (4, 5)),
        rf=((3, 4), (0, 5)),
        co=((0, 2), (1, 3)),
    )
    slots_single = (
        RepairSlot("pub_release", 3, "order", target_order=MemOrder.RELEASE, cost=1),
        RepairSlot("pub_acqrel", 3, "order", target_order=MemOrder.ACQ_REL, cost=2),
        RepairSlot("cons_acquire", 4, "order", target_order=MemOrder.ACQUIRE, cost=1),
    )
    return ExtractedProtocol(
        source_name=source_name,
        language=lang,
        source_sha256=src_sha,
        symbols=tuple(syms),
        operations=tuple(ops),
        has_non_atomic_shared_access=False,
        protocol_pattern="single_atomic_publish_consume",
        graph=g_single,
        repair_slots=slots_single,
    )


def downgrade_source_to_relaxed(source: str) -> str:
    """In-memory synthetic downgrade replacing strong Rust/C++ orderings with Relaxed."""
    out = re.sub(
        r"Ordering::(Acquire|Release|AcqRel|SeqCst)",
        "Ordering::Relaxed",
        source,
    )
    return re.sub(
        r"std::memory_order_(acquire|release|acq_rel|seq_cst)",
        "std::memory_order_relaxed",
        out,
    )


def downgrade_rmw_to_acquire_only(source: str) -> str:
    """In-memory synthetic ATK-10 downgrade: replaces AcqRel/Release RMWs with Acquire-only."""
    out = re.sub(
        r"(\.(?:fetch_add|fetch_sub|swap|compare_exchange|compare_exchange_weak)"
        r"\s*\([^;{}]*?)Ordering::(?:AcqRel|Release|SeqCst)",
        r"\1Ordering::Acquire",
        source,
        flags=re.DOTALL,
    )
    return re.sub(
        r"(\.store\s*\([^;{}]*?)Ordering::(?:Release|SeqCst)",
        r"\1Ordering::Relaxed",
        out,
        flags=re.DOTALL,
    )


def audit_source_text(
    source: str,
    language: str = "rust",
    models: tuple[ModelKind, ...] = (
        ModelKind.TSO,
        ModelKind.RA,
        ModelKind.RC11,
        ModelKind.ARMV8_MCA,
    ),
    source_name: str = "<snippet>",
) -> SourceAuditReport:
    """Audit Rust or C++20 source text across target KAT models + synthesize minimal repairs."""
    proto = extract_atomic_protocol(source, language=language, source_name=source_name)
    per_model: dict[str, dict[str, object]] = {}
    all_robust = True

    for model in models:
        ev = eval_kat_graph_py(proto.graph, model)
        syn: SynthesisResult = synthesize_minimal_fences_z3(proto.graph, model, proto.repair_slots)
        is_robust = (ev.verdict == CheckVerdict.ROBUST) and (not ev.has_data_race)
        if not is_robust:
            all_robust = False
        per_model[model.to_str()] = {
            "verdict": (
                "DATA_RACE_UB_REJECTED" if ev.has_data_race else ev.verdict.to_str()
            ),
            "robust": is_robust,
            "has_data_race": ev.has_data_race,
            "cert_sha256": ev.cert_sha256,
            "synthesis_status": syn.status,
            "min_repair_cost": syn.total_cost,
            "recommended_repairs": [s.slot_id for s in syn.selected_slots],
            "repaired_cert_sha256": syn.cert_sha256,
        }

    return SourceAuditReport(
        source_name=source_name,
        language=proto.language,
        source_sha256=proto.source_sha256,
        protocol_pattern=proto.protocol_pattern,
        symbols=proto.symbols,
        operation_count=len(proto.operations),
        has_non_atomic_shared_access=proto.has_non_atomic_shared_access,
        all_models_robust=all_robust,
        per_model=per_model,
        extracted_graph=proto.graph,
        repair_slots=proto.repair_slots,
    )


def audit_source_file_readonly(
    path: Path,
    language: str | None = None,
    models: tuple[ModelKind, ...] = (
        ModelKind.TSO,
        ModelKind.RA,
        ModelKind.RC11,
        ModelKind.ARMV8_MCA,
    ),
) -> tuple[SourceAuditReport, str]:
    """Open a Rust or C++20 file strictly read-only, returning `(report, source_text)`."""
    if not path.is_file():
        raise FileNotFoundError(f"Source file not found: {path}")
    inferred = language
    if inferred is None:
        ext = path.suffix.lower()
        inferred = "rust" if ext == ".rs" else "cpp"
    with path.open("r", encoding="utf-8") as fh:
        text = fh.read()
    report = audit_source_text(text, language=inferred, models=models, source_name=path.name)
    return report, text
