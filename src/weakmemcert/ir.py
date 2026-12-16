"""WeakMemCert v1.0.0 — Execution Graph IR, 6 KAT Models & 24-Benchmark Suite.

Bit-for-bit mirrors Pure-Init Lean 4.37.0 `WeakMemCert/KATMemoryCore.lean`
and C++20/AVX-512F `csrc/weakmemcert_core.cpp`.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass, field
from enum import IntEnum
from typing import Any


class OpKind(IntEnum):
    READ = 0
    WRITE = 1
    RMW = 2
    FENCE = 3

    @classmethod
    def from_str(cls, s: str) -> OpKind:
        mapping = {
            "read": cls.READ,
            "write": cls.WRITE,
            "rmw": cls.RMW,
            "fence": cls.FENCE,
        }
        if s not in mapping:
            raise ValueError(f"Unknown OpKind: {s!r}")
        return mapping[s]

    def to_str(self) -> str:
        return ("read", "write", "rmw", "fence")[int(self)]


class MemOrder(IntEnum):
    NON_ATOMIC = 0
    RELAXED = 1
    ACQUIRE = 2
    RELEASE = 3
    ACQ_REL = 4
    SEQ_CST = 5

    @classmethod
    def from_str(cls, s: str) -> MemOrder:
        mapping = {
            "non_atomic": cls.NON_ATOMIC,
            "relaxed": cls.RELAXED,
            "acquire": cls.ACQUIRE,
            "release": cls.RELEASE,
            "acq_rel": cls.ACQ_REL,
            "seq_cst": cls.SEQ_CST,
        }
        if s not in mapping:
            raise ValueError(f"Unknown MemOrder: {s!r}")
        return mapping[s]

    def to_str(self) -> str:
        return ("non_atomic", "relaxed", "acquire", "release", "acq_rel", "seq_cst")[int(self)]


class FenceKind(IntEnum):
    NONE = 0
    MFENCE = 1
    SFENCE = 2
    LFENCE = 3
    DMB_ISH = 4
    DMB_LD = 5
    DMB_ST = 6
    SC_FENCE = 7

    @classmethod
    def from_str(cls, s: str) -> FenceKind:
        mapping = {
            "none": cls.NONE,
            "mfence": cls.MFENCE,
            "sfence": cls.SFENCE,
            "lfence": cls.LFENCE,
            "dmb_ish": cls.DMB_ISH,
            "dmb_ld": cls.DMB_LD,
            "dmb_st": cls.DMB_ST,
            "sc_fence": cls.SC_FENCE,
        }
        if s not in mapping:
            raise ValueError(f"Unknown FenceKind: {s!r}")
        return mapping[s]

    def to_str(self) -> str:
        return (
            "none",
            "mfence",
            "sfence",
            "lfence",
            "dmb_ish",
            "dmb_ld",
            "dmb_st",
            "sc_fence",
        )[int(self)]


class ModelKind(IntEnum):
    TSO = 0
    PSO = 1
    RA = 2
    RC11 = 3
    ARMV8_MCA = 4
    OCAML = 5
    RLX_UNSAFE = 6

    @classmethod
    def from_str(cls, s: str) -> ModelKind:
        key = s.strip().lower().replace("-", "_")
        mapping = {
            "tso": cls.TSO,
            "pso": cls.PSO,
            "ra": cls.RA,
            "rc11": cls.RC11,
            "armv8_mca": cls.ARMV8_MCA,
            "armv8": cls.ARMV8_MCA,
            "ocaml": cls.OCAML,
            "rlx_unsafe": cls.RLX_UNSAFE,
            "rlx": cls.RLX_UNSAFE,
            "relaxed": cls.RLX_UNSAFE,
        }
        if key not in mapping:
            raise ValueError(f"Unknown ModelKind: {s!r}")
        return mapping[key]

    def to_str(self) -> str:
        return ("tso", "pso", "ra", "rc11", "armv8_mca", "ocaml", "rlx_unsafe")[int(self)]


class CheckVerdict(IntEnum):
    ROBUST = 0
    NON_ROBUST = 1
    UNDECIDABLE_MODEL_REJECTED = 2

    @classmethod
    def from_str(cls, s: str) -> CheckVerdict:
        mapping = {
            "ROBUST": cls.ROBUST,
            "NON_ROBUST": cls.NON_ROBUST,
            "UNDECIDABLE_MODEL_REJECTED": cls.UNDECIDABLE_MODEL_REJECTED,
        }
        if s not in mapping:
            raise ValueError(f"Unknown CheckVerdict: {s!r}")
        return mapping[s]

    def to_str(self) -> str:
        return ("ROBUST", "NON_ROBUST", "UNDECIDABLE_MODEL_REJECTED")[int(self)]


CANONICAL_PREFIX_CLOSED_MODELS: tuple[ModelKind, ...] = (
    ModelKind.TSO,
    ModelKind.PSO,
    ModelKind.RA,
    ModelKind.RC11,
    ModelKind.ARMV8_MCA,
    ModelKind.OCAML,
)


def is_prefix_closed_model(model: ModelKind) -> bool:
    """Structural KAT prefix-closedness guard (arXiv:2611.22663)."""
    return model in CANONICAL_PREFIX_CLOSED_MODELS


@dataclass(frozen=True)
class CustomKATModelSpec:
    """Descriptor for custom KAT memory models audited fail-closed."""

    name: str
    enforces_no_thin_air: bool
    acyclic_axioms_only: bool
    downward_closed_prefixes: bool

    def is_prefix_closed(self) -> bool:
        return (
            self.enforces_no_thin_air
            and self.acyclic_axioms_only
            and self.downward_closed_prefixes
        )


@dataclass(frozen=True)
class Event:
    eid: int
    tid: int
    loc: int
    kind: OpKind
    order: MemOrder = MemOrder.RELAXED
    fence_kind: FenceKind = FenceKind.NONE
    label: str = ""


@dataclass(frozen=True)
class ExecGraph:
    num_events: int
    events: tuple[Event, ...]
    po: tuple[tuple[int, int], ...]
    rf: tuple[tuple[int, int], ...]
    co: tuple[tuple[int, int], ...]
    dep: tuple[tuple[int, int], ...] = ()
    name: str = ""

    def validate(self) -> None:
        if self.num_events < 0 or self.num_events > 64:
            raise ValueError(f"num_events must be in [0, 64], got {self.num_events}")
        if len(self.events) != self.num_events:
            raise ValueError(
                f"events length {len(self.events)} != num_events {self.num_events}"
            )
        for idx, ev in enumerate(self.events):
            if ev.eid != idx:
                raise ValueError(f"Event at index {idx} has mismatched eid={ev.eid}")
        for rel_name, edges in (
            ("po", self.po),
            ("rf", self.rf),
            ("co", self.co),
            ("dep", self.dep),
        ):
            for u, v in edges:
                if not (0 <= u < self.num_events and 0 <= v < self.num_events):
                    raise ValueError(
                        f"{rel_name} edge ({u}, {v}) out of range 0..{self.num_events}"
                    )

    def with_event_updates(self, updates: dict[int, Event]) -> ExecGraph:
        evs = tuple(updates.get(e.eid, e) for e in self.events)
        return ExecGraph(
            num_events=self.num_events,
            events=evs,
            po=self.po,
            rf=self.rf,
            co=self.co,
            dep=self.dep,
            name=self.name,
        )

    @classmethod
    def from_golden_dict(cls, d: dict[str, Any]) -> ExecGraph:
        raw_events = d["events"]
        assert isinstance(raw_events, list)
        events = tuple(
            Event(
                eid=int(e["eid"]),
                tid=int(e["tid"]),
                loc=int(e["loc"]),
                kind=OpKind.from_str(str(e["kind"])),
                order=MemOrder.from_str(str(e["order"])),
                fence_kind=FenceKind.from_str(str(e["fence_kind"])),
            )
            for e in raw_events
        )
        po = tuple((int(u), int(v)) for u, v in d["po"])
        rf = tuple((int(u), int(v)) for u, v in d["rf"])
        co = tuple((int(u), int(v)) for u, v in d["co"])
        dep = tuple((int(u), int(v)) for u, v in d.get("dep", []))
        return cls(
            num_events=int(d["num_events"]),
            events=events,
            po=po,
            rf=rf,
            co=co,
            dep=dep,
            name=str(d.get("name", "")),
        )


@dataclass(frozen=True)
class EvalResult:
    model: ModelKind
    prefix_closed: bool
    sc_consistent: bool
    model_consistent: bool
    weak_violation: bool
    has_data_race: bool
    verdict: CheckVerdict
    fr_edges: tuple[tuple[int, int], ...]
    cert_sha256: str


@dataclass(frozen=True)
class RepairSlot:
    """A configurable fence or atomic-ordering upgrade slot for minimal-cost synthesis."""

    slot_id: str
    event_id: int
    upgrade_kind: str  # "fence" | "order"
    target_fence: FenceKind = FenceKind.NONE
    target_order: MemOrder = MemOrder.RELAXED
    cost: int = 1


@dataclass(frozen=True)
class LitmusBenchmark:
    """A named weak-memory / lock-free benchmark with candidate execution & repair slots."""

    bench_id: str
    protocol: str
    model: ModelKind
    graph: ExecGraph
    repair_slots: tuple[RepairSlot, ...] = field(default_factory=tuple)
    expected_initially_robust: bool = False
    expected_repairable: bool = True
    expected_min_cost: int = 0
    description: str = ""
    extra_graphs: tuple[ExecGraph, ...] = field(default_factory=tuple)


# ---------------------------------------------------------------------------
# Bitset Matrix Helpers (Exact 1-to-1 Mirror of Lean AdjMat & C++20 uint64_t[64])
# ---------------------------------------------------------------------------


def edges_to_bitrows(
    n: int, edges: tuple[tuple[int, int], ...] | list[tuple[int, int]]
) -> list[int]:
    rows = [0] * n
    for u, v in edges:
        if 0 <= u < n and 0 <= v < n:
            rows[u] |= 1 << v
    return rows


def bitrows_to_edges(rows: list[int], n: int) -> tuple[tuple[int, int], ...]:
    out: list[tuple[int, int]] = []
    for u in range(n):
        r = rows[u]
        for v in range(n):
            if (r >> v) & 1:
                out.append((u, v))
    return tuple(out)


def mat_or_bits(a: list[int], b: list[int], n: int) -> list[int]:
    return [a[i] | b[i] for i in range(n)]


def mat_diff_bits(a: list[int], b: list[int], n: int) -> list[int]:
    return [a[i] & ~b[i] for i in range(n)]


def tc_bits(adj: list[int], n: int) -> list[int]:
    mask = (1 << n) - 1
    rows = [adj[i] & mask for i in range(n)]
    for k in range(n):
        rk = rows[k]
        if rk == 0:
            continue
        bitk = 1 << k
        for i in range(n):
            if rows[i] & bitk:
                rows[i] |= rk
    return rows


def has_diag_bits(m: list[int], n: int) -> bool:
    return any((m[i] >> i) & 1 for i in range(n))


def has_cycle_bits(adj: list[int], n: int) -> bool:
    return has_diag_bits(tc_bits(adj, n), n)


def mat_mul_bits(a: list[int], b: list[int], n: int) -> list[int]:
    mask = (1 << n) - 1
    out = [0] * n
    for i in range(n):
        row = a[i] & mask
        acc = 0
        while row:
            lsb = row & -row
            j = lsb.bit_length() - 1
            acc |= b[j]
            row ^= lsb
        out[i] = acc & mask
    return out


def has_compose_loop_bits(a: list[int], b: list[int], n: int) -> bool:
    for i in range(n):
        row = a[i]
        while row:
            lsb = row & -row
            j = lsb.bit_length() - 1
            if (b[j] >> i) & 1:
                return True
            row ^= lsb
    return False


def derive_fr_bits(rf: list[int], co: list[int], n: int) -> list[int]:
    fr = [0] * n
    for w1 in range(n):
        co_w1 = co[w1]
        if co_w1 == 0:
            continue
        readers = rf[w1]
        while readers:
            lsb = readers & -readers
            r = lsb.bit_length() - 1
            fr[r] |= co_w1 & ~(1 << r)
            readers ^= lsb
    return fr


# ---------------------------------------------------------------------------
# Event Classifiers (Exact Mirror of Lean KATMemoryCore.lean)
# ---------------------------------------------------------------------------


def _is_mem_op(k: OpKind) -> bool:
    return k in (OpKind.READ, OpKind.WRITE, OpKind.RMW)


def _is_read_like(k: OpKind) -> bool:
    return k in (OpKind.READ, OpKind.RMW)


def _is_write_like(k: OpKind) -> bool:
    return k in (OpKind.WRITE, OpKind.RMW)


def _is_release_ord(o: MemOrder) -> bool:
    return o in (MemOrder.RELEASE, MemOrder.ACQ_REL, MemOrder.SEQ_CST)


def _is_acquire_ord(o: MemOrder) -> bool:
    return o in (MemOrder.ACQUIRE, MemOrder.ACQ_REL, MemOrder.SEQ_CST)


def _is_full_fence(fk: FenceKind) -> bool:
    return fk in (FenceKind.MFENCE, FenceKind.DMB_ISH, FenceKind.SC_FENCE)


def _is_store_fence(fk: FenceKind) -> bool:
    return fk in (
        FenceKind.MFENCE,
        FenceKind.SFENCE,
        FenceKind.DMB_ISH,
        FenceKind.DMB_ST,
        FenceKind.SC_FENCE,
    )


def _is_load_fence(fk: FenceKind) -> bool:
    return fk in (
        FenceKind.MFENCE,
        FenceKind.LFENCE,
        FenceKind.DMB_ISH,
        FenceKind.DMB_LD,
        FenceKind.SC_FENCE,
    )


def _is_sc_fence(fk: FenceKind) -> bool:
    return fk in (FenceKind.MFENCE, FenceKind.SC_FENCE)


def _is_sc_event(e: Event) -> bool:
    return e.order == MemOrder.SEQ_CST or (e.kind == OpKind.FENCE and _is_sc_fence(e.fence_kind))


def _is_fsc_event(e: Event) -> bool:
    return e.kind == OpKind.FENCE and _is_sc_fence(e.fence_kind)


def _is_ocaml_atomic(e: Event) -> bool:
    return e.tid != 0 and _is_mem_op(e.kind) and e.order != MemOrder.NON_ATOMIC


def _has_fence_between(po_tc: list[int], u: int, v: int, fence_mask: int) -> bool:
    cands = po_tc[u] & fence_mask
    vbit = 1 << v
    while cands:
        lsb = cands & -cands
        f = lsb.bit_length() - 1
        if po_tc[f] & vbit:
            return True
        cands ^= lsb
    return False


def compute_cert_sha256(
    g: ExecGraph,
    model: ModelKind,
    po_m: list[int],
    rf_m: list[int],
    co_m: list[int],
    dep_m: list[int],
    fr_m: list[int],
    prefix_closed: bool,
    sc_consistent: bool,
    model_consistent: bool,
    weak_violation: bool,
    verdict: CheckVerdict,
) -> str:
    """Canonical SHA-256 certificate digest matching C++20 `wmc_eval_kat_graph` bit-for-bit."""
    h = hashlib.sha256()
    h.update(b"WEAKMEMCERT-V1.0.0-CERT")
    h.update(struct.pack("<II", int(model), g.num_events))
    for ev in g.events:
        h.update(
            struct.pack(
                "<IIIIII",
                ev.eid,
                ev.tid,
                ev.loc,
                int(ev.kind),
                int(ev.order),
                int(ev.fence_kind),
            )
        )
    for mat in (po_m, rf_m, co_m, dep_m, fr_m):
        for row in mat:
            h.update(struct.pack("<Q", row))
    h.update(
        struct.pack(
            "<IIIII",
            int(prefix_closed),
            int(sc_consistent),
            int(model_consistent),
            int(weak_violation),
            int(verdict),
        )
    )
    return h.hexdigest()


def eval_kat_graph_py(g: ExecGraph, model: ModelKind) -> EvalResult:
    """Pure-Python reference KAT evaluator (bit-for-bit parity with Lean & C++20/AVX-512F)."""
    g.validate()
    n = g.num_events
    po_m = edges_to_bitrows(n, g.po)
    rf_m = edges_to_bitrows(n, g.rf)
    co_m = edges_to_bitrows(n, g.co)
    dep_m = edges_to_bitrows(n, g.dep)

    po_tc = tc_bits(po_m, n)
    fr_m = derive_fr_bits(rf_m, co_m, n)

    co_fr = mat_or_bits(co_m, fr_m, n)
    com = mat_or_bits(rf_m, co_fr, n)
    sc_m = mat_or_bits(po_m, com, n)
    sc_cons = not has_cycle_bits(sc_m, n)

    full_f_mask = 0
    store_f_mask = 0
    load_f_mask = 0
    for ev in g.events:
        if ev.kind == OpKind.FENCE:
            b = 1 << ev.eid
            if _is_full_fence(ev.fence_kind):
                full_f_mask |= b
            if _is_store_fence(ev.fence_kind):
                store_f_mask |= b
            if _is_load_fence(ev.fence_kind):
                load_f_mask |= b

    po_loc = [0] * n
    rfe_m = [0] * n
    for u in range(n):
        eu = g.events[u]
        if _is_mem_op(eu.kind):
            prow = po_tc[u]
            while prow:
                lsb = prow & -prow
                v = lsb.bit_length() - 1
                ev = g.events[v]
                if _is_mem_op(ev.kind) and eu.loc == ev.loc:
                    po_loc[u] |= lsb
                prow ^= lsb
        rrow = rf_m[u]
        while rrow:
            lsb = rrow & -rrow
            v = lsb.bit_length() - 1
            if eu.tid != g.events[v].tid:
                rfe_m[u] |= lsb
            rrow ^= lsb

    uniproc = not has_cycle_bits(mat_or_bits(po_loc, com, n), n)
    nta = not has_cycle_bits(mat_or_bits(po_m, rf_m, n), n)

    model_cons = False
    has_data_race = False

    if model in (ModelKind.TSO, ModelKind.PSO):
        ppo = [0] * n
        for u in range(n):
            eu = g.events[u]
            if not _is_mem_op(eu.kind):
                continue
            prow = po_tc[u]
            while prow:
                lsb = prow & -prow
                v = lsb.bit_length() - 1
                ev = g.events[v]
                if _is_mem_op(ev.kind):
                    keep = False
                    if model == ModelKind.TSO:
                        if not (eu.kind == OpKind.WRITE and ev.kind == OpKind.READ):
                            keep = True
                        else:
                            keep = eu.order == MemOrder.SEQ_CST or _has_fence_between(
                                po_tc, u, v, full_f_mask
                            )
                    else:
                        if eu.kind in (OpKind.READ, OpKind.RMW):
                            keep = True
                        elif eu.kind == OpKind.WRITE:
                            if ev.kind == OpKind.RMW:
                                keep = True
                            elif ev.kind == OpKind.WRITE:
                                keep = (
                                    eu.loc == ev.loc
                                    or _is_release_ord(ev.order)
                                    or eu.order == MemOrder.SEQ_CST
                                    or _has_fence_between(po_tc, u, v, store_f_mask)
                                )
                            elif ev.kind == OpKind.READ:
                                keep = eu.order == MemOrder.SEQ_CST or _has_fence_between(
                                    po_tc, u, v, full_f_mask
                                )
                    if keep:
                        ppo[u] |= lsb
                prow ^= lsb
        ext = mat_or_bits(rfe_m, co_fr, n)
        model_cons = uniproc and nta and (not has_cycle_bits(mat_or_bits(ppo, ext, n), n))

    elif model in (ModelKind.RA, ModelKind.RC11):
        sw_direct = [0] * n
        rel_f = [0] * n
        acq_f = [0] * n
        rf_to_acq = [0] * n
        rel_from_w = [0] * n
        for u in range(n):
            eu = g.events[u]
            rrow = rf_m[u]
            while rrow:
                lsb = rrow & -rrow
                v = lsb.bit_length() - 1
                ev = g.events[v]
                if (
                    eu.tid != 0
                    and _is_write_like(eu.kind)
                    and _is_read_like(ev.kind)
                    and _is_release_ord(eu.order)
                    and _is_acquire_ord(ev.order)
                ):
                    sw_direct[u] |= lsb
                if _is_acquire_ord(ev.order):
                    rf_to_acq[u] |= lsb
                if eu.tid != 0 and _is_release_ord(eu.order):
                    rel_from_w[u] |= lsb
                rrow ^= lsb
            prow = po_tc[u]
            while prow:
                lsb = prow & -prow
                v = lsb.bit_length() - 1
                ev = g.events[v]
                if (
                    eu.kind == OpKind.FENCE
                    and _is_store_fence(eu.fence_kind)
                    and _is_write_like(ev.kind)
                ):
                    rel_f[u] |= lsb
                if (
                    _is_read_like(eu.kind)
                    and ev.kind == OpKind.FENCE
                    and _is_load_fence(ev.fence_kind)
                ):
                    acq_f[u] |= lsb
                prow ^= lsb

        sw1 = mat_mul_bits(rel_f, rf_to_acq, n)
        sw2 = mat_mul_bits(rel_from_w, acq_f, n)
        sw3 = mat_mul_bits(mat_mul_bits(rel_f, rf_m, n), acq_f, n)
        sw = mat_or_bits(sw_direct, mat_or_bits(sw1, mat_or_bits(sw2, sw3, n), n), n)

        hb = tc_bits(mat_or_bits(po_m, sw, n), n)
        eco = tc_bits(com, n)
        ra_ok = nta and (not has_diag_bits(hb, n)) and (not has_compose_loop_bits(hb, eco, n))

        if model == ModelKind.RA:
            model_cons = ra_ok
        else:
            for i in range(n):
                a = g.events[i]
                if a.tid == 0 or not _is_mem_op(a.kind):
                    continue
                for j in range(n):
                    if i == j:
                        continue
                    b = g.events[j]
                    if b.tid == 0 or a.tid == b.tid or not _is_mem_op(b.kind) or a.loc != b.loc:
                        continue
                    if not (_is_write_like(a.kind) or _is_write_like(b.kind)):
                        continue
                    if not (a.order == MemOrder.NON_ATOMIC or b.order == MemOrder.NON_ATOMIC):
                        continue
                    ordered = bool((hb[i] >> j) & 1) or bool((hb[j] >> i) & 1)
                    if not ordered:
                        has_data_race = True
                        break
                if has_data_race:
                    break

            sc_mask = 0
            fsc_mask = 0
            for i, ev in enumerate(g.events):
                if _is_sc_event(ev):
                    sc_mask |= 1 << i
                if _is_fsc_event(ev):
                    fsc_mask |= 1 << i

            psc_direct = [0] * n
            fsc_hb = [0] * n
            hb_fsc = [0] * n
            sc_cofr = [0] * n
            cofr_sc = [0] * n
            fsc_eco = [0] * n
            eco_fsc = [0] * n
            for i in range(n):
                sbit = 1 << i
                if sc_mask & sbit:
                    psc_direct[i] = ((po_tc[i] | hb[i] | co_m[i] | fr_m[i]) & sc_mask) & ~sbit
                    sc_cofr[i] = co_fr[i]
                if fsc_mask & sbit:
                    fsc_hb[i] = hb[i]
                    fsc_eco[i] = eco[i]
                hb_fsc[i] = hb[i] & fsc_mask
                cofr_sc[i] = co_fr[i] & sc_mask
                eco_fsc[i] = eco[i] & fsc_mask

            p1 = mat_mul_bits(fsc_hb, cofr_sc, n)
            p2 = mat_mul_bits(sc_cofr, hb_fsc, n)
            p3 = mat_mul_bits(mat_mul_bits(fsc_hb, eco, n), hb_fsc, n)
            p4 = mat_mul_bits(fsc_eco, hb_fsc, n)
            p5 = mat_mul_bits(fsc_hb, eco_fsc, n)
            psc = mat_or_bits(
                psc_direct,
                mat_or_bits(p1, mat_or_bits(p2, mat_or_bits(p3, mat_or_bits(p4, p5, n), n), n), n),
                n,
            )
            for i in range(n):
                sbit = 1 << i
                psc[i] = ((psc[i] & sc_mask) & ~sbit) if (sc_mask & sbit) else 0
            model_cons = (not has_data_race) and ra_ok and (not has_cycle_bits(psc, n))

    elif model == ModelKind.ARMV8_MCA:
        bob = [0] * n
        for u in range(n):
            eu = g.events[u]
            if not _is_mem_op(eu.kind):
                continue
            prow = po_tc[u]
            while prow:
                lsb = prow & -prow
                v = lsb.bit_length() - 1
                ev = g.events[v]
                if _is_mem_op(ev.kind):
                    keep = (
                        _has_fence_between(po_tc, u, v, full_f_mask)
                        or (
                            _is_read_like(eu.kind)
                            and _has_fence_between(po_tc, u, v, load_f_mask)
                        )
                        or (
                            _is_write_like(eu.kind)
                            and _is_write_like(ev.kind)
                            and _has_fence_between(po_tc, u, v, store_f_mask)
                        )
                        or (_is_read_like(eu.kind) and _is_acquire_ord(eu.order))
                        or (_is_write_like(ev.kind) and _is_release_ord(ev.order))
                        or (
                            _is_write_like(eu.kind)
                            and eu.order == MemOrder.SEQ_CST
                            and _is_read_like(ev.kind)
                            and ev.order == MemOrder.SEQ_CST
                        )
                    )
                    if keep:
                        bob[u] |= lsb
                prow ^= lsb
        obs = mat_or_bits(rfe_m, co_fr, n)
        comb = mat_or_bits(obs, mat_or_bits(dep_m, bob, n), n)
        model_cons = uniproc and nta and (not has_cycle_bits(comb, n))

    elif model == ModelKind.OCAML:
        atom_mask = 0
        for i, ev in enumerate(g.events):
            if _is_ocaml_atomic(ev):
                atom_mask |= 1 << i
        sw_ocaml = [0] * n
        atom_sc = [0] * n
        for u in range(n):
            if (atom_mask >> u) & 1:
                sw_ocaml[u] = rf_m[u] & atom_mask
                atom_sc[u] = (po_tc[u] | rf_m[u] | co_m[u] | fr_m[u]) & atom_mask
        hb = tc_bits(mat_or_bits(po_m, sw_ocaml, n), n)
        eco = tc_bits(com, n)
        model_cons = (
            nta
            and (not has_diag_bits(hb, n))
            and (not has_compose_loop_bits(hb, eco, n))
            and (not has_cycle_bits(atom_sc, n))
        )

    else:
        # RLX_UNSAFE: omits nta (non-prefix-closed)
        model_cons = uniproc

    pc = is_prefix_closed_model(model)
    weak_viol = model_cons and (not sc_cons)
    if not pc:
        verdict = CheckVerdict.UNDECIDABLE_MODEL_REJECTED
    elif weak_viol:
        verdict = CheckVerdict.NON_ROBUST
    else:
        verdict = CheckVerdict.ROBUST

    cert_sha = compute_cert_sha256(
        g,
        model,
        po_m,
        rf_m,
        co_m,
        dep_m,
        fr_m,
        pc,
        sc_cons,
        model_cons,
        weak_viol,
        verdict,
    )
    return EvalResult(
        model=model,
        prefix_closed=pc,
        sc_consistent=sc_cons,
        model_consistent=model_cons,
        weak_violation=weak_viol,
        has_data_race=has_data_race,
        verdict=verdict,
        fr_edges=bitrows_to_edges(fr_m, n),
        cert_sha256=cert_sha,
    )


# ---------------------------------------------------------------------------
# Canonical Litmus & Lock-Free Graph Builders (14 Protocols, 24 Benchmarks)
# ---------------------------------------------------------------------------


def make_sb_graph(f1: FenceKind = FenceKind.NONE, f2: FenceKind = FenceKind.NONE) -> ExecGraph:
    return ExecGraph(
        num_events=8,
        name="SB",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(x,1)"),
            Event(3, 1, 1, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R1(y)=0"),
            Event(4, 2, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(y,1)"),
            Event(5, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(x)=0"),
            Event(6, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f1, "F1"),
            Event(7, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f2, "F2"),
        ),
        po=((2, 6), (6, 3), (4, 7), (7, 5)),
        rf=((1, 3), (0, 5)),
        co=((0, 2), (1, 4)),
    )


def make_mp_graph(
    w_ord: MemOrder = MemOrder.RELAXED,
    r_ord: MemOrder = MemOrder.RELAXED,
    f1: FenceKind = FenceKind.NONE,
    data_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    return ExecGraph(
        num_events=7,
        name="MP",
        events=(
            Event(0, 0, 0, OpKind.WRITE, data_ord, FenceKind.NONE, "Init(data)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(flag)"),
            Event(2, 1, 0, OpKind.WRITE, data_ord, FenceKind.NONE, "W1(data,42)"),
            Event(3, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f1, "F1"),
            Event(4, 1, 1, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(flag,1)"),
            Event(5, 2, 1, OpKind.READ, r_ord, FenceKind.NONE, "R2(flag)=1"),
            Event(6, 2, 0, OpKind.READ, data_ord, FenceKind.NONE, "R2(data)=0"),
        ),
        po=((2, 3), (3, 4), (5, 6)),
        rf=((4, 5), (0, 6)),
        co=((0, 2), (1, 4)),
    )


def make_lb_graph() -> ExecGraph:
    return ExecGraph(
        num_events=6,
        name="LB",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R1(x)=1"),
            Event(3, 1, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(y,1)"),
            Event(4, 2, 1, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(y)=1"),
            Event(5, 2, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(x,1)"),
        ),
        po=((2, 3), (4, 5)),
        rf=((5, 2), (3, 4)),
        co=((0, 5), (1, 3)),
    )


def make_iriw_graph(
    w_ord: MemOrder = MemOrder.RELEASE,
    r_ord: MemOrder = MemOrder.ACQUIRE,
    f3: FenceKind = FenceKind.NONE,
    f4: FenceKind = FenceKind.NONE,
) -> ExecGraph:
    return ExecGraph(
        num_events=10,
        name="IRIW",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(x,1)"),
            Event(3, 2, 1, OpKind.WRITE, w_ord, FenceKind.NONE, "W2(y,1)"),
            Event(4, 3, 0, OpKind.READ, r_ord, FenceKind.NONE, "R3(x)=1"),
            Event(5, 3, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f3, "F3"),
            Event(6, 3, 1, OpKind.READ, r_ord, FenceKind.NONE, "R3(y)=0"),
            Event(7, 4, 1, OpKind.READ, r_ord, FenceKind.NONE, "R4(y)=1"),
            Event(8, 4, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f4, "F4"),
            Event(9, 4, 0, OpKind.READ, r_ord, FenceKind.NONE, "R4(x)=0"),
        ),
        po=((4, 5), (5, 6), (7, 8), (8, 9)),
        rf=((2, 4), (1, 6), (3, 7), (0, 9)),
        co=((0, 2), (1, 3)),
    )


def make_wrc_graph(
    w_ord: MemOrder = MemOrder.RELAXED,
    r_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    return ExecGraph(
        num_events=7,
        name="WRC",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(x,1)"),
            Event(3, 2, 0, OpKind.READ, r_ord, FenceKind.NONE, "R2(x)=1"),
            Event(4, 2, 1, OpKind.WRITE, w_ord, FenceKind.NONE, "W2(y,1)"),
            Event(5, 3, 1, OpKind.READ, r_ord, FenceKind.NONE, "R3(y)=1"),
            Event(6, 3, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R3(x)=0"),
        ),
        po=((3, 4), (5, 6)),
        rf=((2, 3), (4, 5), (0, 6)),
        co=((0, 2), (1, 4)),
    )


def make_isa2_graph(
    w_ord: MemOrder = MemOrder.RELAXED,
    r_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    """ISA2: T1: W(x,1); W(y,1) | T2: R(y)=1; W(z,1) | T3: R(z)=1; R(x)=0."""
    return ExecGraph(
        num_events=9,
        name="ISA2",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 0, 2, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(z)"),
            Event(3, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(x,1)"),
            Event(4, 1, 1, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(y,1)"),
            Event(5, 2, 1, OpKind.READ, r_ord, FenceKind.NONE, "R2(y)=1"),
            Event(6, 2, 2, OpKind.WRITE, w_ord, FenceKind.NONE, "W2(z,1)"),
            Event(7, 3, 2, OpKind.READ, r_ord, FenceKind.NONE, "R3(z)=1"),
            Event(8, 3, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R3(x)=0"),
        ),
        po=((3, 4), (5, 6), (7, 8)),
        rf=((4, 5), (6, 7), (0, 8)),
        co=((0, 3), (1, 4), (2, 6)),
    )


def make_rwc_graph(
    f2: FenceKind = FenceKind.NONE,
    f3: FenceKind = FenceKind.NONE,
    w_ord: MemOrder = MemOrder.RELAXED,
    r_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    return ExecGraph(
        num_events=9,
        name="RWC",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(x,1)"),
            Event(3, 2, 0, OpKind.READ, r_ord, FenceKind.NONE, "R2(x)=1"),
            Event(4, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f2, "F2"),
            Event(5, 2, 1, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(y)=0"),
            Event(6, 3, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W3(y,1)"),
            Event(7, 3, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f3, "F3"),
            Event(8, 3, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R3(x)=0"),
        ),
        po=((3, 4), (4, 5), (6, 7), (7, 8)),
        rf=((2, 3), (1, 5), (0, 8)),
        co=((0, 2), (1, 6)),
    )


def make_2plus2w_graph(
    f1: FenceKind = FenceKind.NONE,
    f2: FenceKind = FenceKind.NONE,
) -> ExecGraph:
    return ExecGraph(
        num_events=8,
        name="2+2W",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(y)"),
            Event(2, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(x,1)"),
            Event(3, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f1, "F1"),
            Event(4, 1, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(y,2)"),
            Event(5, 2, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(y,1)"),
            Event(6, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f2, "F2"),
            Event(7, 2, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(x,2)"),
        ),
        po=((2, 3), (3, 4), (5, 6), (6, 7)),
        rf=(),
        co=((0, 7), (7, 2), (1, 4), (4, 5)),
    )


def make_dekker_graph(f1: FenceKind = FenceKind.NONE, f2: FenceKind = FenceKind.NONE) -> ExecGraph:
    """Dekker mutex mutual-exclusion entry (store-buffering core on flag0/flag1)."""
    g = make_sb_graph(f1, f2)
    return ExecGraph(
        num_events=g.num_events,
        events=g.events,
        po=g.po,
        rf=g.rf,
        co=g.co,
        dep=g.dep,
        name="Dekker",
    )


def make_peterson_graph(
    f1: FenceKind = FenceKind.NONE,
    f2: FenceKind = FenceKind.NONE,
    turn_t1_before_t2: bool = True,
) -> ExecGraph:
    """Peterson mutex: T1 writes flag0, turn then reads flag1=0; T2 symmetric."""
    turn_co = ((2, 4), (4, 8)) if turn_t1_before_t2 else ((2, 8), (8, 4))
    return ExecGraph(
        num_events=11,
        name="Peterson" if turn_t1_before_t2 else "Peterson_sym",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(flag0)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(flag1)"),
            Event(2, 0, 2, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(turn)"),
            Event(3, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(flag0,1)"),
            Event(4, 1, 2, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(turn,1)"),
            Event(5, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f1, "F1"),
            Event(6, 1, 1, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R1(flag1)=0"),
            Event(7, 2, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(flag1,1)"),
            Event(8, 2, 2, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W2(turn,0)"),
            Event(9, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f2, "F2"),
            Event(10, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(flag0)=0"),
        ),
        po=((3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10)),
        rf=((1, 6), (0, 10)),
        co=((0, 3), (1, 7), *turn_co),
    )


def make_seqlock_graph(
    w_ord: MemOrder = MemOrder.RELAXED,
    r_ord: MemOrder = MemOrder.RELAXED,
    f_rd: FenceKind = FenceKind.NONE,
) -> ExecGraph:
    """Seqlock optimistic read: Writer updates seq/data/seq; Reader sees seq=2, data=0."""
    return ExecGraph(
        num_events=8,
        name="Seqlock",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(data)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(seq)"),
            Event(2, 1, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(seq,1)"),
            Event(3, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(data,7)"),
            Event(4, 1, 1, OpKind.WRITE, w_ord, FenceKind.NONE, "W1(seq,2)"),
            Event(5, 2, 1, OpKind.READ, r_ord, FenceKind.NONE, "R2(seq)=2"),
            Event(6, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f_rd, "F_rd"),
            Event(7, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(data)=0"),
        ),
        po=((2, 3), (3, 4), (5, 6), (6, 7)),
        rf=((4, 5), (0, 7)),
        co=((0, 3), (1, 2), (2, 4)),
    )


def make_spsc_graph(
    tail_ord: MemOrder = MemOrder.RELAXED,
    head_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    """SPSC ring buffer enqueue/dequeue: W(buf,99); W(tail,1) | R(tail)=1; R(buf)=0."""
    g = make_mp_graph(w_ord=tail_ord, r_ord=head_ord)
    return ExecGraph(
        num_events=g.num_events,
        events=g.events,
        po=g.po,
        rf=g.rf,
        co=g.co,
        dep=g.dep,
        name="SPSC",
    )


def make_treiber_stack_graph(
    cas_ord: MemOrder = MemOrder.RELAXED,
    load_ord: MemOrder = MemOrder.RELAXED,
) -> ExecGraph:
    """Treiber lock-free stack push/pop: W(node.val); CAS(top) vs R(top); R(node.val)=0."""
    return ExecGraph(
        num_events=6,
        name="TreiberStack",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(node.val)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(top)"),
            Event(2, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W1(node.val,99)"),
            Event(3, 1, 1, OpKind.RMW, cas_ord, FenceKind.NONE, "CAS1(top,node)"),
            Event(4, 2, 1, OpKind.READ, load_ord, FenceKind.NONE, "R2(top)=node"),
            Event(5, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R2(node.val)=0"),
        ),
        po=((2, 3), (4, 5)),
        rf=((3, 4), (0, 5)),
        co=((0, 2), (1, 3)),
    )


def make_chase_lev_graph(
    f_owner: FenceKind = FenceKind.NONE,
    f_thief: FenceKind = FenceKind.NONE,
) -> ExecGraph:
    """Chase-Lev deque take vs steal race (classic SB core on bottom vs top)."""
    return ExecGraph(
        num_events=8,
        name="ChaseLev",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(bottom)"),
            Event(1, 0, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(top)"),
            Event(2, 1, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W_owner(bottom,0)"),
            Event(3, 1, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f_owner, "F_owner"),
            Event(4, 1, 1, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R_owner(top)=0"),
            Event(5, 2, 1, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "W_thief(top,1)"),
            Event(6, 2, 0, OpKind.FENCE, MemOrder.NON_ATOMIC, f_thief, "F_thief"),
            Event(7, 2, 0, OpKind.READ, MemOrder.RELAXED, FenceKind.NONE, "R_thief(bottom)=1"),
        ),
        po=((2, 3), (3, 4), (5, 6), (6, 7)),
        rf=((1, 4), (0, 7)),
        co=((0, 2), (1, 5)),
    )


def build_benchmark_suite_24() -> list[LitmusBenchmark]:
    """24 canonical litmus & lock-free benchmarks spanning all 14 protocols and all 6 KAT models."""
    return [
        # 1. SB on TSO
        LitmusBenchmark(
            bench_id="B01_SB_TSO",
            protocol="SB",
            model=ModelKind.TSO,
            graph=make_sb_graph(),
            repair_slots=(
                RepairSlot("f1_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("f2_mfence", 7, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Store-Buffering on x86-TSO: dual MFENCE restores SC-robustness (WM1).",
        ),
        # 2. SB on PSO
        LitmusBenchmark(
            bench_id="B02_SB_PSO",
            protocol="SB",
            model=ModelKind.PSO,
            graph=make_sb_graph(),
            repair_slots=(
                RepairSlot("f1_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("f2_mfence", 7, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Store-Buffering on PSO: requires dual full fence.",
        ),
        # 3. SB on RC11
        LitmusBenchmark(
            bench_id="B03_SB_RC11",
            protocol="SB",
            model=ModelKind.RC11,
            graph=make_sb_graph(),
            repair_slots=(
                RepairSlot("f1_sc", 6, "fence", target_fence=FenceKind.SC_FENCE, cost=2),
                RepairSlot("f2_sc", 7, "fence", target_fence=FenceKind.SC_FENCE, cost=2),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=4,
            description="Store-Buffering on RC11: requires dual SC_FENCE (psc_f).",
        ),
        # 4. SB on ARMv8-MCA
        LitmusBenchmark(
            bench_id="B04_SB_ARMv8",
            protocol="SB",
            model=ModelKind.ARMV8_MCA,
            graph=make_sb_graph(),
            repair_slots=(
                RepairSlot("f1_dmb", 6, "fence", target_fence=FenceKind.DMB_ISH, cost=2),
                RepairSlot("f2_dmb", 7, "fence", target_fence=FenceKind.DMB_ISH, cost=2),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=4,
            description="Store-Buffering on ARMv8-MCA: requires dual DMB ISH.",
        ),
        # 5. MP on TSO (already robust!)
        LitmusBenchmark(
            bench_id="B05_MP_TSO",
            protocol="MP",
            model=ModelKind.TSO,
            graph=make_mp_graph(),
            repair_slots=(
                RepairSlot("f1_sfence", 3, "fence", target_fence=FenceKind.SFENCE, cost=1),
            ),
            expected_initially_robust=True,
            expected_repairable=True,
            expected_min_cost=0,
            description="Message-Passing on x86-TSO: inherently SC-robust (0 fences needed).",
        ),
        # 6. MP on PSO (W->W needs SFENCE!)
        LitmusBenchmark(
            bench_id="B06_MP_PSO",
            protocol="MP",
            model=ModelKind.PSO,
            graph=make_mp_graph(),
            repair_slots=(
                RepairSlot("f1_sfence", 3, "fence", target_fence=FenceKind.SFENCE, cost=1),
                RepairSlot("f1_mfence", 3, "fence", target_fence=FenceKind.MFENCE, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=1,
            description="Message-Passing on PSO: minimal SFENCE (cost 1) beats MFENCE (cost 3).",
        ),
        # 7. MP on RA (WM2)
        LitmusBenchmark(
            bench_id="B07_MP_RA",
            protocol="MP",
            model=ModelKind.RA,
            graph=make_mp_graph(),
            repair_slots=(
                RepairSlot("w_rel", 4, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("r_acq", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Message-Passing on RA: Release/Acquire closes stale-data cycle (WM2).",
        ),
        # 8. MP on OCaml 5 (atomic flag restores DRF-SC)
        LitmusBenchmark(
            bench_id="B08_MP_OCaml",
            protocol="MP",
            model=ModelKind.OCAML,
            graph=make_mp_graph(
                w_ord=MemOrder.NON_ATOMIC,
                r_ord=MemOrder.NON_ATOMIC,
                data_ord=MemOrder.NON_ATOMIC,
            ),
            repair_slots=(
                RepairSlot("w_atom", 4, "order", target_order=MemOrder.SEQ_CST, cost=1),
                RepairSlot("r_atom", 5, "order", target_order=MemOrder.SEQ_CST, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Message-Passing on OCaml 5: making flag atomic restores SC (DRF-SC).",
        ),
        # 9. LB on RC11 (WM4: already robust via no-thin-air!)
        LitmusBenchmark(
            bench_id="B09_LB_RC11",
            protocol="LB",
            model=ModelKind.RC11,
            graph=make_lb_graph(),
            repair_slots=(),
            expected_initially_robust=True,
            expected_repairable=True,
            expected_min_cost=0,
            description="Load-Buffering on RC11: forbidden by no-thin-air acyclic(po U rf) (WM4).",
        ),
        # 10. LB on OCaml 5 (already robust via prefix-closed no-thin-air!)
        LitmusBenchmark(
            bench_id="B10_LB_OCaml",
            protocol="LB",
            model=ModelKind.OCAML,
            graph=make_lb_graph(),
            repair_slots=(),
            expected_initially_robust=True,
            expected_repairable=True,
            expected_min_cost=0,
            description="Load-Buffering on OCaml 5: forbidden by prefix-closed no-thin-air.",
        ),
        # 11. IRIW on RC11 (WM3: Rel/Acq fails -> dual SC_FENCE fixes!)
        LitmusBenchmark(
            bench_id="B11_IRIW_RC11",
            protocol="IRIW",
            model=ModelKind.RC11,
            graph=make_iriw_graph(w_ord=MemOrder.RELEASE, r_ord=MemOrder.ACQUIRE),
            repair_slots=(
                RepairSlot("f3_sc", 5, "fence", target_fence=FenceKind.SC_FENCE, cost=2),
                RepairSlot("f4_sc", 8, "fence", target_fence=FenceKind.SC_FENCE, cost=2),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=4,
            description="IRIW on RC11: Rel/Acq allows non-MCA (BUG3); dual SC_FENCE fixes (WM3).",
        ),
        # 12. IRIW on ARMv8-MCA (unfenced -> DMB LD on both readers fixes!)
        LitmusBenchmark(
            bench_id="B12_IRIW_ARMv8",
            protocol="IRIW",
            model=ModelKind.ARMV8_MCA,
            graph=make_iriw_graph(w_ord=MemOrder.RELAXED, r_ord=MemOrder.RELAXED),
            repair_slots=(
                RepairSlot("f3_dmb_ld", 5, "fence", target_fence=FenceKind.DMB_LD, cost=1),
                RepairSlot("f4_dmb_ld", 8, "fence", target_fence=FenceKind.DMB_LD, cost=1),
                RepairSlot("f3_dmb_ish", 5, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
                RepairSlot("f4_dmb_ish", 8, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description=(
                "IRIW on ARMv8-MCA: minimal dual DMB LD (cost 2) beats dual DMB ISH (cost 6)."
            ),
        ),
        # 13. WRC on RA
        LitmusBenchmark(
            bench_id="B13_WRC_RA",
            protocol="WRC",
            model=ModelKind.RA,
            graph=make_wrc_graph(),
            repair_slots=(
                RepairSlot("w1_rel", 2, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("r2_acq", 3, "order", target_order=MemOrder.ACQUIRE, cost=1),
                RepairSlot("w2_rel", 4, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("r3_acq", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description=(
                "WRC on RA: Z3 finds optimal 2-upgrade repair (w2_rel, r3_acq) via fr;rf <= eco."
            ),
        ),
        # 14. ISA2 on RC11
        LitmusBenchmark(
            bench_id="B14_ISA2_RC11",
            protocol="ISA2",
            model=ModelKind.RC11,
            graph=make_isa2_graph(),
            repair_slots=(
                RepairSlot("w1y_rel", 4, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("r2y_acq", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
                RepairSlot("w2z_rel", 6, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("r3z_acq", 7, "order", target_order=MemOrder.ACQUIRE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=4,
            description="ISA2 3-thread causality chain on RC11: Rel/Acq repairs both edges.",
        ),
        # 15. RWC on TSO (only T3 needs MFENCE!)
        LitmusBenchmark(
            bench_id="B15_RWC_TSO",
            protocol="RWC",
            model=ModelKind.TSO,
            graph=make_rwc_graph(),
            repair_slots=(
                RepairSlot("f2_mfence", 4, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("f3_mfence", 7, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=1,
            description="RWC on x86-TSO: only T3 W->R needs MFENCE (cost 1); T2 R->R is free.",
        ),
        # 16. RWC on ARMv8-MCA (T2 DMB LD + T3 DMB ISH)
        LitmusBenchmark(
            bench_id="B16_RWC_ARMv8",
            protocol="RWC",
            model=ModelKind.ARMV8_MCA,
            graph=make_rwc_graph(),
            repair_slots=(
                RepairSlot("f2_dmb_ld", 4, "fence", target_fence=FenceKind.DMB_LD, cost=1),
                RepairSlot("f2_dmb_ish", 4, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
                RepairSlot("f3_dmb_ish", 7, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=4,
            description="RWC on ARMv8-MCA: minimal DMB LD (T2, cost 1) + DMB ISH (T3, cost 3).",
        ),
        # 17. 2+2W on PSO (dual SFENCE beats dual MFENCE)
        LitmusBenchmark(
            bench_id="B17_2Plus2W_PSO",
            protocol="2+2W",
            model=ModelKind.PSO,
            graph=make_2plus2w_graph(),
            repair_slots=(
                RepairSlot("f1_sfence", 3, "fence", target_fence=FenceKind.SFENCE, cost=1),
                RepairSlot("f2_sfence", 6, "fence", target_fence=FenceKind.SFENCE, cost=1),
                RepairSlot("f1_mfence", 3, "fence", target_fence=FenceKind.MFENCE, cost=3),
                RepairSlot("f2_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="2+2W on PSO: dual SFENCE (cost 2) optimally closes W->W cycle.",
        ),
        # 18. 2+2W on ARMv8-MCA (dual DMB ST beats dual DMB ISH)
        LitmusBenchmark(
            bench_id="B18_2Plus2W_ARMv8",
            protocol="2+2W",
            model=ModelKind.ARMV8_MCA,
            graph=make_2plus2w_graph(),
            repair_slots=(
                RepairSlot("f1_dmb_st", 3, "fence", target_fence=FenceKind.DMB_ST, cost=1),
                RepairSlot("f2_dmb_st", 6, "fence", target_fence=FenceKind.DMB_ST, cost=1),
                RepairSlot("f1_dmb_ish", 3, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
                RepairSlot("f2_dmb_ish", 6, "fence", target_fence=FenceKind.DMB_ISH, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="2+2W on ARMv8-MCA: dual DMB ST (cost 2) beats dual DMB ISH (cost 6).",
        ),
        # 19. Dekker Mutex on TSO
        LitmusBenchmark(
            bench_id="B19_Dekker_TSO",
            protocol="Dekker",
            model=ModelKind.TSO,
            graph=make_dekker_graph(),
            repair_slots=(
                RepairSlot("f1_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("f2_mfence", 7, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Dekker mutual exclusion on x86-TSO: dual MFENCE prevents dual entry.",
        ),
        # 20. Peterson Mutex on TSO (both symmetric turn coherence orders)
        LitmusBenchmark(
            bench_id="B20_Peterson_TSO",
            protocol="Peterson",
            model=ModelKind.TSO,
            graph=make_peterson_graph(turn_t1_before_t2=True),
            extra_graphs=(make_peterson_graph(turn_t1_before_t2=False),),
            repair_slots=(
                RepairSlot("f1_mfence", 5, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("f2_mfence", 9, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description=(
                "Peterson mutual exclusion on x86-TSO across both turn CO orders: dual MFENCE."
            ),
        ),
        # 21. Seqlock Optimistic Reader-Writer on RC11
        LitmusBenchmark(
            bench_id="B21_Seqlock_RC11",
            protocol="Seqlock",
            model=ModelKind.RC11,
            graph=make_seqlock_graph(),
            repair_slots=(
                RepairSlot("seq_rel", 4, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("seq_acq", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
                RepairSlot("rd_sc", 6, "fence", target_fence=FenceKind.SC_FENCE, cost=3),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Seqlock on RC11: Rel/Acq on seq counter (cost 2) beats SC fence (cost 4).",
        ),
        # 22. SPSC Lock-Free Ring Buffer on RA
        LitmusBenchmark(
            bench_id="B22_SPSC_RA",
            protocol="SPSC",
            model=ModelKind.RA,
            graph=make_spsc_graph(),
            repair_slots=(
                RepairSlot("tail_rel", 4, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("head_acq", 5, "order", target_order=MemOrder.ACQUIRE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="SPSC ring buffer on RA: Release tail store + Acquire load restores SC.",
        ),
        # 23. Treiber Lock-Free Stack Push/Pop on RC11
        LitmusBenchmark(
            bench_id="B23_Treiber_RC11",
            protocol="Treiber",
            model=ModelKind.RC11,
            graph=make_treiber_stack_graph(),
            repair_slots=(
                RepairSlot("cas_rel", 3, "order", target_order=MemOrder.RELEASE, cost=1),
                RepairSlot("cas_acqrel", 3, "order", target_order=MemOrder.ACQ_REL, cost=2),
                RepairSlot("top_acq", 4, "order", target_order=MemOrder.ACQUIRE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Treiber lock-free stack on RC11: Release CAS + Acquire top load (cost 2).",
        ),
        # 24. Chase-Lev Work-Stealing Deque on TSO
        LitmusBenchmark(
            bench_id="B24_ChaseLev_TSO",
            protocol="Chase-Lev",
            model=ModelKind.TSO,
            graph=make_chase_lev_graph(),
            repair_slots=(
                RepairSlot("owner_mfence", 3, "fence", target_fence=FenceKind.MFENCE, cost=1),
                RepairSlot("thief_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=1),
            ),
            expected_initially_robust=False,
            expected_repairable=True,
            expected_min_cost=2,
            description="Chase-Lev deque take/steal race on x86-TSO: dual MFENCE restores SC.",
        ),
    ]
