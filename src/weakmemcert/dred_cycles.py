"""WeakMemCert v1.0.0 — O(delta) Decremental DRed Bad-Cycle Maintenance Engine.

Mirrors Pure-Init Lean 4.37.0 `WeakMemCert/DRedCycleSoundness.lean` and
C++20/AVX-512F `wmc_dred_retract_bitset64` bit-for-bit.
"""

from __future__ import annotations

from dataclasses import dataclass

from weakmemcert.ir import (
    bitrows_to_edges,
    edges_to_bitrows,
    has_diag_bits,
    mat_diff_bits,
    mat_or_bits,
    tc_bits,
)


@dataclass(frozen=True)
class DRedRetractReceipt:
    num_events: int
    deleted_edges: tuple[tuple[int, int], ...]
    affected_pair_count: int
    unaffected_pair_count: int
    dred_tc_rows: tuple[int, ...]
    dred_has_cycle: bool
    full_tc_has_cycle: bool
    exact_parity_with_full_tc: bool


def dred_retract_bits(
    base_rows: list[int],
    tc_old: list[int],
    del_rows: list[int],
    n: int,
) -> tuple[list[int], int, int]:
    """O(delta) DRed Phase-1 Over-Delete + Phase-2 Re-Derive on n-bit adjacency rows.

    Returns (tc_new, affected_pair_count, unaffected_pair_count).
    """
    mask = (1 << n) - 1
    affected = [0] * n
    any_del = False
    for x in range(n):
        del_x = del_rows[x] & mask
        if del_x == 0:
            continue
        any_del = True
        reach_from_del = 0
        drow = del_x
        while drow:
            lsb = drow & -drow
            y = lsb.bit_length() - 1
            reach_from_del |= (1 << y) | (tc_old[y] & mask)
            drow ^= lsb
        xbit = 1 << x
        for u in range(n):
            if u == x or (tc_old[u] & xbit):
                affected[u] |= reach_from_del

    if not any_del:
        unchanged = [tc_old[i] & mask for i in range(n)]
        unaff_cnt = sum(r.bit_count() for r in unchanged)
        return unchanged, 0, unaff_cnt

    # Phase 1: Over-delete affected derived pairs; retain unaffected & surviving base edges
    unaffected = mat_diff_bits(tc_old, affected, n)
    surviving = mat_diff_bits(base_rows, del_rows, n)
    seed = mat_or_bits(unaffected, surviving, n)

    aff_cnt = sum((tc_old[i] & affected[i]).bit_count() for i in range(n))
    unaff_cnt = sum(unaffected[i].bit_count() for i in range(n))

    # Phase 2: Re-derive exact transitive closure from seed
    tc_new = tc_bits(seed, n)
    return tc_new, aff_cnt, unaff_cnt


class DRedCycleEngine:
    """Stateful O(delta) decremental cycle engine supporting incremental edge retractions."""

    def __init__(
        self,
        num_events: int,
        edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    ) -> None:
        if not (0 <= num_events <= 64):
            raise ValueError(f"num_events must be in [0, 64], got {num_events}")
        self.num_events = num_events
        self.base_rows = edges_to_bitrows(num_events, edges)
        self.tc_rows = tc_bits(self.base_rows, num_events)

    @property
    def has_cycle(self) -> bool:
        return has_diag_bits(self.tc_rows, self.num_events)

    def tc_edges(self) -> tuple[tuple[int, int], ...]:
        return bitrows_to_edges(self.tc_rows, self.num_events)

    def retract(
        self, del_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]]
    ) -> DRedRetractReceipt:
        del_rows = edges_to_bitrows(self.num_events, del_edges)
        tc_new, aff_cnt, unaff_cnt = dred_retract_bits(
            self.base_rows, self.tc_rows, del_rows, self.num_events
        )
        new_base = mat_diff_bits(self.base_rows, del_rows, self.num_events)
        full_tc = tc_bits(new_base, self.num_events)
        exact_parity = tc_new == full_tc
        self.base_rows = new_base
        self.tc_rows = tc_new
        return DRedRetractReceipt(
            num_events=self.num_events,
            deleted_edges=tuple(del_edges),
            affected_pair_count=aff_cnt,
            unaffected_pair_count=unaff_cnt,
            dred_tc_rows=tuple(tc_new),
            dred_has_cycle=has_diag_bits(tc_new, self.num_events),
            full_tc_has_cycle=has_diag_bits(full_tc, self.num_events),
            exact_parity_with_full_tc=exact_parity,
        )


def audit_dred_retraction_claim(
    num_events: int,
    base_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    del_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    claimed_has_cycle: bool,
    claimed_tc_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]] | None = None,
) -> tuple[bool, str]:
    """Fail-closed verifier catching forged DRed retractions (ATK-12)."""
    eng = DRedCycleEngine(num_events, base_edges)
    receipt = eng.retract(del_edges)
    if not receipt.exact_parity_with_full_tc:
        return False, "INTERNAL_DRED_FULL_TC_DIVERGENCE"
    if claimed_has_cycle != receipt.full_tc_has_cycle:
        return (
            False,
            f"FORGED_DRED_RETRACTION_REJECTED: claimed_has_cycle={claimed_has_cycle} "
            f"contradicts surviving_cycle={receipt.full_tc_has_cycle}",
        )
    if claimed_tc_edges is not None:
        claimed_rows = tuple(edges_to_bitrows(num_events, claimed_tc_edges))
        if claimed_rows != receipt.dred_tc_rows:
            return False, "FORGED_DRED_TC_MATRIX_MISMATCH"
    return True, "VERIFIED"
