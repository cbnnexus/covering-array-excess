#!/usr/bin/env python3
"""Independent arithmetic, array and Lean checks for the light-block bound.

The checker uses a separate specification of coverage and the least feasible
height. The bridge imports the proof to derive the bound for this specification.
"""

from __future__ import annotations

from fractions import Fraction
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable

PROJECT_DIR = Path(__file__).resolve().parent



# ============================================================================
# 1. Exact integer arithmetic verification of the coefficients
# ============================================================================

def isqrt_cube_floor(n: int) -> int:
    """Exact floor(n^(1/3)) for nonnegative integer n."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    if n == 0:
        return 0
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** 3 <= n < (lo + 1) ** 3
    return lo


def check_arithmetic() -> dict:
    """Verify exact decimal and rational inequalities for the bound."""
    # Exact 4^(1/3) * 10^17 floor
    c_17 = isqrt_cube_floor(4 * 10 ** 51)
    assert c_17 == 158740105196819947, f"Unexpected floor(10^17 * 4^(1/3)): {c_17}"
    assert c_17 ** 3 < 4 * 10 ** 51 < (c_17 + 1) ** 3

    # Previous coefficient and our claimed value (17 decimal places, rounded down)
    baseline_val_17 = 158740105196819947
    our_val_17 = 158740105206819947
    assert our_val_17 - baseline_val_17 == 10 ** 7  # exactly 10^-10 * 10^17
    # Since 4^(1/3) is irrational, floor(10^17 * (4^(1/3) + 10^-10)) = c_17 + 10^7
    assert (our_val_17 - 10 ** 7) ** 3 < 4 * 10 ** 51 < (our_val_17 + 1 - 10 ** 7) ** 3

    # Rational separator R = 15874010520682 / 10^13
    p = 15874010520682
    q = 10 ** 13
    # Verify R - 10^-10 > 4^(1/3), i.e., (p - 10^3)^3 > 4 * 10^39
    diff = p - 10 ** 3
    assert diff > 0
    lhs = diff ** 3
    rhs = 4 * (q ** 3)
    assert lhs > rhs, f"Separator does not exceed 4^(1/3) + 10^-10: {lhs} <= {rhs}"

    # Verify R > our_val_17 / 10^17
    assert p * 10 ** 4 > our_val_17

    # Also compute 30-digit decimal expansion of 4^(1/3) and 4^(1/3) + 10^-10
    c_30 = isqrt_cube_floor(4 * 10 ** 90)
    c_plus_30 = c_30 + 10 ** 20
    return {
        "cbrt4_30": f"{c_30 // 10**30}.{c_30 % 10**30:030d}",
        "cbrt4_plus_1e_10_30": f"{c_plus_30 // 10**30}.{c_plus_30 % 10**30:030d}",
        "baseline_value_exact_floor_17": f"{baseline_val_17 // 10**17}.{baseline_val_17 % 10**17:017d}",
        "our_value_exact_floor_17": f"{our_val_17 // 10**17}.{our_val_17 % 10**17:017d}",
        "separator_p": p,
        "separator_q": q,
        "separator_margin_cube": lhs - rhs,
    }


# ============================================================================
# 2. Independent CA(N; 2, k, v) verifier and adversarial array generator
# ============================================================================

def verify_covering_array(rows: list[tuple[int, ...]], k: int, v: int) -> None:
    """
    Strictly verify from definition that `rows` is a strength-2 covering array
    CA(N; 2, k, v):
      - N rows, each of length k
      - every entry in {0, ..., v-1}
      - for all c1 != c2 in {0, ..., k-1}, all v^2 ordered pairs (a, b) appear.
    """
    if v < 1:
        raise ValueError("v must be >= 1")
    for r_idx, row in enumerate(rows):
        if len(row) != k:
            raise AssertionError(f"Row {r_idx} has length {len(row)} != {k}")
        for c_idx, val in enumerate(row):
            if not isinstance(val, int) or not (0 <= val < v):
                raise AssertionError(f"Invalid symbol {val!r} at ({r_idx}, {c_idx}) for v={v}")
    for c1 in range(k):
        for c2 in range(c1 + 1, k):
            seen = set()
            for row in rows:
                seen.add((row[c1], row[c2]))
            if len(seen) != v * v:
                raise AssertionError(
                    f"Columns ({c1}, {c2}) covered only {len(seen)}/{v*v} pairs"
                )


def _prime_field_oa(p: int) -> list[tuple[int, ...]]:
    """Standard affine plane OA(p^2; 2, p+1, p) for prime p."""
    rows = []
    for x in range(p):
        for y in range(p):
            row = [x, y] + [(x + m * y) % p for m in range(1, p)]
            rows.append(tuple(row))
    return rows


def _gf4_oa() -> list[tuple[int, ...]]:
    """OA(16; 2, 5, 4) over GF(4) = F_2[t]/(t^2 + t + 1)."""
    # Elements 0, 1, 2 (=t), 3 (=t+1)
    add = [
        [0, 1, 2, 3],
        [1, 0, 3, 2],
        [2, 3, 0, 1],
        [3, 2, 1, 0],
    ]
    mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    rows = []
    for x in range(4):
        for y in range(4):
            row = [x, y] + [add[x][mul[m][y]] for m in (1, 2, 3)]
            rows.append(tuple(row))
    return rows


def _complete_to_v_plus_2(base_oa: list[tuple[int, ...]], v: int) -> list[tuple[int, ...]]:
    """
    Extend an OA(v^2; 2, v+1, v) to a CA(N; 2, v+2, v) by copying column 0 into
    column v+1 on the OA rows and adding v*(v-1) rows covering all off-diagonal
    pairs (a, b) with a != b between columns 0 and v+1.
    """
    rows = [row + (row[0],) for row in base_oa]
    for a in range(v):
        for b in range(v):
            if a != b:
                # Row with a in col 0, b in col v+1, 0 elsewhere
                extra = [a] + [0] * v + [b]
                rows.append(tuple(extra))
    return rows


def _universal_ca(k: int, v: int) -> list[tuple[int, ...]]:
    """
    Universal construction for ANY v >= 1, k >= 2 (composite v included!):
    For each column c in 0..k-1 and each pair (a, b) in {0..v-1}^2,
    put a in column c and b in all other columns.
    Total rows: k * v^2.
    """
    rows = []
    for c in range(k):
        for a in range(v):
            for b in range(v):
                row = [b] * k
                row[c] = a
                rows.append(tuple(row))
    return rows


def _greedy_ca(k: int, v: int, seed: int = 0) -> list[tuple[int, ...]]:
    """Deterministic greedy strength-2 covering array for arbitrary (k, v), including composite v."""
    # Start with all constant rows (covers all (a, a) pairs)
    rows: list[tuple[int, ...]] = [tuple([a] * k) for a in range(v)]
    # Track uncovered pairs per column pair
    uncovered: dict[tuple[int, int], set[tuple[int, int]]] = {}
    for c1 in range(k):
        for c2 in range(c1 + 1, k):
            uncovered[(c1, c2)] = {(a, b) for a in range(v) for b in range(v) if a != b}

    # Deterministically pack rows greedily
    state = seed * 1000003 + 17
    while any(uncovered.values()):
        # Pick first column pair with uncovered pairs
        target_pair = next(cp for cp, s in uncovered.items() if s)
        c1, c2 = target_pair
        a0, b0 = min(uncovered[target_pair])
        row = [-1] * k
        row[c1] = a0
        row[c2] = b0
        # Fill remaining columns to maximize newly covered pairs
        for c in range(k):
            if row[c] != -1:
                continue
            best_sym = 0
            best_gain = -1
            for s in range(v):
                sym = (s + state) % v
                gain = 0
                for prev_c in range(k):
                    if row[prev_c] == -1:
                        continue
                    lo, hi = (prev_c, c) if prev_c < c else (c, prev_c)
                    pair = (row[prev_c], sym) if prev_c < c else (sym, row[prev_c])
                    if pair in uncovered[(lo, hi)]:
                        gain += 1
                if gain > best_gain:
                    best_gain = gain
                    best_sym = sym
            row[c] = best_sym
            state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        trow = tuple(row)
        rows.append(trow)
        for (i, j), s in uncovered.items():
            s.discard((trow[i], trow[j]))
    return rows


def build_independent_adversarial_suite() -> list[tuple[str, int, list[tuple[int, ...]]]]:
    """
    Build an independent suite of covering arrays CA(N; 2, v+2, v) covering:
    - Small exact/tight CAs (v=2, 3)
    - Prime-power OA extensions (v=2, 3, 4, 5, 7)
    - Composite v (v=6) where no projective plane / OA(36;2,7,6) exists!
    - Heavy symbol skew (massive concentration on symbol 0)
    - Coincident / duplicate indexed rows
    - Sparse outlier rows and single-column anomalies
    """
    suite: list[tuple[str, int, list[tuple[int, ...]]]] = []

    # 1. Exact minimal CA(5; 2, 4, 2) (E = 1 = v - 1)
    ca_v2_tight = [
        (0, 0, 0, 0),
        (0, 1, 1, 1),
        (1, 0, 1, 1),
        (1, 1, 0, 1),
        (1, 1, 1, 0),
    ]
    suite.append(("v2_tight_E1", 2, ca_v2_tight))

    # 2. Greedy covering array at v=3, k=5
    ca_v3_greedy = _greedy_ca(5, 3, seed=1)
    suite.append(("v3_greedy", 3, ca_v3_greedy))

    # 3. Prime-power OA completions
    for p in (2, 3, 5, 7):
        oa = _prime_field_oa(p)
        ca = _complete_to_v_plus_2(oa, p)
        suite.append((f"v{p}_oa_extended", p, ca))

    # 4. GF(4) OA completion (v=4, prime power not prime)
    ca_v4 = _complete_to_v_plus_2(_gf4_oa(), 4)
    suite.append(("v4_gf4_extended", 4, ca_v4))

    # 5. Composite v=6 (no OA(36;2,7,6) exists!)
    ca_v6_greedy = _greedy_ca(8, 6, seed=7)
    suite.append(("v6_composite_greedy", 6, ca_v6_greedy))

    # 6. Universal construction for v=3 and v=4
    suite.append(("v3_universal", 3, _universal_ca(5, 3)))
    suite.append(("v4_universal", 4, _universal_ca(6, 4)))

    # 7. Adversarial: heavy duplicate rows (coincident indexed rows)
    suite.append(("v2_heavy_duplicates", 2, ca_v2_tight + [ca_v2_tight[0]] * 15 + [ca_v2_tight[1]] * 7))
    suite.append(("v3_heavy_duplicates", 3, ca_v3_greedy + [ca_v3_greedy[0]] * 20))
    suite.append(("v5_heavy_duplicates", 5, _complete_to_v_plus_2(_prime_field_oa(5), 5) * 2))

    # 8. Adversarial: extreme symbol skew (heavy symbol 0 in all or subset of columns)
    base5 = _complete_to_v_plus_2(_prime_field_oa(5), 5)
    skew5 = list(base5) + [(0,) * 7] * 35 + [(0, 0, 0, 1, 2, 3, 4)] * 10
    suite.append(("v5_extreme_skew", 5, skew5))

    base4 = list(ca_v4)
    # Single column wildly skewed, other columns cycling
    skew4_single_col = base4 + [(0, i % 4, (2 * i) % 4, (3 * i) % 4, (i + 1) % 4, (i + 2) % 4) for i in range(40)]
    suite.append(("v4_single_col_skew", 4, skew4_single_col))

    # 9. Adversarial: sparse outlier rows added to composite v=6
    outliers6 = list(ca_v6_greedy) + [
        (0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0),
        (5, 5, 5, 5, 5, 5, 5, 5),
        (0, 1, 2, 3, 4, 5, 0, 1),
    ]
    suite.append(("v6_composite_outliers", 6, outliers6))

    # Verify every single array in our independent suite from definition
    for name, v, rows in suite:
        verify_covering_array(rows, v + 2, v)

    return suite


def stress_test_proof_identities(
    suite: list[tuple[str, int, list[tuple[int, ...]]]]
) -> dict[str, int]:
    """
    Test counting identities from Proof.md and auxiliary matrix identities
    across an adversarial covering array suite
    (skewed symbols, coincident rows, composite v, sparse outliers), using pure
    exact integer and Fraction arithmetic (no floating point, no external generators).
    """
    stats = {
        "arrays_checked": 0,
        "cuts_checked": 0,
        "cap_checks": 0,
        "light_threshold_checks": 0,
    }
    for arr_idx, (name, v, rows) in enumerate(suite):
        k = v + 2
        N = len(rows)
        E = N - v * v
        assert E >= 0
        b = k * v

        # Build incidence matrix B (N x b), block index x = c * v + sym
        B = [[0] * b for _ in range(N)]
        for r, row in enumerate(rows):
            for c, sym in enumerate(row):
                B[r][c * v + sym] = 1

        # Block counts and excesses
        col_counts = [sum(B[r][x] for r in range(N)) for x in range(b)]
        e = [cnt - v for cnt in col_counts]
        assert all(ex >= 0 for ex in e), f"{name}: negative block excess"
        for c in range(k):
            assert sum(e[c * v : (c + 1) * v]) == E, f"{name}: column excess sum != E"
        assert sum(e) == k * E

        # Pair counts (B^T B) and excess matrix D (diag e, same-col off-diag 0, diff-col d_xy)
        BtB = [[0] * b for _ in range(b)]
        for r in range(N):
            ones = [c * v + rows[r][c] for c in range(k)]
            for x in ones:
                for y in ones:
                    BtB[x][y] += 1

        D = [[0] * b for _ in range(b)]
        for x in range(b):
            cx = x // v
            for y in range(b):
                cy = y // v
                if x == y:
                    D[x][y] = e[x]
                    assert BtB[x][y] == v + e[x]
                elif cx == cy:
                    assert BtB[x][y] == 0
                    D[x][y] = 0
                else:
                    dxy = BtB[x][y] - 1
                    assert dxy >= 0, f"{name}: uncovered cell ({x},{y})"
                    assert dxy <= min(e[x], e[y]), f"{name}: d_xy > min(e_x, e_y)"
                    D[x][y] = dxy

        # Column sums and total of D
        for y in range(b):
            assert sum(D[x][y] for x in range(b)) == k * e[y]
        assert sum(sum(row) for row in D) == k * k * E

        # Row agreements m_rs = (B B^T)_rs, h_r, R_r, L_r, z_r, sqD_r, b_r (auxiliary)
        m = [[0] * N for _ in range(N)]
        for r in range(N):
            rr = rows[r]
            for s in range(r, N):
                rs = rows[s]
                agree = sum(1 for c in range(k) if rr[c] == rs[c])
                m[r][s] = agree
                m[s][r] = agree

        h = [sum(e[c * v + rows[r][c]] for c in range(k)) for r in range(N)]
        assert sum(h) <= (v + E) * k * E

        R = [0] * N
        sqD = [0] * N
        b_weighted = [Fraction(0)] * N
        for r in range(N):
            ones = [c * v + rows[r][c] for c in range(k)]
            for x in ones:
                for y in ones:
                    if x != y:
                        dxy = D[x][y]
                        R[r] += dxy
                        sqD[r] += dxy * dxy
                        b_weighted[r] += Fraction(dxy, 1 + dxy)
            assert sqD[r] <= h[r] * h[r]
        assert sum(b_weighted) == Fraction(k * (k - 1) * E)

        L_slack = [0] * N
        z = [0] * N
        for r in range(N):
            lr = sum((m[r][s] - 1) * (m[r][s] - 2) for s in range(N) if s != r)
            zr = sum(1 for s in range(N) if s != r and m[r][s] == 0)
            assert lr == R[r] + 2 * (1 + E) - 2 * v - 2 * h[r], f"{name}: slack identity failed"
            assert 2 * zr <= lr
            L_slack[r] = lr
            z[r] = zr

        # Gram projection identity: (PB)_ry = (BD)_ry + 1 - e_y
        # and auxiliary squared identity: (P^2 + vP)_rs = (B D B^T)_rs + 2 + E - h_r - h_s
        P = [[(1 if r == s else m[r][s] - 1) for s in range(N)] for r in range(N)]
        BD = [[sum(D[c * v + rows[r][c]][y] for c in range(k)) for y in range(b)] for r in range(N)]
        for r in range(N):
            for y in range(b):
                pb_ry = sum(P[r][s] * B[s][y] for s in range(N))
                assert pb_ry == BD[r][y] + 1 - e[y], f"{name}: PB identity failed"
                assert BD[r][y] <= h[r]
                # Also block Gram identity: sum_s m_rs B_sy = v B_ry + (v+1) + (BD)_ry
                sum_mb = sum(m[r][s] * B[s][y] for s in range(N))
                assert sum_mb == v * B[r][y] + (v + 1) + BD[r][y]

        # Spot-check (or full check for smaller N) auxiliary squared P and centered X identities
        if N <= 70:
            for r in range(N):
                for s in range(N):
                    p2_rs = sum(P[r][u] * P[u][s] for u in range(N))
                    bdbt_rs = sum(BD[r][c * v + rows[s][c]] for c in range(k))
                    assert p2_rs + v * P[r][s] == bdbt_rs + 2 + E - h[r] - h[s]
            # Centered X^T X identity (exact integer form multiplied by v^2)
            # v^2 (X^T X)_xy = v^2 (B^T B)_xy - v (v + e_x) - v (v + e_y) + N
            # Should equal v^2 (v delta_xy + D_xy - 1_{same_col}) - v(e_x + e_y) + E
            for x in range(b):
                for y in range(b):
                    lhs_v2 = v * v * BtB[x][y] - v * (v + e[x]) - v * (v + e[y]) + N
                    same_col = 1 if (x // v == y // v) else 0
                    rhs_v2 = (
                        v * v * ((v if x == y else 0) + D[x][y] - same_col)
                        - v * (e[x] + e[y])
                        + E
                    )
                    assert lhs_v2 == rhs_v2, f"{name}: centered X^T X identity failed"

        # Capped price and dual_price checks (Proof Sec 1) across small & large caps
        for T in (1, 2, 5, 100000000):
            P_cap = [0] * N
            for r in range(N):
                ones = [c * v + rows[r][c] for c in range(k)]
                P_cap[r] = sum(min(T, D[x][y]) for x in ones for y in ones if x != y)
            assert sum(P_cap) <= (T + 1) * k * k * E
            for q_val in (1, 2, max(1, v)):
                for r in range(N):
                    assert 2 * q_val * T * R[r] <= 2 * q_val * T * P_cap[r] + h[r] * (
                        P_cap[r] + T * q_val * q_val
                    )
            stats["cap_checks"] += 1

        # Adversarial cuts G/F: by h_r threshold, by row index parity, duplicate-row split, skewed split
        sorted_by_h = sorted(range(N), key=lambda r: (h[r], r))
        cuts = [
            ("all_G", [True] * N),
            ("low_h_half", [r in set(sorted_by_h[: max(1, N // 2)]) for r in range(N)]),
            ("low_h_80pct", [r in set(sorted_by_h[: max(1, (4 * N) // 5)]) for r in range(N)]),
            ("parity", [(r % 2 == 0) for r in range(N)]),
            ("first_v2", [(r < v * v) for r in range(N)]),
            ("pseudo_rand", [((r * 37 + arr_idx * 13) % 5 != 0) for r in range(N)]),
        ]

        for cut_name, G in cuts:
            # Cut equality and charging (Proof Sec 2)
            cut_val = sum(
                m[r][s] * (m[r][s] - 1)
                for r in range(N) if G[r]
                for s in range(N) if not G[s]
            )
            # auxiliary Cauchy cut bound
            sum_g_sqd = sum(sqD[r] for r in range(N) if G[r])
            sum_f_b = sum(b_weighted[r] for r in range(N) if not G[r])
            assert Fraction(cut_val * cut_val) <= Fraction(2 * sum_g_sqd) * sum_f_b

            # capped cut charging across multiple (T, u)
            for T in (1, 3, 100000000):
                P_cap = [0] * N
                for r in range(N):
                    ones = [c * v + rows[r][c] for c in range(k)]
                    P_cap[r] = sum(min(T, D[x][y]) for x in ones for y in ones if x != y)
                sum_f_p = sum(P_cap[r] for r in range(N) if not G[r])
                sum_g_p = sum(P_cap[r] for r in range(N) if G[r])
                for u in (1, 3, 500 * max(1, v)):
                    assert (
                        2 * u * T * cut_val
                        <= T * sum_g_sqd + u * u * sum_f_p + 2 * u * T * sum_g_p
                    )

            # Adjacency inside G: m_rs = 2
            nbrs = [
                [s for s in range(N) if G[r] and G[s] and m[r][s] == 2]
                for r in range(N)
            ]
            # Degree lower bound (Proof Sec 2)
            for r in range(N):
                if G[r]:
                    cut_r = sum(m[r][s] * (m[r][s] - 1) for s in range(N) if not G[s])
                    assert v <= len(nbrs[r]) + 1 + E + L_slack[r] + cut_r

            # Light / selected block checks (Proof Sec 3 & 4)
            thresholds = sorted({1, max(1, E // 3), max(1, E // 2), E + 1})
            for a_thr in thresholds:
                is_light = [e[x] < a_thr for x in range(b)]
                is_sel = [not is_light[x] for x in range(b)]
                # Per-center neighborhood checks
                w_mat = [[0] * b for _ in range(N)]  # w_{r,y} = d_y^* for light y
                total_bill = 0
                for r in range(N):
                    if not G[r]:
                        continue
                    nr = nbrs[r]
                    # d_y^* for ALL blocks y
                    dy_star = [sum(B[s][y] for s in nr) for y in range(b)]
                    for y in range(b):
                        dis_y = sum(B[u][y] for u in range(N) if m[r][u] == 0)
                        assert dy_star[y] <= 1 + BD[r][y] + dis_y
                        if is_light[y]:
                            w_mat[r][y] = dy_star[y]
                    total_bill += sum(w_mat[r][y] * BD[r][y] for y in range(b) if is_light[y])

                    # Light-agreement neighbor bound (LightLocal.lights)
                    for s in nr:
                        lhs_l = sum(
                            sum(1 for c in range(k) if rows[s][c] == rows[u][c] and is_light[c * v + rows[s][c]])
                            for u in nr
                        )
                        diag_l = sum(1 for c in range(k) if is_light[c * v + rows[s][c]])
                        bd_s = sum(BD[r][c * v + rows[s][c]] for c in range(k) if is_light[c * v + rows[s][c]])
                        assert lhs_l <= diag_l + bd_s + 2 * z[r] + L_slack[s]

                    # Selected double-count identity (LightNeighborhood.count_identity)
                    sel_blocks = [x for x in range(b) if is_sel[x]]
                    if len(nr) <= 35 and len(sel_blocks) <= 60:
                        lhs_c = 0
                        for x in sel_blocks:
                            for y in sel_blocks:
                                if x != y:
                                    c_xy = sum(B[s][x] * B[s][y] for s in nr)
                                    lhs_c += c_xy * c_xy
                        rhs_c = 0
                        for s in nr:
                            for u in nr:
                                j_su = sum(
                                    1
                                    for c in range(k)
                                    if rows[s][c] == rows[u][c] and is_sel[c * v + rows[s][c]]
                                )
                                rhs_c += j_su * (j_su - 1)
                        assert lhs_c == rhs_c

                # Global centered second moment identities (LightGlobal)
                K_max = max(
                    (sum(max(0, m[r][s] - 1) for s in range(N)) for r in range(N) if G[r]),
                    default=0,
                )
                bill_from_C = 0
                for y in range(b):
                    if not is_light[y]:
                        continue
                    S_y = sum(w_mat[r][y] for r in range(N))
                    C_col = [sum(B[r][x] * w_mat[r][y] for r in range(N)) for x in range(b)]
                    assert sum(C_col) == k * S_y
                    sq_C = sum(cx * cx for cx in C_col)
                    sq_w = sum(w_mat[r][y] * w_mat[r][y] for r in range(N))
                    assert sq_C <= S_y * S_y + K_max * sq_w
                    bill_from_C += sum(D[x][y] * C_col[x] for x in range(b))
                assert bill_from_C == total_bill
                stats["light_threshold_checks"] += 1

            stats["cuts_checked"] += 1
        stats["arrays_checked"] += 1

    return stats


# ============================================================================
# 3. Independent Lean 4.9.0 specification & kernel audit
# ============================================================================

BANNED_LEAN_PATTERNS = [
    (r"\baxiom\b", "custom axiom declaration"),
    (r"\bsorry\b", "sorry placeholder"),
    (r"\badmit\b", "admit placeholder"),
    (r"\bunsafe\b", "unsafe declaration"),
    (r"\bpartial\b", "partial (non-terminating) declaration"),
    (r"\bimplemented_by\b", "implemented_by override"),
    (r"\bextern\b", "extern FFI override"),
    (r"\bnative_decide\b", "native_decide (compiler trust)"),
    (r"\bofReduceBool\b", "Lean.ofReduceBool"),
    (r"\btrustCompiler\b", "Lean.trustCompiler"),
    (r"\bskipKernelTC\b", "debug.skipKernelTC"),
    (r"\bmacro\b", "custom macro"),
    (r"\bsyntax\b", "custom syntax"),
    (r"\bnotation\b", "custom notation"),
    (r"\bdeclare_syntax_cat\b", "custom syntax category"),
    (r"\bmetavar\b", "metavar manipulation"),
    (r"\belab\b", "custom elaborator"),
    (r"#eval\b", "embedded #eval"),
]

LEAN_MODULES_ORDERED = [
    "LightNeighborhood",
    "LightLocal",
    "LightGlobal",
    "LightProjection",
    "LightRows",
    "LightWeights",
    "LightScalar",
    "LightFinite",
    "LightArray",
    "LightMinimum",
]

ALLOWED_IMPORTS = {"Lean"} | set(LEAN_MODULES_ORDERED)

INDEPENDENT_BRIDGE_TAIL = r"""
namespace IndependentSpec

/-- Subtraction-free statement of the finite bound, directly on our
    independent definition IndependentSpec.IsCA. -/
theorem finite_exact (v N : _root_.Nat) (hv : 10 ^ 48 ≤ v)
    (A : _root_.Fin N → _root_.Fin (v + 2) → _root_.Fin v)
    (hA : IsCA N (v + 2) v A) :
    ∃ E : _root_.Nat, N = v * v + E ∧ 0 < E ∧
      15874010520682 ^ 3 * (v * v) < 10 ^ 39 * (E ^ 3) := by
  have hge : v * v ≤ N := ca_rows_ge_v_sq N (v + 2) v (by omega) A hA
  have hbound := covering_array_bound A hA hv
  have hvsq : v ^ 2 = v * v := by simp [_root_.Nat.pow_succ]
  rw [hvsq] at hbound
  refine ⟨N - v * v, (_root_.Nat.add_sub_of_le hge).symm, ?_, hbound⟩
  cases hE : N - v * v with
  | zero =>
    rw [hE] at hbound
    have hvpos : 0 < v := _root_.Nat.lt_of_lt_of_le (by decide) hv
    have hpos : 0 < 15874010520682 ^ 3 * (v * v) :=
      _root_.Nat.mul_pos (by decide) (_root_.Nat.mul_pos hvpos hvpos)
    simp only [_root_.Nat.zero_pow (by decide : 0 < 3), _root_.Nat.mul_zero] at hbound
    exact False.elim (_root_.Nat.not_lt_zero _ (_root_.Nat.lt_trans hpos hbound))
  | succ m => exact _root_.Nat.succ_pos m

/-- Our independent CAN agrees identically with LightMinimum.can for every v > 0. -/
theorem CAN_eq_minimum (v : _root_.Nat) (hv : 0 < v) :
    CAN (v + 2) v hv = LightMinimum.can v := by
  apply _root_.Nat.le_antisymm
  · cases (LightMinimum.can_spec v).1 with
    | intro A hA => exact CAN_minimal (v + 2) v hv (LightMinimum.can v) A hA
  · cases CAN_attained (v + 2) v hv with
    | intro A hA => exact (LightMinimum.can_spec v).2 (CAN (v + 2) v hv) ⟨A, hA⟩

/-- Subtraction-free finite bound on our independent CAN(2, v+2, v). -/
theorem CAN_exact (v : _root_.Nat) (hv : 10 ^ 48 ≤ v) :
    let hv0 : 0 < v := _root_.Nat.lt_of_lt_of_le (by decide) hv
    ∃ E : _root_.Nat, CAN (v + 2) v hv0 = v * v + E ∧ 0 < E ∧
      15874010520682 ^ 3 * (v * v) < 10 ^ 39 * (E ^ 3) := by
  intro hv0
  cases CAN_attained (v + 2) v hv0 with
  | intro A hA => exact finite_exact v (CAN (v + 2) v hv0) hv A hA

/-- Subtraction-free rational liminf bound on our independent CAN(2, v+2, v):
    for every nonnegative rational p/q strictly below 4^(1/3) + 10^-10,
    for every v >= 10^48, writing CAN(2, v+2, v) = v^2 + E, we have
    p^3 * v^2 < q^3 * E^3 (i.e. E / v^(2/3) > p / q). -/
theorem liminf_rational (p q : _root_.Nat) (hq : 0 < q)
    (hbelow : 10 ^ 10 * p ≤ q ∨ (10 ^ 10 * p - q) ^ 3 < 4 * (10 ^ 10 * q) ^ 3) :
    ∀ v : _root_.Nat, (hv : 10 ^ 48 ≤ v) →
      let hv0 : 0 < v := _root_.Nat.lt_of_lt_of_le (by decide) hv
      ∃ E : _root_.Nat, CAN (v + 2) v hv0 = v * v + E ∧
        p ^ 3 * (v * v) < q ^ 3 * (E ^ 3) := by
  -- First show p * 10^13 < 15874010520682 * q
  have hsep : p * 10 ^ 13 < 15874010520682 * q := by
    cases hbelow with
    | inl hsmall =>
      have h1 : 10 ^ 10 * (p * 10 ^ 13) ≤ q * 10 ^ 13 := by
        have := _root_.Nat.mul_le_mul_right (10 ^ 13) hsmall
        simpa [_root_.Nat.mul_assoc] using this
      have h2 : q * 10 ^ 13 < 10 ^ 10 * (15874010520682 * q) := by
        have hlt : 10 ^ 13 < 10 ^ 10 * 15874010520682 := by decide
        have := _root_.Nat.mul_lt_mul_of_pos_right hlt hq
        rw [_root_.Nat.mul_comm q (10 ^ 13), ← _root_.Nat.mul_assoc]
        exact this
      exact _root_.Nat.lt_of_mul_lt_mul_left (_root_.Nat.lt_of_le_of_lt h1 h2)
    | inr hcube =>
      -- Compare cubes: ((10^10 * p - q) * 10^13)^3 < 4 * (10^23 * q)^3 < ((15874010520682 - 10^3) * 10^10 * q)^3
      have hL : ((10 ^ 10 * p - q) * 10 ^ 13) ^ 3 < 4 * (10 ^ 23 * q) ^ 3 := by
        have h := _root_.Nat.mul_lt_mul_of_pos_right hcube (by decide : 0 < (10 ^ 13) ^ 3)
        rw [← _root_.Nat.mul_pow] at h
        rw [_root_.Nat.mul_assoc 4, ← _root_.Nat.mul_pow] at h
        have hrew : 10 ^ 10 * q * 10 ^ 13 = 10 ^ 23 * q := by
          have : 10 ^ 10 * 10 ^ 13 = 10 ^ 23 := by decide
          rw [_root_.Nat.mul_right_comm, this]
        rw [hrew] at h
        exact h
      have hR : 4 * (10 ^ 23 * q) ^ 3 < ((15874010520682 - 10 ^ 3) * (10 ^ 10 * q)) ^ 3 := by
        have hbase : 4 * (10 ^ 13) ^ 3 < (15874010520682 - 10 ^ 3) ^ 3 := separator_exceeds_target.2
        have hpos : 0 < (10 ^ 10 * q) ^ 3 := _root_.Nat.pow_pos (_root_.Nat.mul_pos (by decide) hq)
        have h := _root_.Nat.mul_lt_mul_of_pos_right hbase hpos
        rw [_root_.Nat.mul_assoc 4, ← _root_.Nat.mul_pow, ← _root_.Nat.mul_pow] at h
        have hrew : 10 ^ 13 * (10 ^ 10 * q) = 10 ^ 23 * q := by
          have : 10 ^ 13 * 10 ^ 10 = 10 ^ 23 := by decide
          rw [← _root_.Nat.mul_assoc, this]
        rw [hrew] at h
        exact h
      have hlt3 := _root_.Nat.lt_trans hL hR
      have hlin : (10 ^ 10 * p - q) * 10 ^ 13 < (15874010520682 - 10 ^ 3) * (10 ^ 10 * q) := by
        cases _root_.Nat.lt_or_ge ((10 ^ 10 * p - q) * 10 ^ 13) ((15874010520682 - 10 ^ 3) * (10 ^ 10 * q)) with
        | inl hlt => exact hlt
        | inr hge => exact False.elim (_root_.Nat.not_le_of_gt hlt3 (_root_.Nat.pow_le_pow_left hge 3))
      -- Clear subtraction on both sides
      have hsub1 : (10 ^ 10 * p - q) * 10 ^ 13 = 10 ^ 10 * (p * 10 ^ 13) - q * 10 ^ 13 := by
        rw [_root_.Nat.mul_sub_right_distrib, _root_.Nat.mul_assoc]
      have hsub2 : (15874010520682 - 10 ^ 3) * (10 ^ 10 * q) =
          10 ^ 10 * (15874010520682 * q) - q * 10 ^ 13 := by
        rw [_root_.Nat.mul_sub_right_distrib]
        have heq1 : 15874010520682 * (10 ^ 10 * q) = 10 ^ 10 * (15874010520682 * q) := by
          rw [_root_.Nat.mul_left_comm]
        have heq2 : 10 ^ 3 * (10 ^ 10 * q) = q * 10 ^ 13 := by
          have : 10 ^ 3 * 10 ^ 10 = 10 ^ 13 := by decide
          rw [← _root_.Nat.mul_assoc, this, _root_.Nat.mul_comm]
        rw [heq1, heq2]
      rw [hsub1, hsub2] at hlin
      omega
  intro v hv hv0
  obtain ⟨E, hCAN, _, hfin⟩ := CAN_exact v hv
  refine ⟨E, hCAN, ?_⟩
  have h1 : (p * 10 ^ 13) ^ 3 * (v * v) ≤ (15874010520682 * q) ^ 3 * (v * v) :=
    _root_.Nat.mul_le_mul_right (v * v) (_root_.Nat.pow_le_pow_left (_root_.Nat.le_of_lt hsep) 3)
  have h2 : q ^ 3 * (15874010520682 ^ 3 * (v * v)) < q ^ 3 * (10 ^ 39 * E ^ 3) :=
    _root_.Nat.mul_lt_mul_of_pos_left hfin (_root_.Nat.pow_pos hq)
  have hpow39 : (10 ^ 13) ^ 3 = 10 ^ 39 := by decide
  have hlhs : (p * 10 ^ 13) ^ 3 * (v * v) = 10 ^ 39 * (p ^ 3 * (v * v)) := by
    rw [_root_.Nat.mul_pow, hpow39, _root_.Nat.mul_comm (p ^ 3), _root_.Nat.mul_assoc]
  have hmid : (15874010520682 * q) ^ 3 * (v * v) = q ^ 3 * (15874010520682 ^ 3 * (v * v)) := by
    rw [_root_.Nat.mul_pow, _root_.Nat.mul_comm (15874010520682 ^ 3), _root_.Nat.mul_assoc]
  have hrhs : q ^ 3 * (10 ^ 39 * E ^ 3) = 10 ^ 39 * (q ^ 3 * E ^ 3) := by
    rw [_root_.Nat.mul_left_comm]
  rw [hlhs, hmid] at h1
  rw [hrhs] at h2
  exact _root_.Nat.lt_of_mul_lt_mul_left (_root_.Nat.lt_of_le_of_lt h1 h2)

end IndependentSpec

#print axioms IndependentSpec.finite_exact
#print axioms IndependentSpec.CAN_eq_minimum
#print axioms IndependentSpec.CAN_exact
#print axioms IndependentSpec.liminf_rational
"""

STANDALONE_LEAN_SPEC = r"""
namespace IndependentSpec

/-- Textbook definition of a strength-2 covering array CA(N; 2, k, v):
    any function Fin N -> Fin k -> Fin v (allowing arbitrary symbol counts
    and coincident indexed rows) covering every ordered pair of symbols
    in every pair of distinct columns. -/
def IsCA (N k v : _root_.Nat) (A : _root_.Fin N → _root_.Fin k → _root_.Fin v) : Prop :=
  ∀ c₁ c₂ : _root_.Fin k, c₁ ≠ c₂ →
    ∀ a b : _root_.Fin v, ∃ r : _root_.Fin N, A r c₁ = a ∧ A r c₂ = b

/-- Exact integer check: (15874010520682/10^13 - 10^-10)^3 > 4,
    so 15874010520682/10^13 > 4^(1/3) + 10^-10. -/
theorem separator_exceeds_target :
    10 ^ 3 < 15874010520682 ∧ 4 * 10 ^ 39 < (15874010520682 - 10 ^ 3) ^ 3 := by
  decide

/-- Exact integer check: table value 1.58740105196819947 is floor(10^17 * 4^(1/3)) / 10^17,
    and claimed value 1.58740105206819947 is floor(10^17 * (4^(1/3) + 10^-10)) / 10^17. -/
theorem decimal_values_exact :
    158740105196819947 ^ 3 < 4 * 10 ^ 51 ∧
    4 * 10 ^ 51 < 158740105196819948 ^ 3 ∧
    (158740105206819947 - 10 ^ 7) ^ 3 < 4 * 10 ^ 51 ∧
    4 * 10 ^ 51 < (158740105206819948 - 10 ^ 7) ^ 3 ∧
    158740105206819947 < 15874010520682 * 10 ^ 4 := by
  decide

/-- Independent proof that any strength-2 CA with k >= 2 satisfies N >= v^2. -/
theorem ca_rows_ge_v_sq (N k v : _root_.Nat) (hk : 2 ≤ k)
    (A : _root_.Fin N → _root_.Fin k → _root_.Fin v) (hA : IsCA N k v A) :
    v * v ≤ N := by
  let c0 : _root_.Fin k := ⟨0, _root_.Nat.lt_of_lt_of_le (by decide) hk⟩
  let c1 : _root_.Fin k := ⟨1, _root_.Nat.lt_of_lt_of_le (by decide) hk⟩
  have hne : c0 ≠ c1 := by
    intro h
    have := congrArg _root_.Fin.val h
    exact _root_.Nat.zero_ne_one this
  have hsurj : ∀ p : _root_.Fin (v * v), ∃ r : _root_.Fin N,
      (A r c0).val * v + (A r c1).val = p.val := by
    intro p
    have hv : 0 < v := by
      cases v with
      | zero => exact False.elim (_root_.Nat.not_lt_zero _ p.isLt)
      | succ n => exact _root_.Nat.succ_pos n
    have hq : p.val / v < v := _root_.Nat.div_lt_of_lt_mul p.isLt
    have hr : p.val % v < v := _root_.Nat.mod_lt p.val hv
    have hex := hA c0 c1 hne ⟨p.val / v, hq⟩ ⟨p.val % v, hr⟩
    cases hex with
    | intro row hpair =>
      refine ⟨row, ?_⟩
      have h0v : (A row c0).val = p.val / v := congrArg _root_.Fin.val hpair.1
      have h1v : (A row c1).val = p.val % v := congrArg _root_.Fin.val hpair.2
      rw [h0v, h1v, _root_.Nat.mul_comm]
      exact _root_.Nat.div_add_mod p.val v
  let f : _root_.Fin (v * v) → _root_.Fin N := fun p => Classical.choose (hsurj p)
  have hf_inj : ∀ p₁ p₂ : _root_.Fin (v * v), f p₁ = f p₂ → p₁ = p₂ := by
    intro p₁ p₂ hEq
    have hp₁ := Classical.choose_spec (hsurj p₁)
    have hp₂ := Classical.choose_spec (hsurj p₂)
    have hEq' : Classical.choose (hsurj p₁) = Classical.choose (hsurj p₂) := hEq
    apply _root_.Fin.ext
    rw [← hp₁, ← hp₂, hEq']
  have pigeon : ∀ m n : _root_.Nat, (g : _root_.Fin m → _root_.Fin n) →
      (∀ x y, g x = g y → x = y) → m ≤ n := by
    intro m
    induction m with
    | zero => intro _ _ _; exact _root_.Nat.zero_le _
    | succ m ih =>
      intro n g hg
      cases n with
      | zero => exact False.elim (_root_.Fin.elim0 (g ⟨0, _root_.Nat.succ_pos m⟩))
      | succ n =>
        apply _root_.Nat.succ_le_succ
        let last : _root_.Fin (m + 1) := ⟨m, _root_.Nat.lt_succ_self m⟩
        let lastVal : _root_.Fin (n + 1) := g last
        let g' : _root_.Fin m → _root_.Fin n := fun x =>
          let y := g ⟨x.val, _root_.Nat.lt_succ_of_lt x.isLt⟩
          if hlt : y.val < n then ⟨y.val, hlt⟩
          else
            have hne_last : (⟨x.val, _root_.Nat.lt_succ_of_lt x.isLt⟩ : _root_.Fin (m + 1)) ≠ last := by
              intro h; exact _root_.Nat.ne_of_lt x.isLt (congrArg _root_.Fin.val h)
            have hy_ne : y ≠ lastVal := fun h => hne_last (hg _ _ h)
            have hy_eq : y.val = n := _root_.Nat.le_antisymm (_root_.Nat.le_of_lt_succ y.isLt) (_root_.Nat.le_of_not_lt hlt)
            have hlv_lt : lastVal.val < n := by
              have hle : lastVal.val ≤ n := _root_.Nat.le_of_lt_succ lastVal.isLt
              cases _root_.Nat.eq_or_lt_of_le hle with
              | inl heq => exact False.elim (hy_ne (_root_.Fin.ext (hy_eq.trans heq.symm)))
              | inr hlt' => exact hlt'
            ⟨lastVal.val, hlv_lt⟩
        apply ih n g'
        intro x₁ x₂ heq
        have hx₁_ne : (⟨x₁.val, _root_.Nat.lt_succ_of_lt x₁.isLt⟩ : _root_.Fin (m + 1)) ≠ last :=
          fun h => _root_.Nat.ne_of_lt x₁.isLt (congrArg _root_.Fin.val h)
        have hx₂_ne : (⟨x₂.val, _root_.Nat.lt_succ_of_lt x₂.isLt⟩ : _root_.Fin (m + 1)) ≠ last :=
          fun h => _root_.Nat.ne_of_lt x₂.isLt (congrArg _root_.Fin.val h)
        have hy₁_ne : g ⟨x₁.val, _root_.Nat.lt_succ_of_lt x₁.isLt⟩ ≠ lastVal :=
          fun h => hx₁_ne (hg _ _ h)
        have hy₂_ne : g ⟨x₂.val, _root_.Nat.lt_succ_of_lt x₂.isLt⟩ ≠ lastVal :=
          fun h => hx₂_ne (hg _ _ h)
        dsimp only [g'] at heq
        split at heq <;> split at heq
        · rename_i h₁ h₂
          have hvEq : (g ⟨x₁.val, _root_.Nat.lt_succ_of_lt x₁.isLt⟩).val =
                      (g ⟨x₂.val, _root_.Nat.lt_succ_of_lt x₂.isLt⟩).val :=
            congrArg (fun z : _root_.Fin n => z.val) heq
          have hfEq := hg _ _ (_root_.Fin.ext hvEq)
          exact _root_.Fin.ext (congrArg (fun z : _root_.Fin (m + 1) => z.val) hfEq)
        · rename_i h₁ h₂
          have hvEq : (g ⟨x₁.val, _root_.Nat.lt_succ_of_lt x₁.isLt⟩).val = lastVal.val :=
            congrArg (fun z : _root_.Fin n => z.val) heq
          exact False.elim (hy₁_ne (_root_.Fin.ext hvEq))
        · rename_i h₁ h₂
          have hvEq : lastVal.val = (g ⟨x₂.val, _root_.Nat.lt_succ_of_lt x₂.isLt⟩).val :=
            congrArg (fun z : _root_.Fin n => z.val) heq
          exact False.elim (hy₂_ne (_root_.Fin.ext hvEq.symm))
        · rename_i h₁ h₂
          have hy₁_eq : (g ⟨x₁.val, _root_.Nat.lt_succ_of_lt x₁.isLt⟩).val = n :=
            _root_.Nat.le_antisymm (_root_.Nat.le_of_lt_succ (g _).isLt) (_root_.Nat.le_of_not_lt h₁)
          have hy₂_eq : (g ⟨x₂.val, _root_.Nat.lt_succ_of_lt x₂.isLt⟩).val = n :=
            _root_.Nat.le_antisymm (_root_.Nat.le_of_lt_succ (g _).isLt) (_root_.Nat.le_of_not_lt h₂)
          have hfEq := hg _ _ (_root_.Fin.ext (hy₁_eq.trans hy₂_eq.symm))
          exact _root_.Fin.ext (congrArg (fun z : _root_.Fin (m + 1) => z.val) hfEq)
  exact pigeon (v * v) N f hf_inj

/-- Independent existence of a CA(k * v^2; 2, k, v) for all v >= 1. -/
theorem ca_exists (k v : _root_.Nat) (hv : 0 < v) :
    ∃ N : _root_.Nat, ∃ A : _root_.Fin N → _root_.Fin k → _root_.Fin v, IsCA N k v A := by
  refine ⟨k * (v * v), fun r c =>
    let colIdx := r.val / (v * v)
    let rem := r.val % (v * v)
    let a := rem / v
    let b := rem % v
    if c.val = colIdx then
      ⟨a, _root_.Nat.div_lt_of_lt_mul (_root_.Nat.mod_lt r.val (_root_.Nat.mul_pos hv hv))⟩
    else
      ⟨b, _root_.Nat.mod_lt rem hv⟩, ?_⟩
  intro c₁ c₂ hne a b
  have hvv : 0 < v * v := _root_.Nat.mul_pos hv hv
  have hrem_lt : a.val * v + b.val < v * v := by
    have ha1 : a.val + 1 ≤ v := a.isLt
    have hmul : (a.val + 1) * v ≤ v * v := _root_.Nat.mul_le_mul_right v ha1
    have hadd : a.val * v + b.val < a.val * v + v := _root_.Nat.add_lt_add_left b.isLt (a.val * v)
    have hrew : (a.val + 1) * v = a.val * v + v := by rw [_root_.Nat.add_mul, _root_.Nat.one_mul]
    rw [hrew] at hmul
    exact _root_.Nat.lt_of_lt_of_le hadd hmul
  have hr_lt : c₁.val * (v * v) + (a.val * v + b.val) < k * (v * v) := by
    have hc1 : c₁.val + 1 ≤ k := c₁.isLt
    have hmul : (c₁.val + 1) * (v * v) ≤ k * (v * v) := _root_.Nat.mul_le_mul_right (v * v) hc1
    have hadd : c₁.val * (v * v) + (a.val * v + b.val) < c₁.val * (v * v) + v * v :=
      _root_.Nat.add_lt_add_left hrem_lt _
    have hrew : (c₁.val + 1) * (v * v) = c₁.val * (v * v) + v * v := by
      rw [_root_.Nat.add_mul, _root_.Nat.one_mul]
    rw [hrew] at hmul
    exact _root_.Nat.lt_of_lt_of_le hadd hmul
  refine ⟨⟨c₁.val * (v * v) + (a.val * v + b.val), hr_lt⟩, ?_, ?_⟩
  · have hdiv : (c₁.val * (v * v) + (a.val * v + b.val)) / (v * v) = c₁.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_div_right _ _ hvv, _root_.Nat.div_eq_of_lt hrem_lt, _root_.Nat.zero_add]
    have hmod : (c₁.val * (v * v) + (a.val * v + b.val)) % (v * v) = a.val * v + b.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right, _root_.Nat.mod_eq_of_lt hrem_lt]
    have hdiv_a : (a.val * v + b.val) / v = a.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_div_right _ _ hv, _root_.Nat.div_eq_of_lt b.isLt, _root_.Nat.zero_add]
    simp only [hdiv, hmod, hdiv_a, ite_true]
  · have hdiv : (c₁.val * (v * v) + (a.val * v + b.val)) / (v * v) = c₁.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_div_right _ _ hvv, _root_.Nat.div_eq_of_lt hrem_lt, _root_.Nat.zero_add]
    have hmod : (c₁.val * (v * v) + (a.val * v + b.val)) % (v * v) = a.val * v + b.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right, _root_.Nat.mod_eq_of_lt hrem_lt]
    have hmod_b : (a.val * v + b.val) % v = b.val := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right, _root_.Nat.mod_eq_of_lt b.isLt]
    have hne_val : c₂.val ≠ c₁.val := fun h => hne (_root_.Fin.ext h.symm)
    simp only [hdiv, hmod, hmod_b, hne_val, ite_false]

/-- Well-ordering on Nat using only Classical.em and ordinary induction. -/
theorem nat_least (P : _root_.Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → m ≤ n := by
  have aux : ∀ B : _root_.Nat, (∃ n, n ≤ B ∧ P n) → ∃ m, P m ∧ ∀ x, P x → m ≤ x := by
    intro B
    induction B with
    | zero =>
      intro hex
      cases hex with
      | intro n hn =>
        have hz : n = 0 := _root_.Nat.le_zero.mp hn.1
        rw [hz] at hn
        exact ⟨0, hn.2, fun x _ => _root_.Nat.zero_le x⟩
    | succ B ih =>
      intro hex
      cases Classical.em (∃ n, n ≤ B ∧ P n) with
      | inl hle => exact ih hle
      | inr hnot =>
        cases hex with
        | intro n hn =>
          have heq : n = B + 1 := by
            cases _root_.Nat.eq_or_lt_of_le hn.1 with
            | inl h1 => exact h1
            | inr hlt => exact False.elim (hnot ⟨n, _root_.Nat.le_of_lt_succ hlt, hn.2⟩)
          rw [heq] at hn
          refine ⟨B + 1, hn.2, ?_⟩
          intro x hx
          cases _root_.Nat.lt_or_ge x (B + 1) with
          | inl hgt => exact False.elim (hnot ⟨x, _root_.Nat.le_of_lt_succ hgt, hx⟩)
          | inr h1 => exact h1
  cases h with
  | intro n hn => exact aux n ⟨n, _root_.Nat.le_refl n, hn⟩

/-- Exact minimum CAN(2, k, v) characterized via well-ordering on Nat. -/
noncomputable def CAN (k v : _root_.Nat) (hv : 0 < v) : _root_.Nat :=
  Classical.choose (nat_least (fun N => ∃ A : _root_.Fin N → _root_.Fin k → _root_.Fin v, IsCA N k v A) (ca_exists k v hv))

theorem CAN_attained (k v : _root_.Nat) (hv : 0 < v) :
    ∃ A : _root_.Fin (CAN k v hv) → _root_.Fin k → _root_.Fin v, IsCA (CAN k v hv) k v A :=
  (Classical.choose_spec (nat_least (fun N => ∃ A : _root_.Fin N → _root_.Fin k → _root_.Fin v, IsCA N k v A) (ca_exists k v hv))).1

theorem CAN_minimal (k v : _root_.Nat) (hv : 0 < v) (N : _root_.Nat)
    (A : _root_.Fin N → _root_.Fin k → _root_.Fin v) (hA : IsCA N k v A) :
    CAN k v hv ≤ N :=
  (Classical.choose_spec (nat_least (fun N => ∃ A : _root_.Fin N → _root_.Fin k → _root_.Fin v, IsCA N k v A) (ca_exists k v hv))).2 N ⟨A, hA⟩

end IndependentSpec

#print axioms IndependentSpec.separator_exceeds_target
#print axioms IndependentSpec.decimal_values_exact
#print axioms IndependentSpec.ca_rows_ge_v_sq
#print axioms IndependentSpec.ca_exists
#print axioms IndependentSpec.CAN_attained
#print axioms IndependentSpec.CAN_minimal
"""


def strip_lean_comments(src: str) -> str:
    """Remove Lean line comments (-- ...) and nested block comments (/- ... -/)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\":
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def audit_lean_source_safety(path: Path) -> list[str]:
    """Scan a Lean source file (outside comments/strings) for banned constructs and imports."""
    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    findings = []
    for pat, label in BANNED_LEAN_PATTERNS:
        for m in re.finditer(pat, code):
            line_no = code[: m.start()].count("\n") + 1
            findings.append(f"{path.name}:{line_no}: matched {label} ({m.group(0)!r})")
    # Check imports strictly
    for line_no, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import "):
            mod = stripped[len("import "):].strip()
            if mod not in ALLOWED_IMPORTS:
                findings.append(f"{path.name}:{line_no}: unexpected import {mod!r}")
        if stripped.startswith("set_option "):
            opt = stripped[len("set_option "):].split()[0]
            if opt not in {"maxHeartbeats", "maxRecDepth"}:
                findings.append(f"{path.name}:{line_no}: unexpected set_option {opt!r}")
    # Check for suspicious redefinitions of core types
    for core_name in ("Nat", "Fin", "Prop", "Exists", "And", "Or", "Eq", "LT", "LE"):
        for m in re.finditer(rf"\b(?:inductive|structure|def|abbrev|class)\s+{core_name}\b", code):
            line_no = code[: m.start()].count("\n") + 1
            findings.append(f"{path.name}:{line_no}: redefines core symbol {core_name}")
    return findings


def run_lean_multimodule_bridge(lean_exe: Path) -> tuple[dict[str, list[str]], list[str]]:
    """
    Independently compile all 10 proof modules as separate .olean files
    in a brand-new isolated temp directory using --trust=0 -j 1 (no pre-existing .olean files), then compile our own IndependentBridge.lean importing LightArray
    and LightMinimum, and audit every axiom printed by the Lean kernel.
    """
    # 1. Static safety audit of every source file
    all_findings: list[str] = []
    for mod in LEAN_MODULES_ORDERED:
        src = PROJECT_DIR / f"{mod}.lean"
        if not src.exists():
            raise FileNotFoundError(f"Missing Lean source: {src}")
        all_findings.extend(audit_lean_source_safety(src))
    if all_findings:
        raise AssertionError("Static safety audit failed:\n  " + "\n  ".join(all_findings))

    # 2. Isolated multi-module compilation with --trust=0 -j 1
    tmpdir = Path(tempfile.mkdtemp(prefix="lean_bridge_"))
    module_logs: list[str] = []
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmpdir)
        for mod in LEAN_MODULES_ORDERED:
            src_orig = PROJECT_DIR / f"{mod}.lean"
            dst_src = tmpdir / f"{mod}.lean"
            dst_olean = tmpdir / f"{mod}.olean"
            shutil.copyfile(src_orig, dst_src)
            proc = subprocess.run(
                [str(lean_exe), "--trust=0", "-j", "1", "-o", str(dst_olean), str(dst_src)],
                cwd=str(tmpdir),
                env=env,
                capture_output=True,
                encoding="utf-8",
                timeout=600,
            )
            if proc.returncode != 0 or proc.stderr.strip():
                raise AssertionError(
                    f"Module {mod}.lean failed (--trust=0): rc={proc.returncode}\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            module_logs.append(f"{mod}.lean: OK (--trust=0, .olean built)")

        # 3. Compile our independent specification + bridge importing LightArray and LightMinimum
        bridge_src = (
            "import LightArray\n"
            "import LightMinimum\n"
            + STANDALONE_LEAN_SPEC
            + "\n"
            + INDEPENDENT_BRIDGE_TAIL
        )
        bridge_file = tmpdir / "IndependentBridge.lean"
        bridge_file.write_text(bridge_src, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_exe), "--trust=0", "-j", "1", str(bridge_file)],
            cwd=str(tmpdir),
            env=env,
            capture_output=True,
            encoding="utf-8",
            timeout=600,
        )
        if proc.returncode != 0 or proc.stderr.strip():
            raise AssertionError(
                f"IndependentBridge.lean failed (--trust=0): rc={proc.returncode}\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
        axioms = parse_printed_axioms(proc.stdout)
        return axioms, module_logs
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


def run_lean_isolated(lean_exe: Path, source_text: str) -> tuple[int, str, str]:
    """Compile a Lean source string in a fresh empty temp dir with --trust=0 -j 1."""
    tmpdir = Path(tempfile.mkdtemp(prefix="lean_check_"))
    try:
        src_file = tmpdir / "Check.lean"
        src_file.write_text(source_text, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_exe), "--trust=0", "-j", "1", str(src_file)],
            cwd=str(tmpdir),
            capture_output=True,
            encoding="utf-8",
            timeout=600,
        )
        return proc.returncode, proc.stdout, proc.stderr
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


def parse_printed_axioms(stdout: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` output into {theorem_name: [axioms]}."""
    result: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
        if m_dep:
            name = m_dep.group(1)
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            result[name] = axs
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_none:
            result[m_none.group(1)] = []
    return result


def main() -> int:
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE so assertions are active.")
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python check.py [path-to-lean]")
    exe = sys.argv[1] if len(sys.argv) == 2 else shutil.which("lean")
    if not exe:
        raise SystemExit("Pass the path to Lean 4.9.0 or put lean on PATH.")
    lean_exe = Path(exe).absolute()
    version = subprocess.check_output([str(lean_exe), "--version"], cwd=str(PROJECT_DIR), encoding="utf-8")
    if not re.search(r"version 4\.9\.0[, )]", version):
        raise SystemExit("Expected Lean 4.9.0, found " + version.strip())
    print(version.strip())
    # An elan proxy may select another version in an empty temporary directory.
    prefix = subprocess.check_output([str(lean_exe), "--print-prefix"], cwd=str(PROJECT_DIR), encoding="utf-8").strip()
    lean_exe = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    print("=== [1] Independent Exact Arithmetic Check ===")
    arith = check_arithmetic()
    for k, val in arith.items():
        print(f"  {k}: {val}")

    print("\n=== [2] Independent Adversarial Covering Array Suite ===")
    suite = build_independent_adversarial_suite()
    for name, v, rows in suite:
        N = len(rows)
        E = N - v * v
        n_unique = len(set(rows))
        print(f"  PASS {name:24s} v={v:2d} k={v+2:2d} N={N:4d} E={E:4d} unique_rows={n_unique:4d}")
    print(f"  Verified {len(suite)} independent adversarial covering arrays from definition.")

    print("\n=== [2b] Independent Exact Stress-Test of Counting and Matrix Identities ===")
    st = stress_test_proof_identities(suite)
    for k, val in st.items():
        print(f"  PASS {k}: {val}")

    print("\n=== [3] Independent Lean 4.9.0 Standalone Spec Check (--trust=0) ===")
    if not lean_exe.exists():
        print(f"  ERROR: Lean executable not found at {lean_exe}")
        return 1
    rc, out, err = run_lean_isolated(lean_exe, STANDALONE_LEAN_SPEC)
    if rc != 0 or err.strip():
        print(f"  FAIL standalone spec: rc={rc}\nSTDOUT:\n{out}\nSTDERR:\n{err}")
        return 1
    axioms = parse_printed_axioms(out)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for thm, axs in axioms.items():
        bad = [a for a in axs if a not in allowed]
        assert not bad, f"Unexpected axioms on {thm}: {bad}"
        print(f"  PASS {thm}: axioms={axs}")
    assert len(axioms) == 6, f"Expected 6 theorem axiom reports, got {len(axioms)}"

    print("\n=== [4] Independent Multi-Module Lean 4.9.0 Audit & Bridge (--trust=0) ===")
    bridge_axioms, mod_logs = run_lean_multimodule_bridge(lean_exe)
    for line in mod_logs:
        print(f"  {line}")
    expected_bridge_thms = [
        "IndependentSpec.separator_exceeds_target",
        "IndependentSpec.decimal_values_exact",
        "IndependentSpec.ca_rows_ge_v_sq",
        "IndependentSpec.ca_exists",
        "IndependentSpec.CAN_attained",
        "IndependentSpec.CAN_minimal",
        "IndependentSpec.finite_exact",
        "IndependentSpec.CAN_eq_minimum",
        "IndependentSpec.CAN_exact",
        "IndependentSpec.liminf_rational",
    ]
    for thm in expected_bridge_thms:
        assert thm in bridge_axioms, f"Missing axiom report for {thm}"
        axs = bridge_axioms[thm]
        bad = [a for a in axs if a not in allowed]
        assert not bad, f"Disallowed axioms on {thm}: {bad}"
        print(f"  PASS {thm}: axioms={axs}")

    print("\nALL INDEPENDENT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
