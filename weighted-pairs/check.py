#!/usr/bin/env python3
"""Independent exact checker for the weighted-pairs strength-2 covering array lower bounds.

Standard library only; uses exact arbitrary-precision integers and Fractions.
Usage:
    python check.py [lower_bounds.csv] [ca_table.csv.gz] [Smolen_lb2_data.zip]
"""

import csv
import gzip
import random
import re
import sys
import zipfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact multivariate polynomial arithmetic over Z
# ---------------------------------------------------------------------------

def poly_clean(p):
    return {m: c for m, c in p.items() if c != 0}


def poly_const(c, nvars):
    return {} if c == 0 else {(0,) * nvars: int(c)}


def poly_var(idx, nvars):
    m = [0] * nvars
    m[idx] = 1
    return {tuple(m): 1}


def poly_add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
    return poly_clean(out)


def poly_sub(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) - c
    return poly_clean(out)


def poly_mul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            out[m] = out.get(m, 0) + ca * cb
    return poly_clean(out)


def poly_pow(a, k, nvars):
    res = poly_const(1, nvars)
    base = a
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return res


def poly_scale(a, s):
    return {} if s == 0 else {m: c * s for m, c in a.items()}


def eval_lean_poly_2var(expr_text):
    s = re.sub(r"\s+", "", expr_text)
    p = {}
    for t in s.split("+"):
        if not t:
            continue
        coeff, pw, pe = 1, 0, 0
        for fac in t.split("*"):
            if fac.isdigit():
                coeff *= int(fac)
            elif fac == "w":
                pw += 1
            elif fac == "e":
                pe += 1
            elif fac.startswith("w^"):
                pw += int(fac[2:])
            elif fac.startswith("e^"):
                pe += int(fac[2:])
            else:
                raise ValueError(f"Unexpected factor {fac!r} in {t!r}")
        p[(pw, pe)] = p.get((pw, pe), 0) + coeff
    return poly_clean(p)


def extract_lean_def_body(lean_text, def_name):
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*\([^)]*\)\s*:\s*Nat\s*:=\s*(.*?)(?=\n(?:def|theorem|set_option|#print|end)\b)",
        lean_text,
        re.S,
    )
    if not m:
        raise RuntimeError(f"Could not extract def {def_name}")
    return m.group(1).strip()


def verify_symbolic_identities(base_dir: Path):
    print("=== 1. Exact Symbolic Polynomial Identities ===")
    a, x, h = poly_var(0, 3), poly_var(1, 3), poly_var(2, 3)
    one = poly_const(1, 3)
    gx = poly_add(poly_add(a, x), poly_mul(x, x))
    gh = poly_add(poly_add(a, h), poly_mul(h, h))
    fx_num = poly_pow(poly_add(a, poly_scale(x, 2)), 2, 3)
    fh_num = poly_pow(poly_add(a, poly_scale(h, 2)), 2, 3)
    U = poly_sub(poly_scale(a, 4), poly_const(4, 3))
    V = poly_mul(a, poly_sub(a, poly_const(4, 3)))
    J = poly_add(
        poly_mul(U, poly_sub(poly_mul(x, x), a)),
        poly_mul(V, poly_add(poly_scale(x, 2), one)),
    )
    lhs_supp = poly_add(
        poly_sub(poly_mul(poly_mul(gx, gx), fh_num), poly_mul(poly_mul(gx, gh), fx_num)),
        poly_mul(poly_mul(J, gh), poly_sub(h, x)),
    )
    bracket = poly_sub(
        poly_add(
            poly_mul(J, h),
            poly_mul(V, poly_sub(poly_pow(poly_add(x, one), 2, 3), a)),
        ),
        poly_mul(poly_mul(U, a), poly_add(poly_scale(x, 2), one)),
    )
    assert lhs_supp == poly_mul(poly_pow(poly_sub(h, x), 2, 3), bracket)
    assert poly_add(poly_scale(gx, 4), poly_add(poly_mul(U, x), V)) == fx_num
    print("  [PASS] Supporting-line identity and f(t) = 4 + (Ut+V)/g(t) exact.")

    # Scaled Lean tangent identity in (a, n, x, y)
    aa, nn, xx, yy = poly_var(0, 4), poly_var(1, 4), poly_var(2, 4), poly_var(3, 4)
    den_x = poly_add(poly_add(poly_mul(aa, poly_mul(nn, nn)), poly_mul(xx, nn)), poly_mul(xx, xx))
    den_y = poly_add(poly_add(poly_mul(aa, poly_mul(nn, nn)), poly_mul(yy, nn)), poly_mul(yy, yy))
    num_x = poly_pow(poly_add(poly_mul(aa, nn), poly_scale(xx, 2)), 2, 4)
    num_y = poly_pow(poly_add(poly_mul(aa, nn), poly_scale(yy, 2)), 2, 4)
    a4 = poly_sub(aa, poly_const(4, 4))
    u4 = poly_sub(poly_scale(aa, 4), poly_const(4, 4))
    x2_an2 = poly_sub(poly_mul(xx, xx), poly_mul(aa, poly_mul(nn, nn)))
    slope_x = poly_add(
        poly_mul(poly_mul(u4, nn), x2_an2),
        poly_mul(poly_mul(poly_mul(aa, a4), poly_mul(nn, nn)), poly_add(poly_scale(xx, 2), nn)),
    )
    dd = poly_pow(poly_sub(xx, yy), 2, 4)
    lean_lhs = poly_add(
        poly_add(
            poly_mul(poly_add(poly_mul(num_x, den_x), poly_mul(slope_x, xx)), den_y),
            poly_mul(
                dd,
                poly_add(
                    poly_mul(slope_x, yy),
                    poly_mul(poly_mul(poly_mul(aa, a4), poly_mul(nn, nn)), x2_an2),
                ),
            ),
        ),
        poly_mul(
            dd,
            poly_mul(
                poly_mul(poly_mul(aa, a4), poly_mul(nn, nn)),
                poly_add(poly_scale(poly_mul(xx, nn), 2), poly_mul(nn, nn)),
            ),
        ),
    )
    lean_rhs = poly_add(
        poly_add(
            poly_mul(poly_mul(den_x, den_x), num_y),
            poly_mul(poly_mul(slope_x, yy), den_y),
        ),
        poly_mul(
            dd,
            poly_mul(
                poly_mul(u4, nn),
                poly_mul(poly_mul(aa, poly_mul(nn, nn)), poly_add(poly_scale(xx, 2), nn)),
            ),
        ),
    )
    assert lean_lhs == lean_rhs
    print("  [PASS] Scaled Lean tangent identity exact.")

    # Independently derive cube_identity and sharpen_identity and match Cube.lean
    w, e = poly_var(0, 2), poly_var(1, 2)
    one2 = poly_const(1, 2)
    v = poly_add(w, one2)
    k = poly_add(v, poly_const(2, 2))
    km1 = poly_add(v, one2)
    n = poly_add(poly_mul(v, v), e)
    d = poly_sub(w, e)
    X = poly_mul(poly_mul(k, e), poly_add(v, e))
    Q = poly_mul(poly_mul(k, km1), e)
    a2d = poly_scale(d, 2)
    lhs_F = poly_mul(n, poly_pow(poly_add(poly_mul(a2d, n), poly_scale(X, 2)), 2, 2))
    rhs_F = poly_mul(
        Q,
        poly_add(poly_add(poly_mul(a2d, poly_mul(n, n)), poly_mul(X, n)), poly_mul(X, X)),
    )
    F = poly_sub(lhs_F, rhs_F)
    low = {m: c for m, c in F.items() if m[1] < 3}
    G = {(m[0], m[1] - 3): c for m, c in F.items() if m[1] >= 3}
    corr_derived = poly_scale(G, -1)
    four_v2 = poly_scale(poly_mul(v, v), 4)
    ten_ve = poly_scale(poly_mul(v, e), 10)
    forty_v = poly_scale(v, 40)
    pos_derived = poly_add(low, poly_mul(poly_sub(poly_sub(four_v2, ten_ve), forty_v), G))
    assert all(c > 0 for c in corr_derived.values()) and corr_derived[(0, 0)] == 18
    assert all(c > 0 for c in pos_derived.values()) and pos_derived[(0, 0)] == 648

    cube_text = (base_dir / "Cube.lean").read_text(encoding="utf-8")
    assert corr_derived == eval_lean_poly_2var(extract_lean_def_body(cube_text, "correction"))
    assert pos_derived == eval_lean_poly_2var(extract_lean_def_body(cube_text, "positive"))

    def shift_w(poly, shift):
        res = {}
        w2, e2 = poly_var(0, 2), poly_var(1, 2)
        ws = poly_add(w2, poly_const(shift, 2))
        for (pw, pe), c in poly.items():
            res = poly_add(res, poly_scale(poly_mul(poly_pow(ws, pw, 2), poly_pow(e2, pe, 2)), c))
        return res

    v5 = poly_add(w, poly_const(5, 2))
    surp_derived = poly_sub(
        poly_sub(shift_w(pos_derived, 4), poly_mul(poly_scale(v5, 40), shift_w(corr_derived, 4))),
        poly_mul(poly_scale(poly_pow(v5, 6, 2), 20), poly_sub(poly_mul(e, e), poly_scale(v5, 2))),
    )
    assert all(c > 0 for c in surp_derived.values()) and surp_derived[(0, 0)] == 722800
    assert surp_derived == eval_lean_poly_2var(extract_lean_def_body(cube_text, "surplus"))
    print("  [PASS] cube_identity and sharpen_identity match Cube.lean with all positive coefficients.")

    # Depressed cubic identity for y = C*v^(2/3) - (10/(3C))*v^(1/3), C^3 = 4
    C_var, t_var = poly_var(0, 2), poly_var(1, 2)
    Y = poly_sub(poly_scale(poly_mul(poly_pow(C_var, 2, 2), poly_pow(t_var, 2, 2)), 3), poly_scale(t_var, 10))
    expr_rad = poly_add(
        poly_pow(Y, 3, 2),
        poly_mul(poly_scale(poly_mul(poly_pow(C_var, 2, 2), poly_pow(t_var, 3, 2)), 90), Y),
    )
    reduced = {}
    for (pC, pt), coeff in expr_rad.items():
        q3, r3 = divmod(pC, 3)
        reduced[(r3, pt)] = reduced.get((r3, pt), 0) + coeff * (4 ** q3)
    assert poly_clean(reduced) == {(0, 6): 432, (0, 3): -1000}
    print("  [PASS] Depressed cubic radical identity exact.")


# ---------------------------------------------------------------------------
# 2. Core inequality, finite cases, and boundaries
# ---------------------------------------------------------------------------

def main_ineq_sides(v, k, e):
    n = v * v + e
    d = k * (v - 1) - n + 1
    a = 2 * d
    x = k * e * (v + e)
    q = k * (k - 1) * e
    return d, n * (a * n + 2 * x) ** 2, q * (a * n * n + x * n + x * x)


def rejects_weighted(v, j, e):
    if v < 1 or j < 2 or e < 0:
        return False
    d, lhs, rhs = main_ineq_sides(v, j, e)
    return d >= 2 and lhs > rhs


def smolen_t1_holds(v, j, e):
    if v < 1 or j < 3 or e < 0:
        return False
    b = v * v + e
    return 2 * b * (j * (v - 1) - b + 1) + j * e * (2 * v - j + 1) > j * (j - 3) * e * e


def verify_finite_cases():
    print("\n=== 2. Finite Cases and Examples ===")
    checked = 0
    for v in range(5, 125):
        for e in range(0, 25):
            if e ** 3 < v * v:
                checked += 1
                d, lhs, rhs = main_ineq_sides(v, v + 2, e)
                assert d >= 2 and lhs > rhs
    assert rejects_weighted(4, 6, 0) and rejects_weighted(4, 6, 1)
    d25, l25, r25 = main_ineq_sides(25, 43, 29)
    assert d25 == 379 and l25 == 259908917187456 and r25 == 256771601852976 and l25 > r25
    assert rejects_weighted(1000, 1002, 143) and not rejects_weighted(1000, 1002, 144)
    print(f"  [PASS] All {checked} unit-bound small cases, v=4 cases, (25,43)>=655, and (1000,1002)>=1000144 verified.")


# ---------------------------------------------------------------------------
# 3. Real covering array checks
# ---------------------------------------------------------------------------

def is_covering_array(rows, v):
    if not rows or len(rows[0]) < 2:
        return False
    k = len(rows[0])
    if any(len(r) != k or any(not (0 <= sym < v) for sym in r) for r in rows):
        return False
    for i in range(k):
        for j in range(i + 1, k):
            if len({(r[i], r[j]) for r in rows}) != v * v:
                return False
    return True


def audit_real_array(rows, v):
    assert is_covering_array(rows, v)
    N, k = len(rows), len(rows[0])
    E = N - v * v
    D = k * (v - 1) - N + 1
    a, X, Q = 2 * D, k * E * (v + E), k * (k - 1) * E

    B = [[0] * v for _ in range(k)]
    for r in rows:
        for i in range(k):
            B[i][r[i]] += 1
    e_blk = [[B[i][x] - v for x in range(v)] for i in range(k)]
    for i in range(k):
        assert all(val >= 0 for val in e_blk[i]) and sum(e_blk[i]) == E

    d_cell = {}
    for i in range(k):
        for j in range(k):
            if i == j:
                continue
            cnt = [[0] * v for _ in range(v)]
            for r in rows:
                cnt[r[i]][r[j]] += 1
            dc = [[cnt[x][y] - 1 for y in range(v)] for x in range(v)]
            for x in range(v):
                for y in range(v):
                    assert 0 <= dc[x][y] <= e_blk[i][x] and dc[x][y] <= e_blk[j][y]
            assert sum(dc[x][y] for x in range(v) for y in range(v)) == E
            d_cell[(i, j)] = dc

    sum_b, sum_h = Fraction(0, 1), 0
    row_hs, row_bs = [], []
    for r_idx, r in enumerate(rows):
        h_r = sum(e_blk[i][r[i]] for i in range(k))
        R_r, sum_d2, b_r = 0, 0, Fraction(0, 1)
        for i in range(k):
            for j in range(k):
                if i == j:
                    continue
                dij = d_cell[(i, j)][r[i]][r[j]]
                R_r += dij
                sum_d2 += dij * dij
                b_r += Fraction(dij, 1 + dij)
        sum_m = sum_mp = 0
        for s_idx, s in enumerate(rows):
            if s_idx == r_idx:
                continue
            m = sum(1 for i in range(k) if r[i] == s[i])
            sum_m += m
            sum_mp += m * (m - 1)
        assert sum_m == k * (v - 1) + h_r and sum_mp == R_r
        assert a + 2 * h_r <= R_r <= sum_d2 <= h_r * h_r - h_r
        assert Fraction(R_r * R_r, 1) <= b_r * (R_r + sum_d2) <= b_r * (R_r + h_r * h_r - h_r)
        if D >= 2:
            assert h_r >= 4 and h_r * h_r >= a + 3 * h_r
            assert b_r >= Fraction((a + 2 * h_r) ** 2, a + h_r + h_r * h_r)
        sum_b += b_r
        sum_h += h_r
        row_hs.append(h_r)
        row_bs.append(b_r)

    assert sum_b == Fraction(Q, 1) and sum_h <= X
    if D >= 2:
        x_rat = Fraction(X, N)
        gx = a + x_rat + x_rat * x_rat
        fx = (a + 2 * x_rat) ** 2 / gx
        fpx = -((4 * a - 4) * (x_rat * x_rat - a) + a * (a - 4) * (2 * x_rat + 1)) / (gx * gx)
        for h_r, b_r in zip(row_hs, row_bs):
            assert b_r >= Fraction((a + 2 * h_r) ** 2, a + h_r + h_r * h_r) >= fx + fpx * (h_r - x_rat)
        _, lhs, rhs = main_ineq_sides(v, k, E)
        assert lhs <= rhs
    return D


def build_greedy_ca(v, k, rng, extra_dup_rows=0, skew_prob=0.0):
    uncovered = {(i, j): {(x, y) for x in range(v) for y in range(v)} for i in range(k) for j in range(i + 1, k)}
    total_unc = len(uncovered) * v * v
    rows = []
    while total_unc > 0:
        active_keys = [key for key, s in uncovered.items() if s]
        best_row, best_gain = None, -1
        for _ in range(10 if total_unc > v * v else 16):
            row = [0] * k
            seed_key = rng.choice(active_keys)
            seed_pair = rng.choice(tuple(uncovered[seed_key]))
            row[seed_key[0]], row[seed_key[1]] = seed_pair
            placed = [(seed_key[0], seed_pair[0]), (seed_key[1], seed_pair[1])]
            rest = [c for c in range(k) if c not in seed_key]
            rng.shuffle(rest)
            for col in rest:
                best_s, best_sc = 0, -1
                syms = list(range(v))
                rng.shuffle(syms)
                for s in syms:
                    sc = sum(
                        1
                        for pcol, psym in placed
                        if ((psym, s) if pcol < col else (s, psym)) in uncovered[(pcol, col) if pcol < col else (col, pcol)]
                    )
                    if skew_prob > 0 and s == 0 and sc == best_sc and rng.random() < skew_prob:
                        best_s = s
                    elif sc > best_sc:
                        best_sc, best_s = sc, s
                row[col] = best_s
                placed.append((col, best_s))
            gain = sum(1 for i in range(k) for j in range(i + 1, k) if (row[i], row[j]) in uncovered[(i, j)])
            if gain > best_gain:
                best_gain, best_row = gain, row
        rows.append(best_row)
        for i in range(k):
            for j in range(i + 1, k):
                pair = (best_row[i], best_row[j])
                if pair in uncovered[(i, j)]:
                    uncovered[(i, j)].remove(pair)
                    total_unc -= 1
    for idx in range(extra_dup_rows):
        rows.append(list(rows[idx % len(rows)]) if idx % 2 == 0 else [0] * k)
    return rows


def verify_arrays(archive_zip: Path | None):
    print("\n=== 3. Real Covering Arrays and Controls ===")
    rng = random.Random(20261218)
    total = d_ge_2 = 0
    for p in (2, 3, 5, 7):
        oa = [[a, b] + [(a + m * b) % p for m in range(1, p)] for a in range(p) for b in range(p)]
        audit_real_array(oa, p)
        audit_real_array(oa + [list(oa[0]), [0] * (p + 1)], p)
        total += 2

    configs = [
        (2, 4, 0, 0.0), (2, 12, 1, 0.5),
        (3, 5, 0, 0.0), (3, 10, 0, 0.0), (3, 14, 2, 0.6),
        (4, 6, 0, 0.0), (4, 12, 0, 0.0), (4, 16, 2, 0.6),
        (5, 7, 0, 0.0), (5, 14, 0, 0.3), (5, 18, 2, 0.6),
        (6, 8, 0, 0.0), (6, 16, 1, 0.4),
        (7, 9, 0, 0.0), (7, 18, 1, 0.4),
        (8, 10, 0, 0.0), (8, 20, 1, 0.3),
    ]
    for rep in range(3):
        for v, k, dups, skew in configs:
            rows = build_greedy_ca(v, k, rng, extra_dup_rows=dups + (rep if rep == 1 and k >= 2 * v else 0), skew_prob=max(skew, 0.5 if rep == 2 else 0.0))
            if audit_real_array(rows, v) >= 2:
                d_ge_2 += 1
            total += 1

    if archive_zip is not None and archive_zip.exists():
        with zipfile.ZipFile(archive_zip) as z:
            for name in sorted(z.namelist()):
                if name.startswith("lb2-data/4_test_arrays/") and name.endswith(".txt"):
                    lines = [ln.strip() for ln in z.read(name).decode("utf-8").splitlines() if ln.strip()]
                    raw = [[int(tok) for tok in ln.split()] for ln in lines]
                    syms = sorted({x for r in raw for x in r})
                    smap = {s: idx for idx, s in enumerate(syms)}
                    rows = [[smap[x] for x in r] for r in raw]
                    if audit_real_array(rows, len(syms)) >= 2:
                        d_ge_2 += 1
                    total += 1

    # Invalid control (not a covering array)
    bad = [[(r // 4) % 4, r % 4, (r // 4 + r) % 4, (r // 4 + 2 * r) % 4, (r // 4 + 3 * r) % 4, (r // 4) % 4] for r in range(16)]
    bad.append([0, 1, 2, 3, 0, 1])
    assert not is_covering_array(bad, 4) and rejects_weighted(4, 6, 1)
    print(f"  [PASS] Audited {total} real covering arrays ({d_ge_2} with D>=2) and 1 invalid control.")


# ---------------------------------------------------------------------------
# 4. Grid derivation, Lean linkage, and optional live table comparisons
# ---------------------------------------------------------------------------

def optimal_weighted_bound(v, k):
    best_e, best_j = -1, 2
    for e in range(0, k * (v - 1) - v * v):
        for j in range(2, k + 1):
            if rejects_weighted(v, j, e):
                best_e, best_j = e, j
                break
    return v * v + best_e + 1, best_j


def optimal_smolen_bound(v, k):
    best = v * v
    for e in range(0, 4 * v + 20):
        for j in range(3, k + 1):
            if smolen_t1_holds(v, j, e):
                best = max(best, v * v + e + 1)
                break
    return best


def verify_grid(base_dir: Path, live_csv: Path | None, current_gz: Path | None):
    print("\n=== 4. Grid Linkage and Comparisons ===")
    grid_text = (base_dir / "Grid.lean").read_text(encoding="utf-8")
    m = re.search(r"def\s+jumps\s*:\s*List\s*\(Nat\s*×\s*Nat\s*×\s*Nat\)\s*:=\s*\[(.*?)\]", grid_text, re.S)
    jumps = [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", m.group(1))]
    assert len(jumps) == 152 and len(set(jumps)) == 152
    for v, j, e in jumps:
        assert rejects_weighted(v, j, e)
    jumps_set = set(jumps)

    with (base_dir / "bounds.csv").open("r", newline="", encoding="utf-8") as f:
        csv_rows = list(csv.DictReader(f))
    expected_pairs = [(v, k) for v in range(3, 26) for k in range(v + 2, 3 * v + 1)]
    assert len(csv_rows) == 621 == len(expected_pairs)

    grid_bounds = {}
    used = set()
    smolen_beats = 0
    for idx, row in enumerate(csv_rows):
        v, k = int(row["v"]), int(row["k"])
        lower_N, proj_to, smolen_N = int(row["lower_N"]), int(row["project_to"]), int(row["Smolen_N"])
        assert (v, k) == expected_pairs[idx]
        my_N, my_j = optimal_weighted_bound(v, k)
        assert (lower_N, proj_to) == (my_N, my_j)
        assert smolen_N == optimal_smolen_bound(v, k)
        wit = (v, proj_to, lower_N - v * v - 1)
        assert proj_to <= k and wit in jumps_set
        used.add(wit)
        grid_bounds[(v, k)] = lower_N
        if lower_N > smolen_N:
            smolen_beats += 1

    assert used == jumps_set and smolen_beats == 616
    print(f"  [PASS] All 152 jumps and 621 bounds.csv rows verified (616 beat Smolen general Theorem 1).")

    if live_csv is not None and live_csv.exists():
        intervals = defaultdict(list)
        with live_csv.open("r", newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                if int(row["t"]) == 2:
                    intervals[int(row["v"])].append((int(row["k_min"]), int(row["k_max"]), int(row["bound"])))
        beats = ties = losses = 0
        for v, k in expected_pairs:
            live_N = max(b for kmin, kmax, b in intervals[v] if kmin <= k <= kmax)
            ours = grid_bounds[(v, k)]
            if ours > live_N:
                beats += 1
            elif ours == live_N:
                ties += 1
            else:
                losses += 1
        print(f"  [PASS] vs {live_csv.name}: beats={beats}, ties={ties}, loses={losses}.")

    if current_gz is not None and current_gz.exists():
        op = gzip.open if current_gz.suffix == ".gz" else open
        t2 = in_ext = bad = 0
        with op(current_gz, "rt", newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                if row["t"] != "2":
                    continue
                v, k, N = int(row["v"]), int(row["k"]), int(row["N"])
                t2 += 1
                if 3 <= v <= 25 and k >= v + 2:
                    in_ext += 1
                    if N < grid_bounds[(v, min(k, 3 * v))]:
                        bad += 1
                if k >= 2 and v >= 1 and rejects_weighted(v, k, N - v * v):
                    bad += 1
        assert bad == 0
        print(f"  [PASS] vs {current_gz.name}: {t2} strength-2 rows ({in_ext} in grid/projection), 0 contradictions.")


def main():
    base_dir = Path(__file__).resolve().parent
    live_csv = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    current_gz = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    archive_zip = Path(sys.argv[3]) if len(sys.argv) > 3 else None

    verify_symbolic_identities(base_dir)
    verify_finite_cases()
    verify_arrays(archive_zip)
    verify_grid(base_dir, live_csv, current_gz)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
