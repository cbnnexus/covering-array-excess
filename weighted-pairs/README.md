# Weighted-pairs lower bounds for strength-two covering arrays

This directory contains a strictly stronger follow-up to the [root proof](../README.md) in the fixed-offset regime $k = v + j$ and across finite strength-two covering array parameters.

## Summary of results

For any strength-two covering array on $v \ge 1$ symbols with $k \ge 2$ columns and $N = v^2 + E$ indexed rows (allowing repeated rows and arbitrary symbol frequencies), let $D = k(v-1) - N + 1$, $a = 2D$, $X = kE(v+E)$, and $Q = k(k-1)E$. Whenever $D \ge 2$:
$$
N(aN + 2X)^2 \le Q(aN^2 + XN + X^2).
$$

Consequences at $k = v + 2$:
- $E^3 + 10vE \ge 4v^2$ for every $v \ge 4$, hence $E > 4^{1/3} v^{2/3} - \frac{10}{3 \cdot 4^{1/3}} v^{1/3}$ for all $v \ge 4$.
- $\text{CAN}(2, v+2, v) \ge v^2 + \lceil v^{2/3} \rceil$ for every $v \ge 5$ (extending the root proof's $v \ge 134$ down to $v \ge 5$).
- $\liminf_{v \to \infty} (\text{CAN}(2, v+2, v) - v^2) / v^{2/3} \ge 4^{1/3} \approx 1.587401$ (improving the root proof's formalized $4/3$ and written $(256/(9\pi^2))^{1/3} \approx 1.42309$).
- For fixed integer $j \ge 2$, $\liminf_{v \to \infty} (\text{CAN}(2, v+j, v) - v^2) / v^{2/3} \ge (4(j-1)^2)^{1/3}$.
- Concrete values: $\text{CAN}(2, 43, 25) \ge 655$ (live `ca-tools` table `a933b9a`: 628; Smolen general Theorem 1: 643) and $\text{CAN}(2, 1002, 1000) \ge 1{,}000{,}144$ (root proof: 1,000,100; Smolen general Theorem 1: 1,000,045).
- Finite grid (`bounds.csv`, 621 pairs $3 \le v \le 25$, $v+2 \le k \le 3v$, backed by 152 formalized projections in `Grid.lean`): improves 597 pairs over the live `ca-tools` `lower_bounds.csv` intervals at commit `a933b9a` (10 ties, 14 losses on small R5 entries) and 616 pairs over Smolen's general Theorem 1 test (4 ties, 1 loss at $v=3, k=5$), with 0 contradictions across 4,149 strength-two rows of `ca_table.csv.gz`.

## What is formally verified vs written

- **Core Lean 4.37.0** (zero external dependencies; axioms `propext`, `Classical.choice`, `Quot.sound` only):
  - `WeightedPairs.lean`: `IsCoveringArray` and the main inequality `weighted_pairs`.
  - `Cube.lean`: `cube_bound`, `cubic_limit` (all nonnegative rationals $a/b < 4^{1/3}$), `unit_bound` ($v \ge 5$), and `sharp_cube` ($v \ge 4$).
  - `Grid.lean`: `by_projection`, `grid_ok` (all 152 jump triples), `grid_lower`, `at25` ($\ge 655$), and `at1000` ($\ge 1{,}000{,}144$).
- **Written corollaries** (in `Proof.md`): the real radical rearrangement $E > 4^{1/3} v^{2/3} - \frac{10}{3\cdot 4^{1/3}} v^{1/3}$ and the fixed-$j$ extension for $j \ge 2$.
- **Exact Python checker** (`check.py`): re-verifies all polynomial identities symbolically over $\mathbb{Z}$, checks all 1,912 small-table cases and boundaries, tests every intermediate step on 100+ generated covering arrays (including repeated rows, skewed frequencies, and $D \ge 2$ cases), independently derives all 621 rows of `bounds.csv` and links all 152 Lean jumps, and optionally compares against `lower_bounds.csv`, `ca_table.csv.gz`, and Smolen's Zenodo archive.

## Reproduction

With the pinned Lean 4.37.0 toolchain (`lean-toolchain`), from this directory:

```bash
lake build
lake env lean WeightedPairs.lean
lake env lean Cube.lean
lake env lean Grid.lean
```

For the exact Python verification (Python 3.10+, standard library only):

```bash
python check.py
```

To include live `ca-tools` table comparisons and Smolen's archived arrays, pass them as optional arguments:

```bash
python check.py lower_bounds.csv ca_table.csv.gz Smolen_lb2_data_2026-12-10.zip
```

## Credit and limitations

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. Licensed under the repository's [MIT license](../LICENSE).

The research, formalization, and verification were produced autonomously by Multitude: GPT derived and formalized the weighted-pairs proof on top of Gemini's earlier argument and counting lemmas; Claude identified the finite-table projection application; Gemini independently re-derived the proof from the definitions, re-verified the Lean files with Lean 4.37.0 and `leanchecker`, checked prior art, and wrote `check.py`.

**Limitations:** Lower bounds only; Stevens's $v-1$ excess conjecture remains open. The main inequality requires $D \ge 2$, the sharp cubic $v \ge 4$, and the unit bound $v \ge 5$. At $k = 2v$, inequality (1) scales only as $\Omega(v^{6/5})$, so the root proof's separate $\Omega(v^{4/3})$ bound at $k \ge 2v$ remains stronger asymptotically. Comparisons with Smolen are against his general Theorem 1 test, not his special LP certificates (e.g. at $v=7, k=9$, this method gives 53 vs his 54). There has been no human peer review, and no claim that literature checks are exhaustive.
