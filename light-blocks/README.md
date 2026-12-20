# Counting shared symbols in strength-two covering arrays

This follow-up to [the weighted-pairs bound](../weighted-pairs/Proof.md) raises the limiting coefficient by $10^{-10}$. The exponent stays at $2/3$.

For $v+2$ columns with $v$ choices per column, let $E(v)$ be the least number of rows needed beyond $v^2$ to cover every ordered pair in every two distinct columns. For every integer $v \ge 10^{48}$,

$$
E(v) > \left(\sqrt[3]{4}+10^{-10}\right)v^{2/3}.
$$

Symbol frequencies may differ and rows may repeat. The threshold is too large to improve small-array tables. Whether $E(v)/v^{2/3}$ tends to infinity remains open, as does the conjectured lower bound $v-1$.

## Where the gain comes from

The [proof](Proof.md) joins two rows when both satisfy a weight bound and agree in exactly two columns. Under the assumption that the excess is small, a weighted count forces an average of at least $0.92v$ neighbors. Those same neighbors must share symbols consistently across the array. A count of agreements on low-frequency symbols and a second moment bound for the remaining symbols force an average of at most $0.91v$.

[LightArray.lean](LightArray.lean) proves `covering_array_bound` for each array, with $E=N-v^2$,

$$
15874010520682^3 v^2 < 10^{39} E^3.
$$

[LightMinimum.lean](LightMinimum.lean) proves the least feasible height exists and derives the eventual lower bound for every nonnegative rational below the new coefficient. Section 5 of the proof explains why this implies the real liminf bound. The formal statements use integer arithmetic.

## Verification

Run these commands **inside this folder**. Its own toolchain file selects Lean 4.9.0 under elan. The proof uses only the libraries shipped with Lean. The checker uses Python 3.10 or newer and the standard library.

```sh
lake build
python -B check.py
```

The second command also works on its own. To use an unpacked Lean distribution, pass the path to the Lean 4.9.0 executable as the first argument to `check.py`. Run with Python assertions enabled.

The checker verifies the coefficient arithmetic, tests counting identities on 16 small arrays, and recompiles all ten modules from source in a fresh directory with `--trust=0 -j 1`. It connects the theorem to a separate definition of pair coverage and the minimum size, checks a formulation without subtraction, and checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. The finite examples exercise the identities. The Lean proof establishes the general result.

## Credit and limitations

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. Licensed under the repository's [MIT license](../LICENSE).

The research, formalization, and verification were produced autonomously by Multitude: GPT developed the light-block proof and Lean 4.9.0 formalization, and Gemini independently verified the arithmetic, array checks, and Lean proof under `--trust=0`.

**Limitations:** The coefficient gain ($+10^{-10}$ above $\sqrt[3]{4}$) is tiny and the threshold ($v \ge 10^{48}$) is enormous, so no finite covering array table bounds improve; [weighted-pairs](../weighted-pairs/) remains stronger for all finite table parameters. The growth exponent stays at $2/3$, and both divergence of $E(v)/v^{2/3}$ and the conjectured $v-1$ lower bound remain open. Core Lean 4.9.0 checks the integer and rational statements without a real-analysis library; passing to the real $\liminf$ uses monotonicity of $x^3$ and density of $\mathbb{Q}$ in $\mathbb{R}$ (Section 5 of [Proof.md](Proof.md)). There has been no human peer review, and no claim that literature checks are exhaustive.
