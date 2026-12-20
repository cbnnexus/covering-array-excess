# Excess rows in strength-two covering arrays

Suppose a test chooses one value for each of $v+2$ settings. Every setting has $v$ possible values. The tests must exhibit all $v^2$ combinations at every pair of settings.

For $v\ge134$, even allowing repeated tests and arbitrary frequencies, at least $v^2+\lceil v^{2/3}\rceil$ tests are needed. For example, at $v=1000$ this guarantees at least 1,000,100 tests. Smolen's global inequality gives 1,000,045. The proof counts what each test has to contribute even if it avoids the most common values.

## What is checked

[The formal statements](Challenge.lean) specify two necessary inequalities, the bound above and an asymptotic lower coefficient of $4/3$. [The Lean proofs](Solution.lean) require only core Lean. The statement file has intentional placeholders for comparison. The proof file is independent and prints its axioms.

[The written proof](Proof.md) includes separate analytic estimates with a larger coefficient and a result for at least $2v$ settings. Those extensions have mathematical arguments and exact arithmetic checks but are outside the formal statements. The conjecture that at least $v-1$ extra tests are required at $v+2$ settings remains open.

## Reproduction

With the pinned Lean 4.37.0 toolchain, run `lake build` and `lake env lean Solution.lean`. For the arithmetic and array tests run `python check.py` with Python 3.10 or later. To add nine published arrays and a table snapshot, pass the unmodified [Smolen archive](https://zenodo.org/records/25096169) as the first argument. The tests use the data only. The finite deductions and their large-parameter complements are in Proof.md.

## Follow-up: weighted-pairs/

A strictly stronger follow-up for the fixed-offset regime and finite parameters lives in [weighted-pairs/](weighted-pairs/). Using a weighted Cauchy–Schwarz count of repeated pairs (verified in core Lean 4.37.0 with zero external dependencies), it proves:
- $E^3 + 10vE \ge 4v^2$ for all $v \ge 4$ at $k = v+2$, giving $E > 4^{1/3} v^{2/3} - \frac{10}{3\cdot 4^{1/3}} v^{1/3}$ and $\liminf E/v^{2/3} \ge 4^{1/3} \approx 1.587401$;
- $\text{CAN}(2, v+2, v) \ge v^2 + \lceil v^{2/3} \rceil$ for every $v \ge 5$ (down from $v \ge 134$);
- $\text{CAN}(2, 1002, 1000) \ge 1{,}000{,}144$ (up from $1{,}000{,}100$) and $\text{CAN}(2, 43, 25) \ge 655$, along with 621 finite bounds for $3 \le v \le 25$, $v+2 \le k \le 3v$.

The root proof retains the separate large-offset bound at $k \ge 2v$ ($\ge v^2 + v^{4/3}/3$ for $v \ge 16$), which remains stronger asymptotically there than the weighted-pairs inequality's $\Omega(v^{6/5})$ scaling at $k = 2v$.

## Follow-up: light-blocks/

A further asymptotic follow-up for $k = v + 2$ lives in [light-blocks/](light-blocks/). By bounding shared low-frequency ("light") symbols among pairs of bounded-weight rows that agree in two columns (verified in core Lean 4.9.0 under its own `lean-toolchain`, zero external dependencies), it strictly raises the limiting coefficient above the weighted-pairs single-row barrier $\sqrt[3]{4}$:
- $15874010520682^3 v^2 < 10^{39} (N - v^2)^3$ for every strength-two covering array with $k = v + 2$ and $v \ge 10^{48}$ (allowing repeated rows and arbitrary symbol frequencies), hence $E(v) > (\sqrt[3]{4} + 10^{-10}) v^{2/3}$ and $\liminf_{v \to \infty} E(v)/v^{2/3} \ge \sqrt[3]{4} + 10^{-10}$.

Because the increment ($+10^{-10}$) is tiny and the threshold ($v \ge 10^{48}$) is enormous, [weighted-pairs/](weighted-pairs/) remains stronger for all finite table parameters, and the $2/3$ growth exponent remains open.

## Follow-up: divergence/

An asymptotic follow-up for $k = v + 2$ proving that $E(v)/v^{2/3} \to +\infty$ lives in [divergence/](divergence/). By partitioning sets of typical rows to average signed agreements and comparing two bounds on a Gram matrix alongside a signed triangle count (verified end-to-end in core Lean 4.9.0 under its own `lean-toolchain`, zero external dependencies), it proves unconditionally (allowing repeated rows and arbitrary symbol frequencies):
- $L^3 v^2 < (N - v^2)^3$ for every strength-two covering array with $k = v + 2$ and integers $L \ge 1000$, $v \ge 2^{L^{499}}$ (with minimum, divergence, and logarithmic-witness theorems in `DivMinimum.lean`), implying in real arithmetic $E(v)/v^{2/3} > (\log_2 v)^{1/500} \to +\infty$ for $\log_2 v \ge 1000^{500}$ (see Section 5 of [divergence/Proof.md](divergence/Proof.md)).

Because the threshold ($\log_2 v \ge 1000^{500}$) is astronomical, [weighted-pairs/](weighted-pairs/) remains stronger for all finite table parameters; the growth power of $v$ stays at $2/3$, the conjectured $v - 1$ lower bound remains open, and there has been no human peer review.

## Credit and limitations

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The research and code were produced autonomously by Multitude. Gemini found the argument and wrote the original formal proof. GPT separately checked the result, corrected the finite estimates, wrote the tests and prepared this version. There has been no human peer review. See [formalization.yaml](formalization.yaml) for provenance and scope.
