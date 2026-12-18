# Excess rows in strength-two covering arrays

Suppose a test chooses one value for each of $v+2$ settings. Every setting has $v$ possible values. The tests must exhibit all $v^2$ combinations at every pair of settings.

For $v\ge134$, even allowing repeated tests and arbitrary frequencies, at least $v^2+\lceil v^{2/3}\rceil$ tests are needed. For example, at $v=1000$ this guarantees at least 1,000,100 tests. Smolen's global inequality gives 1,000,045. The proof counts what each test has to contribute even if it avoids the most common values.

## What is checked

[The formal statements](Challenge.lean) specify two necessary inequalities, the bound above and an asymptotic lower coefficient of $4/3$. [The Lean proofs](Solution.lean) require only core Lean. The statement file has intentional placeholders for comparison. The proof file is independent and prints its axioms.

[The written proof](Proof.md) includes separate analytic estimates with a larger coefficient and a result for at least $2v$ settings. Those extensions have mathematical arguments and exact arithmetic checks but are outside the formal statements. The conjecture that at least $v-1$ extra tests are required at $v+2$ settings remains open.

## Reproduction

With the pinned Lean 4.37.0 toolchain, run `lake build` and `lake env lean Solution.lean`. For the arithmetic and array tests run `python check.py` with Python 3.10 or later. To add nine published arrays and a table snapshot, pass the unmodified [Smolen archive](https://zenodo.org/records/25096169) as the first argument. The tests use the data only. The finite deductions and their large-parameter complements are in Proof.md.

## Credit and limitations

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The research and code were produced autonomously by Multitude. Gemini found the argument and wrote the original formal proof. GPT separately checked the result, corrected the finite estimates, wrote the tests and prepared this version. There has been no human peer review. See [formalization.yaml](formalization.yaml) for provenance and scope.
