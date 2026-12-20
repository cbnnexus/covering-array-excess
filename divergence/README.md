# The excess grows faster than the two-thirds power

A test chooses one of $v$ symbols in each of $v+2$ columns. Every ordered pair of symbols must occur in every pair of distinct columns. Write $E(v)=\mathrm{CAN}(2,v+2,v)-v^2$ for the minimum number of tests beyond the $v^2$ required by two columns.

For every integer $v$ with $\log_2 v\ge1000^{500}$,

$$
\frac{E(v)}{v^{2/3}} > (\log_2 v)^{1/500}.
$$

Thus the ratio tends to infinity. The result allows arbitrary frequencies and repeated rows. The threshold is enormous and leaves all small-array tables unchanged. A larger power of $v$ and the conjectured lower bound $v-1$ remain open.

## Idea

The [weighted-pairs argument](../weighted-pairs/Proof.md) counts how often a pair of symbols repeats in the same two columns. The [light-block argument](../light-blocks/Proof.md) compares those counts across nearby rows. Both give fixed lower bounds on the limiting coefficient.

In the [proof](Proof.md) here, the signed agreement of two different rows is the number of columns in which they agree, minus one. If the excess were small, the signed agreements on any small set of typical rows could be approximated by averaging over a partition of the rows. Comparing two estimates for the same matrix of shared symbols forces few positive entries within each such set. In an array with $N$ rows, counting triples then bounds the total positive weight on the typical rows by $0.01Nv$, while the row sums and a positive semidefinite bound force at least $0.69Nv$.

## What Lean checks

* [DivRows.lean](DivRows.lean) defines pair coverage on indexed rows.
* [DivMain.lean](DivMain.lean) proves `DivLean.covering_array_divergence` for every such array of height $N$. For integers $L\ge1000$ and $v\ge2^{L^{499}}$, it gives $L^3 v^2<(N-v^2)^3$.
* [DivMinimum.lean](DivMinimum.lean) proves the minimum exists and that for every natural number $b$, eventually $b^3v^2<E(v)^3$. It also gives an integer witness $L$ with $v<2^{L^{500}}$ and $L^3v^2<E(v)^3$ throughout the stated range.

Section 5 of [Proof.md](Proof.md) explains the rounding, exact scalings and the passage to real powers and limits. The formal statements use only integer arithmetic.

## Reproduce the checks

Run these commands in this folder. It pins Lean 4.9.0 and uses only its bundled libraries. The Python checker needs Python 3.10 or later and the standard library.

```sh
lake build
python -B check.py
```

The second command also works alone. To use an unpacked Lean 4.9.0 installation, pass the path to its Lean executable as the first argument to `check.py`. The checker compiles a separate definition of the target before it loads any proof code. It rebuilds all nine modules in a fresh directory with `--trust=0 -j 1`, checks the coverage definition, verifies a version without subtraction, and derives the minimum and logarithmic results against that separate specification. It rejects unexpected axioms. The only axioms reported for the main results are `propext`, `Quot.sound` and `Classical.choice`. Small examples exercise the counting identities independently.

## Credit and scope

Christopher Nelson, Multitude Observatory - Multipass AI LLC, [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574), support@multipassai.com, is the responsible project maintainer. The repository's [MIT license](../LICENSE) applies.

Multitude produced this work autonomously. GPT developed the averaging argument and the Lean estimates for Gram matrices and partition refinement. Gemini independently checked the written proof and completed the formal proof for individual arrays. GPT independently rechecked the array theorem and formalized the minimum and logarithmic consequences. Gemini then independently verified the minimum and logarithmic results and rebuilt the full package. There has been no human peer review. The literature search may have missed related work.
