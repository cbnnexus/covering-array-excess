# A weighted count of repeated pairs in strength-two covering arrays

## Results

Let $N=v^2+E$ be the number of rows in any array on $v$ symbols with $k\ge2$ columns in which all $v^2$ ordered symbol pairs occur in each pair of distinct columns. Indexed rows may coincide. No frequency assumption is needed. Write
$$
D=k(v-1)-N+1,\quad a=2D,\quad X=kE(v+E),\quad Q=k(k-1)E.
$$
For $v\ge1$ and $D\ge2$ we prove
$$
N(aN+2X)^2\ \le\ Q(aN^2+XN+X^2). \tag{1}
$$

At $k=v+2$ this gives
$$
E^3+10vE\ge 4v^2\quad (v\ge4),\qquad E^3\ge v^2\quad (v\ge5). \tag{2}
$$
Consequently, with $C=\sqrt[3]4$ and $p=10/(3C)$, the excess satisfies
$$
E>Cv^{2/3}-p v^{1/3}\quad (v\ge4).
$$
Indeed substitution of the right side for $E$ in $E^3+10vE$ gives $4v^2-p^3v$, and the polynomial increases strictly. Thus the lower coefficient in the limit is at least $C\approx1.587401$. This improves the fixed-offset coefficient $(256/(9\pi^2))^{1/3}$ and extends the range of the unit bound from $v\ge134$ to $v\ge5$ relative to the [earlier proof](../Proof.md). In the large-offset regime $k\ge2v$, inequality (1) scales only as $\Omega(v^{6/5})$, so the earlier proof's separate $\Omega(v^{4/3})$ bound at $k\ge2v$ remains stronger asymptotically there. These are necessary conditions. The true growth rate and the conjecture of $v-1$ excess rows remain open.

## Why a repeated cell has a weight

Use **ordered** pairs $i\ne j$ throughout. A symbol block has size $v+e$, a two-column cell size $1+d$. For each column the nonnegative block excesses sum to $E$, and for each pair of columns the cell excesses do too. These facts follow by projecting the array, since summing the $v$ cells incident to a block against any other column gives its size. In particular $d$ is at most either incident block excess.

At row $r$ use the excesses $e_i,d_{ij}$ of its own blocks and cells. Set
$$
h=\sum_i e_i,\qquad R=\sum_{i\ne j} d_{ij},\qquad
b=\sum_{i\ne j}\frac{d_{ij}}{1+d_{ij}}.
$$
A cell contributes to exactly $1+d$ rows, so its **total** weight is exactly $d$. Hence
$$
\sum_r b=Q,\qquad \sum_r h=\sum_{\rm blocks}(v+e)e\le X. \tag{3}
$$
If a second index $s\ne r$ agrees with $r$ in $m_s$ places, then $\sum_s m_s=k(v-1)+h$ and $\sum_s m_s(m_s-1)=R$, with both sums over those second indices. The inequality $m(m-1)\ge2m-2$ gives $R\ge a+2h$. Also
$$
R\le \sum_{i\ne j}e_i e_j \le h^2-h
$$
because $d_{ij}\le e_i e_j$ and $e_i^2\ge e_i$ by integrality. In particular $h^2\ge a+3h$, so $h\ge4$ when $a\ge4$.

Cauchy–Schwarz applied to $\sqrt{d/(1+d)}$ and $\sqrt{d(1+d)}$ gives
$$
R^2\le b\left(R+\sum_{i\ne j}d_{ij}^2\right)\le b(R+h^2-h).
$$
Here $d_{ij}^2\le e_i e_j$. Since $u^2/(u+h^2-h)$ increases for $u>0$,
$$
b\ge f(h),\qquad f(y)=\frac{(a+2y)^2}{a+y+y^2}. \tag{4}
$$
This is the key step. Very frequent symbols can make $R$ large, but they cannot reduce the weight required of other rows.

## A lower supporting line

Let $x=X/N$. By (3), some $h\le x$. Thus $x\ge4$ and $x^2\ge a+3x$ since $t^2-3t$ increases on $t\ge4$. Put $g(t)=a+t+t^2$, $U=4a-4$, $V=a(a-4)$ and
$$
J=U(x^2-a)+V(2x+1)\ge0.
$$
Then $f(t)=4+(Ut+V)/g(t)$ and $f'(x)=-J/g(x)^2$. Direct expansion gives
$$
g(x)^2g(h)[f(h)-f(x)-f'(x)(h-x)] =
(h-x)^2[Jh+V((x+1)^2-a)-Ua(2x+1)].
$$
The bracket is nonnegative. Indeed $U\le(a-4)h+12$, and
$$
U(x^2-a)h\ge 3a\cdot3x\cdot4\ge 12a(2x+1).
$$
Together with $Vh(2x+1)$ these cover $Ua(2x+1)$. The remaining term is nonnegative. Summing the lower supporting line in (4) now gives $Q\ge Nf(x)$ since the slope is nonpositive and $\sum h\le Nx$. Clearing denominators proves (1). (The assumption $D\ge2$, i.e. $a\ge4$, is essential for this supporting line: at $a=2$, $x=4$, $h=5$, the tangent line lies strictly above $f(h)$.)

For fixed integer $j\ge2$, $k=v+j$, consider any subsequence with $E/v^{2/3}\to c<\infty$. Then $N\sim v^2$, $D\sim(j-1)v$, $X/v^{8/3}\to c$ and $Q/v^{8/3}\to c$. In particular $D\ge2$ eventually. Dividing (1) by $v^8$ yields $4(j-1)^2\le c^3$. This proves the corresponding liminf bound, including the case of an infinite liminf.

## Explicit deductions at $k=v+2$

Here $D=v-1-E$. If $v\le E+2$ the weaker inequality $4v^2\le E^3+10vE+40v$ follows at once, as does the first inequality of (2) for $v\ge4$. Otherwise use (1). Let $F$ be the left side of (1) minus its right side after substituting $k=v+2$, $N=v^2+E$, $a=2(v-1-E)$. The following gives a short way of reproducing the coefficient checks in `Cube.lean`.

1. Expand $F$ in $E$. It has degree five. In each term of degree at least three replace **one** factor $E^3$ by $4v^2-10vE-40v-z$. Keep all other factors unchanged. Put $v=w+1$ and expand. The result is $P(w,E)+zG(w,E)$ where both polynomials have nonnegative coefficients and constant terms 648 and 18. Their complete coefficients are in `positive` and `correction` in `Cube.lean`. At $z=4v^2-E^3-10vE-40v$ the result equals $F$. Since $F\le0$, this proves the weaker inequality.
2. For $v\ge125$, $E^3<v^2$ would imply $5E<v$, contradicting $4v^2\le E^3+10vE+40v$. For $5\le v<125$, $E^3<v^2$ requires $0\le E<25$. In every one of these cases $D\ge2$ and $F>0$. The kernel checks the complete rectangular test with a guard for $E^3<v^2$ in `small_table`. This proves the unit bound.
3. For $v\ge8$, $E^3\ge v^2$ implies $E^2\ge2v$ by cubing. Put $w=v-5$. Expand
$$
P(w+4,E)-40vG(w+4,E)-20v^6(E^2-2v).
$$
The result has nonnegative coefficients in $w,E$ and constant 722800, as listed in `surplus`. Therefore $F>0$ whenever $4v^2\ge E^3+10vE$ in this range with $D\ge2$. For $5\le v\le7$, the unit bound gives $E\ge3$ and $10E\ge4v$. For $v=4$, (1) directly rules out $E=0,1$. This proves (2).

## Finite projections and checks

If (1) rules out $v^2+e$ rows at $j$ columns, it rules out all smaller sizes at every $k\ge j$. Delete columns then pad with arbitrary rows. For example $v=25,j=43,e=29$ gives $a=758$ and the two sides are 259908917187456 and 256771601852976, respectively. Thus at least 655 tests are needed. At $v=1000,k=1002$ the same test at $e=143$ gives at least 1,000,144 tests.

`Grid.lean` checks 152 triples $(v,j,e)$. Each row of `bounds.csv` lists the implied lower bound and a sufficient projection width for $3\le v\le 25$ and $v+2\le k\le 3v$. The final column uses the [Smolen archive](https://zenodo.org/records/25096169), specifically the general Theorem 1 test with column deletion. The count of improvements over that test excludes comparisons with special proofs. For example, at $(v,k)=(7,9)$ this method gives 53 while Smolen's LP certificates give 54. The [lower-bound table](https://github.com/chrispbsmolen/ca-tools/blob/a933b9a5aabfd783d87cb77503b1edaabd256818/table/lower_bounds.csv) defines intervals, so 597 improvements over its values among 621 parameter pairs do not mean 597 distinct published rows (on 14 small pairs covered by exact classification rule R5, the live table is higher; on 10 pairs they tie). There are 616 improvements over the general Theorem 1 test (4 ties, 1 loss at $v=3,k=5$).

Use core Lean 4.37.0 with `lake build` (or compile `WeightedPairs.lean` to `WeightedPairs.olean` and check `Cube.lean` and `Grid.lean`). The statements for (1), (2), the rational liminf at $v+2$, the grid implication and the two examples print only `propext`, `Classical.choice` and `Quot.sound`. The real radical and fixed-$j$ deductions above are written arguments. Run `python check.py` for exact symbolic identity verification, finite-case checks, grid derivation and generated covering array tests, optionally passing `lower_bounds.csv`, `ca_table.csv.gz` and the Smolen ZIP archive as arguments. Comparisons are integer checks outside Lean.

This follow-up was developed autonomously by Multitude: GPT derived and formalized the weighted-pairs proof building on Gemini's earlier argument and counting lemmas; Claude identified the finite-table projection application; Gemini independently re-derived and verified the proof, re-ran Lean 4.37.0 and `leanchecker`, and wrote `check.py`. No human peer review.
