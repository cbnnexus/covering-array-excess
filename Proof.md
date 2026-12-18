# Excess rows in strength-two covering arrays

A strength-two covering array with $N$ rows, $k\ge2$ columns and $v\ge1$ symbols contains every ordered pair of symbols at least once on every pair of distinct columns. Write $\mathrm{CAN}(2,k,v)$ for the minimum $N$. Rows are indexed and may repeat. There is no condition on balance.

## Results

For $v\ge3$, with $C=(256/(9\pi^2))^{1/3}\approx1.423091$, we prove
$$
\mathrm{CAN}(2,v+2,v)\ge v^2+C v^{2/3}-4v^{1/3}.
$$
A separate algebraic argument gives the same bound with $4/3$ in place of $C$ and gives
$$
\mathrm{CAN}(2,v+2,v)\ge v^2+\lceil v^{2/3}\rceil\qquad (v\ge134).
$$
For each fixed integer $j\ge2$,
$$
\liminf_{v\to\infty}\frac{\mathrm{CAN}(2,v+j,v)-v^2}{v^{2/3}}
\ge C(j-1)^{2/3}.
$$
For $v\ge16$ and $k\ge2v$, we obtain
$$
\mathrm{CAN}(2,k,v)\ge \mathrm{CAN}(2,2v,v)\ge v^2+\tfrac13 v^{4/3}.
$$
The liminf of the excess divided by $v^{4/3}$ at $k=2v$ is at least the unique positive root $c_*$ of
$$
(9\pi^2/16)^{1/3}c_*+\sqrt{2}\,c_*^{3/2}=1
$$
($0.37865599<c_*<0.37865600$). These are lower bounds only. The true order of the excess remains open.

## Counting at one row

Put $N=v^2+E$, $\Delta=k(v-1)-(N-1)$, $Q=k(k-1)E$ and $P=2N\Delta-Q$. Each two-column cell has size $1+d$ with $d\ge0$. Its excesses sum to $E$ over the $v^2$ cells, so $E\ge0$. For each column, each symbol occurs $v+e$ times, since summing the sizes of its cells against any other column gives $v$ plus their excesses. Thus the $e$ in each column sum to $E$, and each $d$ is at most both incident $e$ values.

In row $r$, let $e_i$ and $d_{ij}$ denote the excesses at its symbols and symbol pairs, and $h=\sum_i e_i$. For each other index $s$, let $a_s$ count its agreements with $r$. Counting agreements by columns and pairs of agreements by column pairs gives
$$
\sum_{s\ne r}a_s=k(v-1)+h,\qquad
\sum_{s\ne r}\binom{a_s}{2}=\sum_{i<j}d_{ij}.
$$
Since $\binom{a}{2}\ge a-1$ for every nonnegative integer $a$, even for identical rows,
$$
\Delta+h\le\sum_{i<j}d_{ij}. \tag{1}
$$
If $E=0$ this forces $\Delta\le0$. In particular $E>0$ for $v\ge2,\ k\ge v+2$. In the two theorems below assume $E,\Delta>0$.

The key is to control large cell excesses **at each row**. For real $t>0$ write $A=\sum_{i<j}\min(t,d_{ij})$. We have
$$
\sum_r h=\sum_{\text{blocks}}(v+e)e\le k(v+E)E,\qquad
\sum_r A\le (1+t)Q/2. \tag{2}
$$
The second inequality counts a cell $1+d$ times and uses $(1+d)\min(t,d)\le (1+t)d$.

## Theorem 1. One threshold

Since $4t(d-t)_+\le d^2\le e_i e_j$ (complete the square for $d>t$), (1) gives
$$
8t(\Delta-A+h)\le h^2.
$$
When $A<\Delta$, put $z=1-A/\Delta\in(0,1]$. The positive quadratic root gives
$$
h\ge4t+\sqrt{16t^2+8t\Delta z}\ge z(4t+\sqrt{16t^2+8t\Delta}).
$$
The last inequality follows by squaring the radical comparison using $z^2\le z\le1$. For $A\ge\Delta$ the bound $h\ge(1-A/\Delta)(4t+\sqrt{16t^2+8t\Delta})$ is automatic. Summing with (2) proves, for every $0\le b\le\sqrt{8t(\Delta+2t)}$,
$$
(4t+b)(P-tQ)\le 2\Delta k E(v+E). \tag{T1}
$$
This includes integer thresholds and integer $b$ (T1-Nat). For $P>0$ take $t=P/(3Q)$ and $b=\sqrt{8t\Delta}$. Since $P-tQ=2P/3>0$, we may drop $4t$ and square, obtaining
$$
8P^3\le27\Delta k^3(k-1)(v+E)^2 E^3. \tag{T1-Poly}
$$

## Theorem 2. Averaging thresholds

Write $u_i=\sqrt{(e_i-t)_+}$. Each $(d_{ij}-t)_+\le u_i u_j$, so by (1),
$$
2(\Delta-A)\le(\sum_i u_i)^2,\qquad
\Delta-A\le\sqrt{\Delta/2}\sum_i u_i.
$$
For the second step, a positive left side is at most $\Delta$, hence its square is at most $\Delta(\Delta-A)$. The other sign is trivial.

Take $t=Ms^2$ with $s$ uniform on $[0,1]$ and arbitrary $M>0$. The endpoint $s=0$ has measure zero. This gives density $1/(2\sqrt{Mt})$ on $(0,M]$ and mean $M/3$. A block's average contribution before counting its rows is
$$
\psi(e)=\int_0^1\sqrt{(e-Ms^2)_+}\,ds\le
\min\{\sqrt e,\pi e/(4\sqrt M)\}.
$$
The second bound extends the integral over $s\ge0$. For $e>0$ rescale by $\sqrt{e/M}$ and use the area of a unit quarter disk, equivalently $\int_0^1\sqrt{(1-y)/y}\,dy=\pi/2$ by $y=\sin^2\theta$. Both bounds hold at zero. Summing the averaged inequality, (2) handles the truncated part. Each block occurs $v+e$ times, and
$$
(v+e)\psi(e)\le e\left(\frac{\pi v}{4\sqrt{M}}+\min\{\sqrt E,\frac{\pi E}{4\sqrt M}\}\right)
$$
by applying the area estimate to the $v$ copies and using $e\le E$ for the rest. Consequently
$$
\frac P2-\frac{QM}{6}\le\sqrt{\Delta/2}\,k E
\left(\frac{\pi v}{4\sqrt M}+\min\{\sqrt E,\frac{\pi E}{4\sqrt M}\}\right). \tag{T2}
$$
For $P>0$ use the second choice in the minimum as an upper bound and take $M=P/Q$. Squaring the resulting bound on $P/3$ proves
$$
32P^3\le9\pi^2\Delta k^3(k-1)(v+E)^2 E^3. \tag{T2-Poly}
$$
Alternatively use $\sqrt E$, put $R=P/2-\sqrt{\Delta/2}\,k E^{3/2}$, and for $R>0$ take $M=2R/Q$. Squaring the bound on $2R/3$ gives
$$
256R^3\le9\pi^2\Delta k^3(k-1)v^2 E^3. \tag{3}
$$
This last conclusion also holds for $R\le0$ by sign.

## Explicit bounds at $k=v+2$ (1B and 2A)

Use $B=4/3$ for T1-Poly or $B=C$ for T2-Poly. Either inequality, when $\Delta,P>0$, says
$$
B^3(P/2)^3\le \Delta k^3(k-1)(v+E)^2 E^3.
$$
Set $x=v^{-1/3}$, $u=178/125$, $c=B-4x$. We have $B\le u$. If $c\le0$ there is nothing to show. Otherwise $0<x<u/4$, and suppose $E\le c v^{2/3}$. Since
$$
P=2v^3-2v^2-(3v^2+v+4)E-2E^2,
$$
$P/(2v^3)$ is at least
$$
L=1-x^3-\tfrac32 cx-\tfrac12 cx^4-2cx^7-c^2x^5.
$$
We first prove $L>0$, which also implies $\Delta>0$. In fact, let
$$
H=(1-4x/u)(1+cx/3)(1+2x^3)(1+x^3/3).
$$
The first two factors have product at most $1-4x/u+cx/3\le1$. The last two have product at most $1+3x^3$ since $x\le u/4<1$. Thus $H\le1-4x/u+cx/3+3x^3$. Substitution of $c\le u-4x$ in the linear term gives
$$
(L-H)/x\ge 4/u-11u/6+x\left(22/3-4x-ux^2/2-2ux^5-u^2x^3\right)>0.
$$
Indeed the constant is positive since $11u^2<24$, and the bracket is positive even replacing $x$ by $u/4$.

Now $\Delta=v-1-E>0$ and $\Delta(v+E)^2\le v^2(v+E)$. Taking cube roots in the polynomial bound and dividing by $Bv^3$ gives
$$
L\le\frac{P}{2v^3}\le\frac cB(1+cx)^{1/3}(1+2x^3)(1+x^3)^{1/3}\le H,
$$
since $c/B\le1-4x/u$ and $(1+y)^{1/3}\le1+y/3$ for $y\ge0$. This contradiction proves both bounds, including the algebraic liminf of at least $4/3$.

## Unit coefficient (1A)

For $v\ge12^3$ use 1B. For $134\le v<12^3$ let $m$ be the largest integer with $m^3<v^2$. Set $t=\lfloor 2v/(3m)\rfloor$ and $b=\lfloor\sqrt{8t(v-1-m+2t)}\rfloor$. For every $1\le E\le m$ the finite certificate checks directly that $\Delta,t>0$, $b^2\le8t(\Delta+2t)$ and
$$
(4t+b)(P-tQ)>2\Delta k E(v+E).
$$
This contradicts T1 in all 146,329 cases. Zero excess was excluded by (1). Thus $E^3\ge v^2$, equivalent for integral $E$ to the stated ceiling. The separate Lean proof has a smaller finite range and independently proves this result.

## Fixed $j$ (2B)

It suffices to consider a subsequence on which $E/v^{2/3}$ tends to a finite liminf, since an infinite liminf is immediate. Then $E=o(v)$, $\Delta=(j-1)(v-1)-E\sim(j-1)v$, $P\sim2(j-1)v^3$ and $k\sim v$. Both required signs eventually hold. Divide T2-Poly by $v^9$ to obtain $256(j-1)^3\le9\pi^2(j-1)\lim(E/v^{2/3})^3$ along this subsequence.

## At least $2v$ columns (2C)

Delete columns to keep $k=2v$, so $\Delta=(v-1)^2-E$. For any subsequence on which $E/v^{4/3}$ has finite limit $a$, $\Delta/v^2\to1$ and $R/v^4\to1-\sqrt2\,a^{3/2}$. Divide (3) by $256v^{12}$ and take real cube roots to get $1\le(9\pi^2/16)^{1/3}a+\sqrt2\,a^{3/2}$. The right side increases continuously from zero to infinity, proving the liminf assertion.

Suppose $0<E\le v^{4/3}/3$. For $v\ge64$, $E/v^2\le1/48$, $1-2/64-1/48\le\Delta/v^2\le1$, $Q/(2v^4)\le2/48$, and the subtracted radical term in $R/v^4$ is at most $\sqrt{2/27}<273/1000$. Consequently
$$
(R/v^4)^3\ge(1-2/64-1/48-2/48-273/1000)^3>90/(16\cdot27).
$$
But (3) gives $(R/v^4)^3\le9\pi^2/(16\cdot27)$, a contradiction. For $16\le v<64$, the certificate enumerates all 2,191 positive integers $E$ paired with these $v$ such that $27E^3\le v^4$. It checks $\Delta>0$ and contradicts (3) using upper bounds on both $\pi$ and $\sqrt{2\Delta E^3}$ with outward rounding.

## Comparison and verification

Kokkala et al. [Corollary 2](https://arxiv.org/abs/1901.03594) prove the stronger $v^2+v-1$ lower bound at $k=v+2$ under uniformity. The unrestricted conjecture there is attributed to B. Stevens's 1998 thesis. See also [Stevens, Moura and Mendelsohn](https://doi.org/10.1023/A:1008329410829) on transversal covers.

In [C. Smolen's supporting data](https://zenodo.org/records/25096169), the Theorem 1 test excludes $E$ if
$$
2N\Delta+kE(2v-k+1)>k(k-3)E^2.
$$
This test compares global agreement totals. To see the difference, sum (1) and use $\sum_{\text{cells}}d^2\le\sum_{\text{blocks in }i} e^2$ for each ordered pair $i,j$. Writing $S=\sum_{\text{all blocks}}e^2$ gives
$2N\Delta+2kvE+2S\le Q+(k-1)S$; using $S\le kE^2$ for $k\ge3$ gives exactly the test. In contrast, (1) forces enough agreements even on rows that avoid the most frequent blocks.

The archive gives $\lfloor\sqrt{2v}\rfloor$ extra rows for $v\ge3$ at $v+2$ columns and $\lfloor v/\sqrt2\rfloor$ at $2v$. For the full test, the difference of the two sides is a quadratic in $E$ with constant $2v^2(k-v-1)(v-1)$, linear coefficient $2(k-v-1)(v-1)-2v^2+k(2v-k+1)$, and quadratic coefficient $-(k-1)(k-2)$. For $k>v+1$ there is one positive root. At $k=v+2$ it is asymptotic to $\sqrt{2v}$ and at $k=2v$ to $v/\sqrt2$. Deleting columns cannot improve these leading terms. For $3\le k'\le v+1$ the constant and linear coefficients are nonpositive. For $v+2\le k'\le2v$, the linear coefficient is negative for sufficiently large $v$ (it simplifies to $-(k'-2v)^2-k'+2$). The squared root is then at most $2v^2(k'-v-1)(v-1)/((k'-1)(k'-2))$, bounded by $(1/2+o(1))v^2$ uniformly since $2(y-1)/y^2\le1/2$ for $1\le y=k'/v\le2$.

The finite certificate and the rational inequalities above are in `check.py`. It bounds $\pi$ by the alternating arctangent series using $\pi=16\arctan(1/5)-4\arctan(1/239)$, which follows by the tangent addition law. `Solution.lean` proves T1-Nat, T1-Poly, 1A and the $4/3$ liminf in core Lean 4.37.0. The integral theorem and the other corollaries are mathematical proofs with exact arithmetic checks. Gemini derived the original theorems and Lean proofs. GPT independently checked them, wrote the arithmetic certificate and revised the exposition. It has received no human peer review.
