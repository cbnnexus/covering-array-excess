# A lower bound for covering arrays by averaging signed agreements

**Theorem.** Let $L\ge1000$ be real. For every integer $v$ with $\log_2 v\ge L^{500}$, every $N$-row strength-two covering array on $v$ symbols in $k=v+2$ columns satisfies

$$
 N-v^2>L v^{2/3}.
$$

In particular for $\log_2 v\ge1000^{500}$ take $L=(\log_2 v)^{1/500}$. This is an explicit logarithmic improvement over the two-thirds power. Thus $E(v)=\mathrm{CAN}(2,v+2,v)-v^2$ satisfies $E(v)/v^{2/3}\to+\infty$. Coverage means that every ordered pair of symbols occurs in some row in any two distinct columns. The minimum exists since all words suffice. The threshold is impractical. The power of $v$ remains $2/3$ and the conjectured $v-1$ bound remains open.

All sums of pairs are ordered. The proof works on arbitrary sets of at most $L^4 v$ typical rows. On each such set we make one partition, approximating signed agreements by averaging over the row classes. We then measure the error of the same averaging operation on a binary incidence matrix's Gram matrix in two ways. The diagonal of a second Gram matrix forces a large error unless the shared symbols concentrate in a few blocks. Finally we count triangles from two different centers, keeping agreements with all exceptional rows.

Unsubscripted norms of vectors are Euclidean. Matrices have operator or Frobenius norms as indicated. $P^2$ is a matrix square, $P_{rs}^2$ an entry squared. Subscripts on rectangular matrices select rows, or rows and columns if both are specified. A block is a column together with one symbol. We use $x\in r$ to mean that row $r$ lies in block $x$.

The argument below uses real arithmetic. Section 5 describes the integer version checked in Lean and the deduction of the real statement.

Suppose for contradiction that $E=N-v^2\le Lq^2$, $q=v^{1/3}$. We use $q\ge L^{100000}$ throughout, since $L^{500}\ge300000\log_2 L$. Also $v^2\le N\le2v^2$, $k,v+E\le2v$. Rows are indexed with arbitrary repetitions.

## From coverage to signed agreements

Let $B$ be the binary incidence matrix of rows against the $kv$ column-symbol blocks. Write $|x|=v+e_x$, $|x\cap y|=1+d_{xy}$ for different columns. Coverage gives $N\ge v^2$, nonnegative $d$, and summing cells gives $\sum_{y\text{ in column }i} d_{xy}=e_x$ if $i$ differs from the column of $x$. Thus $e\ge0$, $d_{xy}\le\min(e_x,e_y)$ and $\sum_{x\text{ in column }i}e_x=E$. Put $D_{xy}=d_{xy}$ across columns, $D_{xx}=e_x$ and zero elsewhere. Its column sums are $k e_y$.

Write $m=BB^t$, $P=m-J-vI$, $Y=BD$, with $J$ all ones. Then $P_{rr}=1$ and $P_{rs}=m_{rs}-1$ otherwise. In a row $r$ put

$$
 h_r=\sum_{x\in r}e_x,\quad R_r=\sum_{x\ne y\in r}d_{xy},
 \qquad b_r=\sum_{x\ne y\in r}d_{xy}/(1+d_{xy}).
$$

We have

$$
 \sum_r h_r\le k(v+E)E,\qquad \sum_r b_r=k(k-1)E.
$$

These follow by charging each block $v+e$ times and each cell $1+d$ times. Cauchy gives $R^2\le b(R+h^2)$ since $d_{xy}^2\le e_xe_y$, so $R\le b+h\sqrt b$. Counting other rows in each cell gives

$$
 \sum_{s\ne r}m_{rs}(m_{rs}-1)=R_r,\quad
 \sum_s P_{rs}=v-E+h_r,\quad
 \sum_s P_{rs}^2=R_r-v+2+E-h_r.
 \tag{1}
$$

For the middle identity use $\sum_s m_{rs}=kv+h_r$. Also $0\le Y_{ry}\le h_r$. The crucial full matrix identity is

$$
 P_{rs}+(P^2)_{rs}/v
 = \sum_y Y_{ry} B_{sy}/v+(2+E-h_r-h_s)/v.
 \tag{2}
$$

Indeed $B^t B=vI+D+J_{\rm cross}$ where the last matrix is one exactly between different columns. Hence $m^2=vm+BDB^t+k(k-1)J$. Expand $(m-J-vI)^2$.

## 1. Typical rows

Keep first the set $G_0$ where $h,b\le L^2q^2$. As $\sum h,\sum b\le4NLq^2$, we lose at most $8N/L$ rows. On this set $R\le b+h\sqrt b$ and (1) give

$$
 \sum_s|P_{rs}|\le\lVert p_r\rVert^2\le L^4v,\qquad p_r=P_{r,:},
$$

using integrality. All norms of $p_r$ here and below include the entries outside $G_0$. Thus $X=B-J/v$ has $\lVert X_{G_0}\rVert_{\rm op}^2\le 2L^4v$ by $XX^t=vI+P-(2/v)J$ and the absolute row sums (bound each $2|z_r z_s|$ by $z_r^2+z_s^2$ in a quadratic form).

Put $a=q/L^{2200}$. For $b_0$ one of $a,L^{22}q,L^{80}q$, put $I_0=\lbrace y:e_y\le b_0\rbrace$. Since each column $y$ of $D$ sums to $ke_y$ and all its entries lie in $[0,e_y]$, the sum of squares on these columns is at most $k^2 E b_0$. Use $Y=XD+JD/v$, the operator bound applied to each column, and $\sum_{I_0}e_y^2\le k E b_0$ to obtain

$$
 \sum_{r\in G_0,y\in I_0}Y_{ry}^2
 \le 4L^4 v k^2 E b_0+2N(k/v)^2 k E b_0
 \le32L^5 Nv^2(b_0/q).
$$

Retain $G\subseteq G_0$ where, for all three cutoffs,

$$
 \lVert Y_{r,I_0}\rVert\le L^5 v\sqrt{b_0/q}.
 \tag{3}
$$

We lose at most $96L^{-5}N$ more rows. Hence $|G|\ge0.9N$.

Call blocks with $e_x\le a$ light. Let $A$ keep only the other blocks in $B$, and $j=AA^t$. On $G$ we have $j_{rr}\le M=L^{2202}q$ by $h_r$. Count ordered pairs of agreements whose first block is light to obtain

$$
 \sum_{s\ne r}(m_{rs}-j_{rs})(m_{rs}-1)
 =\sum_{x\in r\ {\rm light},\ y\in r,\ y\ne x}d_{xy}
 \le (1+a) b_r.
$$

For $s\ne r$ with $P_{rs}>0$, $m_{rs}\ge2$, so $m_{rs}-j_{rs}\le2(m_{rs}-1)$. Consequently

$$
 \sum_{s\ne r:P_{rs}>0}(m_{rs}-j_{rs})^2\le4L^2q^2a.
 \tag{4}
$$

## 2. One partition of a set of rows

Fix any nonempty $T\subseteq G$, $t=|T|\le L^4v$. In this section and the next, $P_T$ denotes the **square** $P_{T,T}$, while $p_r$ always has all $N$ coordinates. Then

$$
 \lVert P_T\rVert_F\le L^4v,\qquad
 \lVert j_{TT}\rVert_F\le t+\lVert P_T\rVert_F+M\sqrt t\le3L^4v,
$$

using $j\le1+P$ off the diagonal. Denote the blocks $a<e_y\le Hq$ by $I_H$ for $H=L^{22},L^{80}$ (hereafter the subscripts denote multipliers). For any $r\in G$ we get from (2)

$$
 P_{T,r}= A_{T,I_H}(Y_{r,I_H}/v)^t -
 (P_{T,:}/\sqrt v)(p_r/\sqrt v)^t + e,\qquad
 \lVert e\rVert\le (L^4/H)\sqrt t+ L^{-1000}\sqrt v .
 \tag{5}
$$

Indeed higher blocks cost at most $h_r h_s/(Hqv)\le L^4/H$ per entry because $Y_{ry}\le h_r$. The scalar term costs at most $5L^2/q$ per entry. Light blocks cost in norm at most $2L^7 L^{-1100}\sqrt v$ by (3) and $\lVert B_T\rVert_{\rm op}^2\le v+L^4v+t$, using $B_TB_T^t=vI+P_T+J$. The scalar and light costs together fit in the second error term.

**Partition lemma.** There is a partition of $T$ into at most $q^{1/100}$ classes such that, writing $Q$ for averaging within each class,

$$
 \lVert(I-Q)P_T\rVert_F\le L^{-68} v.
 \tag{6}
$$

Indeed take $H=L^{80}$ and concatenate the two matrices in (5) into $U$. Each column $z=P_{T,r}$, $r\in T$, has the form $Uu+e$ with $\lVert u\rVert\le2L^{45}$ by (3) and $\lVert e\rVert\le2L^{-74}\sqrt v$. Put $K=UU^t$. Its first summand is bounded entrywise between zero and $j_{TT}$, and its second has entries bounded in absolute value by $L^4$. For the latter one can also use the Frobenius estimate

$$
 \lVert(P_{T,:}/\sqrt v)(P_{T,:}/\sqrt v)^t\rVert_F
 \le \lVert P_{T,:}/\sqrt v\rVert_F^2 \le L^4 t\le L^8v.
$$

Thus $\lVert K\rVert_F^2\le L^{17}v^2$.

Every entry of $Uu$ has absolute value at most $M L^2/q + L^4\le L^{2205}$, by $Y_{ry}\le h_r$ and Cauchy on the second term. Start with one class. Averaging $Q$ is a symmetric orthogonal projection. If (6) fails, some column $z$ satisfies $\lVert(I-Q)z\rVert>L^{-70}\sqrt v$. Refine each class by the integer value of $z$ clipped from above at $\lceil L^{2205}\rceil$. The clipped vector differs from $z$ by at most $|e|$ entrywise because the clipping threshold is at least every entry of $Uu$. Since the clipped vector is constant on each new class and class means minimize squared error, the new averaging projection $Q'$ satisfies $\lVert(I-Q')z\rVert\le2L^{-74}\sqrt v$. The difference $D_0=Q'-Q$ is an orthogonal projection because $Q'Q=QQ'=Q$. Thus

$$
 \lVert D_0 Uu\rVert\ge \lVert(I-Q)z\rVert-\lVert(I-Q')z\rVert-\lVert e\rVert
 \ge \tfrac12 L^{-70}\sqrt v.
$$

For any matrix $W$, Cauchy on the entries gives
$\lVert Wu\rVert^2=\langle W^tW,uu^t\rangle_F\le \lVert WW^t\rVert_F\lVert u\rVert^2$,
where $\lVert W^tW\rVert_F=\lVert WW^t\rVert_F$ by expansion. Take $W=D_0 U$. Since $\lVert D_0 K D_0\rVert_F\le\lVert D_0 K\rVert_F$, the increase in squared norm satisfies

$$
 \lVert Q'K\rVert_F^2-\lVert QK\rVert_F^2=\lVert D_0K\rVert_F^2
 \ge \frac{\lVert D_0 Uu\rVert^4}{\lVert u\rVert^4}
 \ge L^{-464}v^2.
$$

Here $u\ne0$ by the lower bound just obtained. The last inequality uses $2^8\le L^4$. The potential starts nonnegative and never exceeds $\lVert K\rVert_F^2$. There are at most $L^{481}$ refinements, each splitting any class at most $L^{2206}$ ways since $z\ge-1$. Hence the base-two log of the class count is at most

$$
 2206 L^{481}\log_2 L \le L^{500}/300\le (\log_2 v)/300.
$$

This proves (6).

## 3. Comparing the two Gram matrices

On $T$ write $d_x=\sum_{r\in T}A_{rx}$ for a block degree (distinct from the cell excess $d_{xy}$). Remove from $A_T$ the blocks with $d_x\ge D_*=q^{11/4}$, leaving a matrix $F$. Put $J'=FF^t$, and let $C$ agree with $J'$ on $\lbrace P_T>0\rbrace$ and vanish elsewhere. Put $B'=J'-C$. On nonpositive entries there is at most one agreement, so $B'$ is binary. Our conclusions will be

$$
 \lvert\lbrace(r,s)\in T^2:P_{rs}>0\rbrace\rvert\le L^{-130}v^2,\qquad
 \sum_{x\ {\rm left}} d_x^2\le L^{-62}v^2 .
 \tag{7}
$$

First, $C$ is close in Frobenius norm to $f(P_T)$, where $f(n)=1+n$ for positive integers and $0$ otherwise. For each removed block $x$,

$$
 \sum_{r\ne s\in T:\ r,s\in x}(m_{rs}-1)
 =\sum_{r\in T\cap x}\ \sum_{y\in r,\ y\ne x}
 (|T\cap x\cap y|-1)\le L^2 q^2 d_x
$$

by $d_{xy}\le e_y$ and $h_r\le L^2 q^2$. Also $\sum_x d_x^2=\sum j_{TT}\le 3L^8v^2$, so the sum of removed degrees is at most $3L^8v^2/D_*$. On positive off-diagonal entries use $`(m_{rs}-J'_{rs})^2\le 2(m_{rs}-J'_{rs})(m_{rs}-1)`$, splitting the missing agreements into light and removed. By the count preceding (4), and treating the diagonal separately,

$$
 \lVert C-f(P_T)\rVert_F^2
 \le4t L^2 q^2a+6L^{10}q^2v^2/D_*+t(M+2)^2
 \le L^{-1000} v^2 .
 \tag{8}
$$

Since $f$ is 2-Lipschitz on integers, the within-class sum of squared deviations in each column increases by a factor of at most four under $f$. Indeed on a class of size $n$ this sum is the sum of all ordered squared differences divided by $2n$. By (6) and (8),

$$
 \lVert(I-Q)C\rVert_F\le L^{-67}v .
 \tag{9}
$$

Here is the key comparison. Write $R=I-Q$, and let $a_x$ denote a column of $F$. Projecting on the right is a contraction. Expanding the two Gram squares gives

$$
 \lVert RJ'\rVert_F^2\ge \lVert RJ'R\rVert_F^2
 =\lVert F^t R F\rVert_F^2
 \ge \sum_{x\ {\rm left}} (d_x-\lVert Qa_x\rVert^2)^2
 \ge \sum_{rs}J'_{rs}-2D_*\lVert QF\rVert_F^2 .
 \tag{10}
$$

Each class $U_0$ contributes $\sum_{U_0^2} J'/|U_0|\le\lVert J'\rVert_F\le3L^4v$ to $\lVert QF\rVert_F^2$. Thus the loss in (10) is at most $6D_*q^{1/100}L^4v\le L^{-1000} v^2$.

On the other hand, $B',C$ have disjoint supports, and $QB',QC$ are nonnegative. Hence $\langle RB',RC\rangle_F=-\langle QB',QC\rangle_F\le0$. Consequently

$$
 \lVert RJ'\rVert_F^2\le\sum_{rs} B'_{rs}-\lVert QB'\rVert_F^2+\lVert RC\rVert_F^2 .
$$

Cancelling the common sums using (9) and (10) yields

$$
 \sum_{rs} C_{rs}+\lVert QB'\rVert_F^2\le L^{-133}v^2.
 \tag{11}
$$

Every positive position either has $C_{rs}\ge1$ or contributes at least one to (8). Also $\sum B'=\sum QB'\le t\lVert QB'\rVert_F$. Adding the bound for $\sum C$ gives $\sum J'=\sum_{x\ {\rm left}}d_x^2\le (L^{-133}+L^{-62.5})v^2$. These prove (7), including sets consisting of a single row.

## 4. Signed sums and triangles

For every $r\in G$ and $T\subseteq G$, $t\le L^4v$, we now have

$$
 \left|\sum_{s\in T}\left(P_{rs}+(P^2)_{rs}/v\right)\right|\le L^{-12}v .
 \tag{12}
$$

The empty case is immediate. Sum (5) with $H=L^{22}$. The error costs at most $L^{-18}t+L^{-1000}\sqrt{vt}$. Each removed block in $I_H$ costs at most $t h_r/v\le t L^2/q$, and there are at most $3L^8v^2/D_*^2=3L^8 q^{1/2}$ such blocks. The remaining inner product is bounded by $L^{16}\cdot L^{-31}v$ by (3), (7) and Cauchy. These bounds sum to less than $L^{-12}v$.

For $r\in G$ put $S_r=\lbrace s\in G:P_{rs}>0\rbrace$ and $Z_r=\lbrace s\in G:P_{rs}<0\rbrace$. The union has size at most $L^4v$ by the absolute row sum bound. In counting triples with $s,u\in S_r$ and $P_{su}<0$, fix **$s$** first. Then $r,u\in S_s\cup Z_s$ and $P_{ru}>0$. By (7),

$$
 \sum_{r\in G}\lvert\lbrace(s,u)\in S_r^2:P_{su}<0\rbrace\rvert\le L^{-130}Nv^2 .
$$

Apply (12) with center $s\in S_r$ and set $S_r$, and sum over $s,r$. The only negative value is $-1$, so

$$
 \sum_{r\in G}\left\lVert\sum_{s\in S_r}p_s\right\rVert^2/v
 \le (L^{-130}+L^4 L^{-12})Nv^2\le2L^{-8}Nv^2.
$$

Indeed $`\sum_{s,u\in S_r}(P^2)_{su}=\lVert\sum_{s\in S_r}p_s\rVert^2`$, with all exceptional coordinates included. Using (12) again with center $r$ and set $S_r$ gives by Cauchy

$$
 \sum_{r\in G,s\in S_r}P_{rs}
 \le L^{-12}Nv+\sqrt{L^4Nv}\sqrt{2L^{-8}Nv^3}/v\le0.01Nv .
$$

But with $F_0$ the complement of $G$, the positive semidefinite identity $P+vI=XX^t+(2/v)J$ gives $\sum_{F_0^2}P\ge-v|F_0|$. Subtract the row sums in (1) over $F_0$ from those over $G$ and add $\sum_{F_0^2}P$. By symmetry

$$
 \sum_{G^2}P\ge |G|(v-E)-2v|F_0|-\sum h
 \ge (0.7-5L/q)Nv\ge0.69Nv .
$$

This contradicts the bound on its positive part.

## Comparison

The starting identities use the [weighted-pairs count](https://github.com/cbnnexus/covering-array-excess/blob/a6100e1c5d5195e6b14f92c340d28fc4cc8363c7/weighted-pairs/Proof.md). The earlier [light-block proof](https://github.com/cbnnexus/covering-array-excess/blob/846ad3637ebaffafe8282b323821ff1a691b0f3f/light-blocks/Proof.md) gives $E>(\sqrt[3]4+10^{-10})v^{2/3}$ for $v\ge10^{48}$ and uses neighborhood counts. The present factor grows without bound. The argument allows arbitrary frequencies. [Kokkala et al.](https://arxiv.org/abs/1901.03594v2) study the uniform case. [Smolen](https://zenodo.org/records/25365760) gives the unconditional lower bound $E(v)\ge\lfloor\sqrt{2v}\rfloor$ for $v\ge3$.

## 5. From the finite Lean theorem to the real bound

The file [DivMain.lean](DivMain.lean) proves the following integer statement for every indexed array satisfying pair coverage. For natural numbers $L\ge1000$ and $v\ge 2^{L^{499}}$,

$$
L^3v^2 < (N-v^2)^3.
$$

The subtraction here is in the integers. This form leaves room for rounding. For a real $x\ge1000$, take $r=\lfloor x\rfloor$. The integer estimate $(r+1)^{499}<r^{500}$ follows from

$$
(r+1)^j r\le (r+2j)r^j\qquad(2j\le r).
$$

Indeed the induction step uses $(r+1)(r+2j)\le r(r+2j+2)$ when $2j+2\le r$. Thus $(r+1)^{499}\le 2r^{499}<r^{500}$. If $x^{500}\le\log_2 v$, the integer $L=r+1$ satisfies $2^{L^{499}}\le v$. Strict monotonicity of cubing yields $N-v^2>L v^{2/3}>xv^{2/3}$.

[DivMinimum.lean](DivMinimum.lean) also checks the conclusion at the least feasible height. For existence, include a row for each triple $(i,a,b)$, with $a$ in column $i$ and $b$ elsewhere. Coverage gives $N\ge v^2$ and the least height is exactly $v^2+E(v)$. The theorem `divergence` gives

$$
\forall b\in\mathbb N\ \exists V\in\mathbb N\ \forall v\ge V,\qquad b^3 v^2<E(v)^3.
$$

Every real bound lies below some natural number. For positive $v$, taking cube roots and dividing by $v^{2/3}$ therefore proves divergence. For the explicit rate, `log_witness` proves that for integers $k\ge1000$, $v\ge2^{k^{500}}$ there exists a natural number $L$ with

$$
 v<2^{L^{500}}\quad\text{and}\quad L^3v^2<E(v)^3.
$$

Here $k$ is a threshold parameter. The number of columns is still $v+2$. Lean uses the integer part of $\log_2 v$, takes its integer 500th root, and adds one. Setting $k=1000$ and using monotonicity gives $(\log_2 v)^{1/500}<L<E(v)/v^{2/3}$. These interpretations using real powers, logarithms and limits are written deductions.

### How the integer proof represents the estimates

* [DivCounting.lean](DivCounting.lean) contains the exact row and matrix identities, the cut and the signed neighborhood sums. [DivRows.lean](DivRows.lean) deduces the frequency and moment bounds from coverage. A common denominator for the weights is the product of all ordered cross-column cell sizes. Each factor is positive. The centered incidence matrix is multiplied by $v$.
* [DivParams.lean](DivParams.lean) uses $s=\lfloor v^{1/300}\rfloor$, $q=s^{100}$ and $D_*=s^{275}$. In this version $q^3\le v<2q^3$, so the contradiction hypothesis implies $E\le 2Lq^2$. The proof checks the estimates with this slack. It proves $(L^{2206})^{L^{481}}\le s$ directly from the integer threshold. No estimate involving a rounded root is assumed.
* [DivClasses.lean](DivClasses.lean) scales $Q$ by $n$, the product over row indices of the sizes of their classes. A class of size $a$ contributes entries $n/a$ within the class and zero outside. The difference of nested projections in [DivGain.lean](DivGain.lean) uses a common denominator for both partitions. For the gain, replace $P_{T,:}/\sqrt v$ by $v$ copies of $P_{T,:}/v$, and the matching coefficients by $v$ copies of $-p_r^t/v$. This preserves $K$, $Uu$ and $\lVert u\rVert$. Multiplying both the resulting matrix and the coefficient vector by $v$ makes them integral. The new Gram matrix is $v^2 K$, so its squared Frobenius bound scales from $L^{17}v^2$ to $L^{17}v^6$.
* [DivPartition.lean](DivPartition.lean) proves (6) using these representations. The map enumerating $T$ is injective on indices. The array may give equal words at different indices. [DivGram.lean](DivGram.lean) proves the comparison underlying (10) and (11) with the scaled projection. The code applies the averaging operator to rows of symmetric matrices, which is equivalent up to transposition to the column formulation.
* [DivMain.lean](DivMain.lean) proves (7), (12) and the final contradiction. For the sum $M_+$ of positive entries on $G^2$, it obtains $69Nv\le100 M_+\le Nv$ with $Nv>0$. The signed products sum over all $N$ coordinates, including those outside $G$.

The formalization proves the integer theorems directly. Constants in intermediate estimates can differ from the real-arithmetic presentation above.
