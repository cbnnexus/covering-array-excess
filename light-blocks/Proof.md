# A finite proof by counting shared light symbols

Two rows are neighbors if both have bounded weight and they agree in exactly two columns. Counting how often their neighbors share symbols gives incompatible bounds on the average degree if the excess is too small. The argument uses only finite sums. The Lean files use natural numbers throughout.

## Statement and scope

Let $k=v+2$. Suppose an $N$ by $k$ array on $v$ symbols covers every ordered symbol pair in every two distinct columns. Write $E=N-v^2$. For every integer $v\ge10^{48}$ the theorem `covering_array_bound` in LightArray.lean gives

$$
15874010520682^3 v^2 < 10^{39} E^3.
$$

No bound on frequency imbalance or equality of indexed rows is assumed. Since $15874010519682^3>4\cdot10^{39}$, taking cube roots gives $E>(\sqrt[3]4+10^{-10})v^{2/3}$. This applies to a minimum-size array for each $v$ and therefore gives the same lower bound on the liminf of the normalized excess. Section 5 gives the exact formulation in Lean and explains its real interpretation.

The [previous weighted-pairs bound](https://github.com/cbnnexus/covering-array-excess/blob/a6100e1c5d5195e6b14f92c340d28fc4cc8363c7/weighted-pairs/Proof.md) gives the coefficient $\sqrt[3]4$. The exponent stays at $2/3$. Divergence of the ratio and the conjectured $v-1$ bound remain open.

## 1. The price of a row

Let $B$ be the binary incidence matrix of rows on the $kv$ column-symbol blocks. A block consists of the rows with a specified symbol in a specified column. All pair sums are ordered. A block $x$ has size $v+e_x$. Two blocks from different columns have cell size $1+d_{xy}$. Coverage and summing cells within a column give $E,e,d\ge0$, $\sum e_x=E$ within each column, and $d_{xy}\le\min(e_x,e_y)$. Set $d=0$ within a column. Let $D$ agree with $d$ off the diagonal and have diagonal $e$. Its column sums are $ke_y$ and its total is $k^2E$.

Use $T=10^8$. In each row $r$, summing over its blocks and pairs of distinct blocks, put

$$
h_r=\sum e_x,\quad R_r=\sum d_{xy},\quad
 P_r=\sum \min(T,d_{xy}),\quad W_r=2T h_r+P_r.
$$

If $m_{rs}$ counts agreements of indexed rows, then

$$
L_r=\sum_{s\ne r}(m_{rs}-1)(m_{rs}-2)
     = R_r+2(1+E)-2v-2h_r.
$$

Indeed $\sum_s m_{rs}=kv+h_r$, and $\sum_{s\ne r}m_{rs}(m_{rs}-1)=R_r$ by counting the other rows in each cell. Every slack term is nonnegative and each disjoint row costs two. Globally $\sum h_r\le (v+E)kE$ and $\sum P_r\le(T+1)k^2E$, using $(1+d)\min(T,d)\le (T+1)d$.

Choose $q=\lfloor(2v)^{1/3}\rfloor\ge10^{16}$. Suppose

$$
10^{10}E\le (10^{10}+1)q^2.
$$

Thus $1+E\le2q^2$, $1000(1+E)\le v$, and $k,v+E\le (1+10^{-12})v$. Both $k^2 E$ and $(v+E)kE$ are at most $(1+10^{-9})Nq^2$. In particular $\sum W_r\le300000002Nq^2$.

Suppress $r$. For $d\le T$ charge $d$ to the price. When $d>T$ use $2hqd\le h^2+q^2 d^2$. Since $\sum d^2\le h^2$, summing and dividing by $h$ gives

$$
2qT R\le 2qT P+h(P+Tq^2)
$$

with the zero case immediate. Hence if $W\le wq^2$ then

$$
16T^2 q R\le16T^2 w q^3+(w+T)^2q^4,
$$

using $4xy\le(x+y)^2$ with $x=2Th$, $y=P+Tq^2$. At $w=299999990$ this contradicts $R\ge q^3-4q^2$. At $w=302000000$ it implies $1000L_r\le31v$ by $L_r+2v\le R+4q^2$. Both comparisons use $10^{16}q^3\le q^4\le 2vq$.

Call a row regular when $W_r\le302000000q^2$ and write $G$ for those rows, $F$ for the rest. On $G$, $h_r\le2q^2$. The excess of total weight above $299999990Nq^2$ is at most $12Nq^2$, so $|F|\le .01N$ and $\sum_F P_r\le1812Nq^2$ using $W_r\le151(W_r-299999990q^2)$ on $F$.

## 2. Edges that remain inside G

For each cell write $g,f$ for the regular and exceptional counts, $p=\min(T,d)$ and $u=500q$. Then

$$
2uTgf\le Tg d^2+u^2fp+2uTgp.
$$

For $d\le T$ use $f\le d$ whenever $g>0$. Otherwise use $2ug\le u^2+g^2$ and $gf\le d^2$ whenever $gf>0$. Summing, the three costs are at most

$$
4TNq^4,\quad u^2\cdot1812Nq^2,\quad 2uT\cdot302000000Nq^2
$$

respectively. The first follows from $\sum_{r\in G} h_r^2$. Dividing by $2uT$ gives

$$
\sum_{r\in G,s\in F}m_{rs}(m_{rs}-1)=\sum gf\le .02Nv.
$$

Join two regular rows if $m_{rs}=2$, giving degree $n_r$, zero on $F$. Write $z_r$ for the number of rows disjoint from $r$. On $G$ we have $2z_r\le L_r\le.031v$ and $2000(1+h_r)\le v$. Since

$$
\sum_s(m_{rs}-1)_+=2v+h_r+z_r-E\le3v,
$$

removing the diagonal $v+1$ gives $n_r\le1.04v$. For the other direction use $m\le1+(m-1)(m-2)$ for $m\ne2$ off the diagonal. Therefore on $G$

$$
v\le n_r+1+E+L_r+\sum_{s\in F}m_{rs}(m_{rs}-1).
$$

Summing gives $\sum n_r\ge.92Nv$.

## 3. Counting shared light blocks

Set $a=\lfloor q/10^6\rfloor$, $M=4\cdot10^6q$. Selected blocks have $e_x\ge a$, light blocks have $e_x<a$. There are at most $M$ selected blocks per regular row, because $aM\ge 2q^2$. Also $M^2+2\le.005v$. For a center $r\in G$ write $d_y^*$ for its number of neighbors in block $y$ and set

$$
b_r^*=\sum_{y\ {\rm light}} d_y^*(BD)_{ry}.
$$

The key inequality for every block is

$$
d_y^*\le1+(BD)_{ry}+\sum_{u:m_{ru}=0}B_{uy}.
$$

Indeed $B^TB=vI+D+J_{\rm cross}$ with $J_{\rm cross}$ equal to one across different columns and zero elsewhere. Multiplication by $B$ gives $\sum_u m_{ru}B_{uy}=vB_{ry}+v+1+(BD)_{ry}$. Subtract the block size $v+e_y$ and the diagonal contribution $(v+1)B_{ry}$ to obtain

$$
\sum_{u\ne r}(m_{ru}-1)B_{uy}=1+(BD)_{ry}-e_y-B_{ry}.
$$

Each neighbor in block $y$ contributes one. Moving the negative terms from disjoint rows to the right gives the inequality. In particular $d_y^*\le1+h_r+z_r\le.016v$.

For neighbors $s,u$ let $j_{su},\ell_{su}$ count their shared selected and light blocks respectively. For a fixed neighbor $s$, remove its contribution to $d_y^*$ and sum over the light blocks it owns. This gives

$$
\sum_{u\sim r,\ u\ne s}\ell_{su}\le
 \sum_{y\ {\rm light}}B_{sy}(BD)_{ry}+2z_r+L_s.
$$

In fact the disjoint-row term is bounded by $\sum_{u:m_{ru}=0}m_{su}$. Each such $u$ is distinct from $s$, and $m_{su}\le 2+(m_{su}-1)(m_{su}-2)$. This includes exceptional rows with no restriction on their selected blocks.

Let $n=n_r$, $U=\sum_{s,u\sim r}j_{su}$ and $C=\sum_{s,u\sim r} j_{su}(j_{su}-1)$ including diagonal pairs. For distinct neighbors,

$$
j(j-1)+2\le2j+2\ell+(m-1)(m-2).
$$

Sum over the neighborhood, charging $M^2+2$ on each diagonal. The light-block inequality gives

$$
C+2n^2\le2U+2b_r^*+n(.062+.093+.005)v.
$$

We also need $6600U\le3250C+3800v^2$ from LightNeighborhood.lean. To see this, $U=\sum_{x\ {\rm selected}}(d_x^*)^2$. For each neighbor $s$ let $Q_s$ sum $d_x^*$ over its selected blocks. Then $\sum Q_s=U$. If $c_{xy}$ counts neighbors owning both selected blocks, $C=\sum_{x\ne y} c_{xy}^2$. Cauchy and $2v c_{xy}d_x^*d_y^*\le v^2 c_{xy}^2+(d_x^*d_y^*)^2$ yield

$$
U^2\le 1.04v\sum Q_s^2\le1.04v(v C/2+U^2/(2v)+.016vU).
$$

Use $U^2\ge(9/4)v^2U-(81/64)v^4$ and weaken coefficients to obtain the stated bound. Combining the two inequalities on $C$ and using $2nv\le n^2+v^2$ gives

$$
n_r v\le .9v^2+b_r^*.
$$

The same holds on $F$ with empty neighborhoods.


## 4. A centered second moment

Let $K=Nv^2$ and write $w_{ry}$ for $d_y^*$ at center $r$. In this section $y$ ranges only over light blocks and $x$ ranges over all blocks. Put $S_y=\sum_r w_{ry}$ and $C_{xy}=\sum_r B_{rx}w_{ry}$. Then $\sum b_r^*=\sum D_{xy} C_{xy}$. The row sum bound of $3v$ for positive excess agreements on $G$ implies

$$
\sum_x C_{xy}^2=\sum_{r,s} m_{rs}w_{ry}w_{sy}
 \le S_y^2+3v\sum_r w_{ry}^2.
$$

Use $2w_{ry}w_{sy}\le w_{ry}^2+w_{sy}^2$ and zero weights on $F$. Also $\sum_x C_{xy}=kS_y$, so subtracting $S_y/v$ from each entry drops at least $S_y^2$ from the square sum. For each $r$, $\sum_y w_{ry}^2$ counts shared light blocks among ordered neighbors, at most $n_r(n_r+3v)\le5v^2$ by the same row sum bound.

Apply $2XY\le X^2+Y^2$ with $X=C_{xy}-S_y/v$, $Y=1000v D_{xy}$ and sum. This gives

$$
2000v\sum_r b_r^*
 \le 15vK +10^6 v^2\sum_{x,y} D_{xy}^2+2000\sum_{x,y}D_{xy} S_y.
$$

Here $\sum D_{xy}^2\le ak^2 E$ and $10^6 v a k^2 E\le3K$ since $10^6 a\le q$ and $k^2E\le(1+10^{-9})Nq^2$. Each light block has size at most $2v$, each row has degree at most $2v$, and hence $S_y\le4v^2$. Therefore $1000\sum D_{xy}S_y\le4000v^2k^2E\le vK$. We get $\sum b_r^*\le.01K$. Summing the local bound forces $\sum n_r\le.91Nv$, contradicting section 2.

Thus $10^{10}E>(10^{10}+1)q^2$. Since $2v<(q+1)^3$ and $q\ge10^{16}$ we have $2\cdot10^{14}v\le(10^{14}+1)q^3$. Cubing the first inequality and squaring the second gives the claimed integer comparison, with the arithmetic in LightFinite.lean.

## 5. Minimum and limiting coefficient

For each $v>0$, form a row for each triple $(i,a,b)$ of a column and two symbols. Put $a$ in column $i$ and $b$ in all other columns. Taking this row for the requested $i,a,b$ covers the pair in columns $i,j$ for any $j\ne i$. Thus feasible heights form a nonempty set of natural numbers. LightMinimum.lean proves this construction, the existence and defining property of the least height $N_v$, and $N_v=v^2+E(v)$ for $E(v)=N_v-v^2$. In particular natural subtraction loses nothing. The code also handles $v=0$ by the empty array, which is irrelevant to the limit.

Put $D=10^{10}$ and $c=\sqrt[3]4+1/D$. The theorem `LightMinimum.strict_separation` gives positive denominator $b$ and numerator $a$ with

$$
4(Db)^3 < (Da-b)^3,\qquad a^3v^2 < b^3 E(v)^3\quad(v\ge10^{48}).
$$

The witnesses are $a=15874010520682$, $b=10^{13}$. The first inequality forces $Da>b$, so together the inequalities mean $c<a/b<E(v)/v^{2/3}$ throughout this tail.

The theorem `LightMinimum.liminf_bound` proves that for every natural $p,d$ with $d>0$ and

$$
\max(Dp-d,0)^3 < 4(Dd)^3,
$$

there is a threshold after which $p^3v^2<d^3 E(v)^3$ always holds. This is the rational form of the lower bound on the liminf. Indeed, the hypothesis says precisely $p/d<c$, including $p/d\le1/D$. The conclusion says $p/d<E(v)/v^{2/3}$ for all sufficiently large $v$. If the liminf were smaller than $c$, there would be a rational strictly between the two, contradicting that conclusion. The interpretation uses density of the rationals and monotonicity of cubing. Core Lean checks the integer statements without a real analysis library.

## Lean files

See [the build instructions](README.md#verification) for the pinned toolchain and independent checks.

| File | Role |
|---|---|
| LightNeighborhood.lean | Binary neighborhood sums, double count and local moment. Only the local results are used. |
| LightLocal.lean | Light agreements, diagonal cost and per-center bound. |
| LightGlobal.lean | Centered second moment and contradiction for degree lists. |
| LightProjection.lean | Incidence representation, cell and block identities, masks. |
| LightRows.lean | Lists of distinct neighbor indices, degree sum, light column estimates. |
| LightWeights.lean | Weighted projection, row slack and cut charging. |
| LightScalar.lean | Price envelope, exceptional rows and cut constants. |
| LightFinite.lean | Integer parameters, floor cube root, coefficient and rounding. |
| LightArray.lean | Ordinary array to incidence map and final theorem with all assumptions visible. |
| LightMinimum.lean | Construction, minimum, nonnegative excess, rational separation and liminf. |
