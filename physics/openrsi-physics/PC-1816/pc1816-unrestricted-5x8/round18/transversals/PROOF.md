# Repeated-ray words and the fifth basis

Types **4 and 8** exclude every trace-one Alice marginal in the closed Frobenius ball of radius **7/80** about $I/3$. Type **7** excludes the closed operator-norm ball of radius **1/3000**. These statements apply to every complex qutrit realization of the indicated Alice bases, any shared state with that marginal, and any finite collection of Bob POVMs.

## Three distinct outcomes in one word

Let a word choose the rays $u_0,u_1,u_2$ with arbitrary repetitions. A Bob setting excluding it would give $G=X_0+X_1+X_2$ with $X_i\succeq0$ and $X_i u_i=0$. Conjugating by $G^{-1/2}$ on its support yields a POVM excluding the normalized rays proportional to $G^{1/2}u_i$ whenever their norms are nonzero. This necessary condition on the Alice marginal follows for mixed shared states by using the unnormalized conditional Alice states for each Bob outcome and grouping by the selected ray it annihilates.

For three unit vectors $v_i$ put $r_{ij}=|\langle v_i,v_j\rangle|$. A three-ray exclusion requires
$$
 S=r_{01}^2+r_{02}^2+r_{12}^2+2r_{01}r_{02}r_{12}\le1 .
$$
Indeed, let $s_{ij}=\|\sqrt{M_j}v_i\|$ for three grouped excluding effects $M_j$. Each row has squared norm one and $s_{ii}=0$. Only the remaining column $k$ contributes to the inner product of $v_i,v_j$, so $r_{ij}\le s_{ik}s_{jk}$. At these upper bounds, $1-S=(s_{01}s_{12}s_{20}-s_{02}s_{10}s_{21})^2$ by direct expansion using the row norms. [Earlier three-state CFS derivation](../../round6/rigidity_c2/REPORT.md)

## One ray through three bases

Select the shared ray $v$ in all three bases. From each of the last two bases draw a normalized steered ray $Y$ or $Z$ independently with Born weights. Their mean projectors both equal $G$. With $g=v^*Gv>0$ and $P$ the normalized projector onto $G^{1/2}v$, averaging $S$ and applying the triangle inequality to its product term gives
$$
 1\ \ge\ 2\operatorname{tr}(PG)+\operatorname{tr}(G^2)+2\operatorname{tr}(PG^2).
$$
In fact the absolute triple product is $|\operatorname{tr}(P P_Y P_Z)|$, and its mean is at least $\operatorname{tr}(PG^2)$. This is Round 8's SR-3 inequality. The new application identifies the census IDs and quantifies their common neighbourhood. [Round 8 shared-ray bounds](../../round8/m56_bounds/REPORT.md)

Jensen's inequality in the spectral measure of $v$ gives $\operatorname{tr}(PG)=(G^2)_{vv}/g\ge g$ and $\operatorname{tr}(PG^2)=(G^3)_{vv}/g\ge g^2$. Also $\operatorname{tr}G^2\ge g^2+(1-g)^2/2$, by compressing to $v^\perp$. Viability therefore requires $7g^2+2g-1\le0$. For traceless $G-I/3$, the Frobenius Cauchy–Schwarz inequality gives
$$
 |g-1/3|\le\|P_v-I/3\|_F\,\|G-I/3\|_F=\sqrt{2/3}\,\|G-I/3\|_F.
$$
On the claimed ball $g>157/600$ and $7(157/600)^2+2(157/600)-1>0$. The degree-three test applies to types 4 and 8. They account for 75,536 and 401,614 archived projective skeletons.

## Two disjoint pairs of bases

Suppose rays $x,r$ each occur in two bases and together cover four, leaving a basis $B$. At $I/3$ put $a=|\langle x,r\rangle|^2$. Every $u\in B$ yields a three-ray word. Completeness and the triangle inequality imply
$$
 \sum_{u\in B} S(x,r,u)
 =3a+2+2\sqrt a\sum_{u\in B}|\langle x,u\rangle\langle u,r\rangle|
 \ \ge\ 2+5a .
$$
Hence viability requires $a\le1/5$. This specializes the existing SR-5 inequality. On type 3 it bounds the overlap of labels 0 and 1, and on type 6 that of labels 1 and 2. These restrictions leave low-overlap realizations. The census verifier lists every disjoint pair among the ten types. [Round 8 SR-5](../../round8/m56_bounds/REPORT.md)

## Type 7 from an identified third outcome

The central basis of type 7 is $(x,y,z)$ with census labels $(0,1,3)$. One other basis contains $x$, one contains $y$, and the two remaining bases both contain $r$ (label 2). Write $b=|\langle y,r\rangle|^2$ and $c=|\langle z,r\rangle|^2=1-a-b$. For the pair $x,r$, the remaining basis contains $y$. Its contribution to the preceding sum is exactly $a+b$, because $x\perp y$. The other two terms are each at most one, giving $4a\le b$. The complementary pair $y,r$ gives $4b\le a$. Thus $a=b=0$ and $r=z$ as projectors. The archived type requires these rays to be distinct. This uses the specified outcome in each remaining basis in addition to the averaged SR-5 bound.

### A radius uniform over the rotations

The following estimates also cover the limiting coincidence $r=z$. Suppose $T=3G=I+E$ with $\|E\|_{\rm op}\le1/1000$. For three selected unit rays put $D_{ij}=\langle u_i,Tu_j\rangle$. After clearing the normalization factors, their necessary steered inequality is
$$
 |D_{01}|^2D_{22}+|D_{02}|^2D_{11}+|D_{12}|^2D_{00}
       +2|D_{01}D_{12}D_{20}|-D_{00}D_{11}D_{22}\le0.
$$
Changing $T$ to $I$ changes each factor or its modulus by at most $\epsilon=\|E\|_{\rm op}$. Every factor has modulus at most $1+\epsilon$. Telescoping each triple product bounds the total change by $18\epsilon(1+\epsilon)^2<1/50$. Thus every three-ray word must have its unsteered $S\le1+1/50$. The term $S(x,r,y)=a+b$ is an exact geometric identity even away from $I/3$. The other two terms from each sum give
$$
 4a\le b+2/50,\qquad 4b\le a+2/50,\qquad
 \max(a,b)\le1/75 .
$$

In basis order $(z,x,y)$ take the Hermitian $K$ with diagonal $(1/4,-1,-1)$, $K_{xy}=0$, and $|K_{zx}|=|K_{zy}|=3/8$. Select $z$ in the central basis and $r$ in its two bases. In the additional basis through $y$, the other rays form an orthonormal pair in $(z,x)$. Select the ray with $q=|u_x/u_z|\le1$ and align the phase of $K_{zx}$ to maximize its expectation. The resulting expectation divided by $|u_z|^2$ is $(1-q)(1/4+q)\ge0$. Handle the basis through $x$ using $K_{zy}$ independently. For every such choice of phases,
$$
 r^*Kr\ \ge\ c/4-a-b-\tfrac34\sqrt c\,(\sqrt a+\sqrt b)
 \ \ge\ \tfrac{73}{300}-\tfrac{2}{75}-\tfrac{3}{2\sqrt{75}}>0 .
$$

The signature of $K$ is $(+,-,-)$ since its $(x,y)$ block is negative definite and its $zz$ entry is positive. For $H=-\operatorname{adj}K$, each selected ray $u$ with $u^*Ku\ge0$ has $H|_{u^\perp}\succeq0$, by interlacing and the compression determinant $(\det K)u^*Ku$. Here the restriction denotes compression. If one Bob setting excluded the selected word, then $\operatorname{tr}(HG)\ge0$ by pairing with its positive decomposition. But the principal cofactors give $\operatorname{tr}H=-7/32$. The sum of absolute products of the eigenvalues of $K$ in pairs is at most $\|K\|_F^2=21/8$. Hence $\operatorname{tr}(HT)\le-7/32+(21/8)/1000<0$. This contradiction rules out all realizations of type 7 on the closed operator-norm ball in the statement. Its census multiplicity is 999,231. [Adjugate word separator](../../round16/planes/PROOF.md)

## Type 5 and its unrestricted fifth basis

Type 5 has central basis $(x,y,z)$, one further basis through each of its three rays, and a fifth basis $B$. Fix any $r\in B$, and put $c=|\langle z,r\rangle|^2$. Select $z$ from both bases containing it. In the child basis through $x$ choose $v$ uniformly from the two outcomes in $(z,y)$, and independently choose $w$ in $(z,x)$ from the child through $y$. A viable marginal at $I/3$ would make each of the resulting four words excludable. The Round 6 four-state qutrit theorem bounds $A^2+B_1^2+C^2+AB_1+B_1C+CA\le1$ on each, where the three variables are the products of absolute overlaps along the three opposite pairs of the four chosen rays. [Four-state theorem and its certificate](../../round6/rigidity_c2/REPORT.md)

Here set $U=|\langle z,v\rangle|$, $V=|\langle z,w\rangle|$, $g=|\langle r,v\rangle|$ and $k=|\langle r,w\rangle|$. The subspaces of the two chosen rays give $|\langle v,w\rangle|=UV$. The three opposite-pair products are $A=\sqrt c\,UV$, $B_1=Uk$ and $C=Vg$. By completeness $\mathbb E U^2=\mathbb E V^2=1/2$ and $\mathbb E g^2+\mathbb E k^2=(1+c)/2$. Also $\mathbb E(Ug),\mathbb E(Vk)\ge\sqrt c/2$ by the triangle inequality in the two planes. Thus the three squares average to $(1+2c)/4$ and each of the three cross products averages to at least $c/4$. This forces $c\le3/5$.

Any entry above $3/5$ in the full three-by-three table of squared overlaps between the central and free bases therefore excludes that realization at $I/3$, for any choices of its three child rotations. This bound alone permits a basis unbiased to the central basis. The full type remains open under this test.

### An all-state excluded neighbourhood inside the type 5 overlap bound

Take the three coordinate rays as the central basis. The spoke through each axis uses the pair $(e_j\pm i e_k)/\sqrt2$ on its perpendicular plane. The fifth basis consists of the three permutations of $(-1,2,2)/3$. Its largest central overlap squared is $4/9$, below $3/5$. In fact all 36 shortened words selecting a central ray $a$, the same $a$ in its spoke, one rotating ray in each other spoke, and a free ray, satisfy the scalar four-state bound above. If the free ray has coefficient of magnitude $2/3$ on $a$, the opposite-pair products are $1/3,\sqrt2/3,\sqrt5/6$ up to permutation. Otherwise they are $1/6,\sqrt5/6,\sqrt5/6$. In the larger case the scalar expression is less than $8851/9408<1$, using $\sqrt2<10/7$, $\sqrt5<9/4$.

A direct Hermitian separator rules out every shared state. In the ordered coordinates $(e_0,e_1,e_2)$ use the word with distinct unnormalized rays
$$
 e_0,\quad (1,i,0),\quad(1,0,i),\quad(2,-1,2)
$$
and the matrix
$$
 H=\begin{pmatrix}
 -10&5+5i&-4+5i\\
 5-5i&3&-1-4i\\
 -4-5i&-1+4i&6
 \end{pmatrix}.
$$
For each listed $u$, in order, $u^*[(\operatorname{tr}H)I-H]u$ equals $9,15,12,52$ and $u^*\operatorname{adj}(H)u$ equals $1,2,1,3$. Dividing by $\|u\|^2$ gives the positive trace and determinant of the compression to $u^\perp$. The configuration is invariant under coordinate permutations, which may reorder outcomes of a spoke. Thus every permuted matrix is a valid separator for its permuted word. Summing the six matrices gives $-2I$, whose pairing with every trace-one marginal is negative. At least one word must survive.

This argument extends to every configuration whose fifteen labeled projectors lie within **closed operator-norm distance $1/1100$** of the corresponding central configuration projectors. Align the basis and outcome labels and allow a common unitary. For a matched ray-projector displacement $\Delta P$, its trace norm is at most $2/1100$, since it has rank at most two. Here $\|H\|_{\rm op}\le\|H\|_F=19$ and $\|\operatorname{adj}H\|_{\rm op}\le \|H\|_F^2/2=361/2$ by the eigenvalue pair products. Thus the change in the compression trace is at most $38/1100$, and the change in its determinant is at most $361/1100<1/3$, the smallest normalized determinant at the centre. The compression traces at the centre are all at least $52/9$. The strict margins hold for each labeled occurrence of a shared ray, even if these occurrences separate in the perturbation. Summing the same six matrices again excludes every shared state on the whole neighbourhood.

## An additional free-basis constraint on types 3 and 6

Write $u,v$ for two shared rays occurring on disjoint pairs of bases. Keep $v$ on its two bases and a fixed ray $r$ in the remaining fifth basis. Draw two more rays $Y,Z$ independently, one from each of the two bases through $u$, uniformly over their respective pairs in $u^\perp$. Put $P=I-P_u$, $p=|\langle u,v\rangle|^2$, $a=|\langle r,v\rangle|^2$, $b=|\langle r,u\rangle|^2$ and $D=|\langle r,Pv\rangle|$. The four-state theorem applied to these words at $I/3$ implies
$$
 2a+2(1-b)(1-p)+2\sqrt a\,D+D^2\ \le\ 4 .
$$
The same bound holds after exchanging $u,v$. To see the first inequality use the three products $\sqrt a|\langle Y,Z\rangle|$, $|\langle r,Y\rangle\langle v,Z\rangle|$ and $|\langle r,Z\rangle\langle v,Y\rangle|$. Their mean squared sum is $a/2+(1-b)(1-p)/2$ because both mean projectors are $P/2$. The cross term of the first product with either other one averages to at least $\sqrt a D/4$ by the triangle inequality and $P^2=P$. The cross term of the last two averages to at least $D^2/4$ by independence and the triangle inequality.

For example, if $u\perp v$, viability requires $5a-2b\le2$ and $5b-2a\le2$ for every free basis ray, even though the averaged three-ray bound $p\le1/5$ holds. This removes free bases close to either shared ray. It permits a free basis unbiased to a coordinate basis containing $u,v$.

Run `python3 -B verify.py` in this directory. The standalone standard-library replay reconstructs the census conditions and checks the cubic inequality, normalization, radius and witness constants exactly.
