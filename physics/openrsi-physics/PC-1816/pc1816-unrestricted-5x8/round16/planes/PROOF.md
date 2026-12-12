# Shared-ray exclusions at variable states

Two previously open Alice incidence types, `5x8 #12` and `6x7 #33`, have **no viable marginal** in any complex qutrit realization. For any shared state and any finite collection of Bob POVMs, some deterministic classical response survives. For `6x7 #39`, a possible viable marginal must be diagonal in its distinguished basis and its weight on the singly repeated axis must be in $[2/5,1/2]$. This excludes type 39 at maximal entanglement. The three results reduce the 51 shared-ray types left by Round 12 at maximal entanglement to **48**, with 11 at $5\times8$ and 37 at $6\times7$. Their Round 11 projective skeleton multiplicities are 113,324, 76,388 and 141,107 respectively. [Round 12 census and earlier results](../../round12/shared_ray_exclusions/PROOF.md)

## Single words and compressed marginals

Use Alice's convention for rays and the trace-one marginal $G$. A Bob measurement that excludes a word gives a decomposition $G=\sum_j X_j$ into positive matrices, each annihilating one selected ray. Such a decomposition suffices for some purification of $G$, by conjugation with the pseudoinverse of $G^{1/2}$ on its support. Exclusion of every word requires a single marginal for all decompositions. Necessity applies to mixed shared states as well.

Let all selected rays $u_j$ belong to a fixed complex plane $W$, let $P$ project onto $W$, and let $v_j$ be the unit vector in $W$ perpendicular to $u_j$, up to phase. The word has a decomposition **if and only if** $A=PG|_W$ belongs to the positive cone of the $v_jv_j^*$. Equivalently, when $\operatorname{tr} A>0$, its normalized Bloch vector belongs to the convex hull of the antipodes of the selected rays. For $A=0$ the cone criterion still applies.

Necessity follows by compressing the positive summands to $W$. For sufficiency, write $G$ in blocks $[A,b;b^*,c]$ with $W$ first. Positivity gives $b\in\operatorname{ran} A$ and $c\ge b^*A^+b$. If $A=\sum_j h_jv_jv_j^*$, omit zero weights and lift each vector $v_j$ to $(v_j,b^*A^+v_j)$. The lifted projectors with coefficients $h_j$ have top block $A$, cross block $b$ and bottom entry $b^*A^+b$. Each annihilates the original $u_j$. The remaining nonnegative multiple of the projector onto $W^\perp$ annihilates every $u_j$.

A viable $G$ must be full rank. In rank one, choose from each basis an outcome with nonzero projection onto its support. In rank two, set $v=G^{1/2}u$ on the support. For every Alice basis $\sum vv^*=G$. If the two eigenvalues differ, take a traceless Hermitian $J$ on the support with $\operatorname{tr}(JG)>0$. Every basis then offers a $v$ with $v^*Jv>0$. For equal eigenvalues, choose a traceless $J$ avoiding zero on the finitely many nonzero $v$; each basis has a positive choice because the expectations sum to zero. A decomposition for this word would, after conjugation by the inverse square root on the support, sum to the two-dimensional identity with each nonzero summand supported on a chosen $v^\perp$. The expectation of $J$ on that line is negative, contradicting $\operatorname{tr}J=0$. The rank-one case is impossible since every nonzero summand has the same support.

As another consequence, the six previously counted types with a ray $r$ incident to at least $m-1$ bases are excluded at all states. Select $r$ wherever possible and select each of the three outcomes $s$ in the remaining basis in turn. A decomposition for a two-ray word forces $r^*Gs=0$, since each summand annihilates $r$ or $s$. Thus $Gr=0$. If $r$ occurs everywhere the one-ray word already forces $Gr=0$.

## Which residual types have a forced plane?

The incidence screen asks whether some ray $s$ has, in every basis, a ray known from a listed basis to be perpendicular to $s$. Then there is a word in $s^\perp$ in every realization. This test finds $5\times8$ IDs 11, 12 and $6\times7$ IDs 27, 30, 31, 32, 33, 39, 41. Other types could acquire coplanarities from further geometry.

Three of these types have an orthonormal basis $(a,b,c)$ meeting every basis. Each remaining basis contains exactly one of these axes, together with an orthonormal pair in its perpendicular plane. The counts of remaining bases through the three axes, up to permutation, are $(1,1,2)$, $(1,1,3)$ and $(1,2,2)$ for types 12, 33 and 39.

Every viable $G$ is diagonal in $(a,b,c)$. For example, choose any Hermitian $J$ on $a^\perp$ with both diagonal entries zero in $(b,c)$. In each basis missing $a$ select $b$ or $c$. In each basis through $a$ select one of the two rays in $a^\perp$ with nonnegative $J$-expectation. The perpendicular lines in $a^\perp$ all have nonpositive $J$-expectation. The plane criterion gives $\operatorname{tr}(JPGP)\le0$. Repeat with $-J$ to obtain equality, and vary the complex off-diagonal entry to obtain $G_{bc}=0$. Cycle the axes. Write the positive diagonal entries as $p_a,p_b,p_c$.

## A criterion for an obstructed word

Let a Hermitian $3\times3$ matrix $K$ have one positive and two negative eigenvalues and put $H=-\operatorname{adj}K$. Then $H$ has two positive and one negative eigenvalue. Whenever $u^*Ku\ge0$, the compression of $H$ to $u^\perp$ is positive semidefinite. Its determinant on that plane is $u^*\operatorname{adj}(H)u=(\det K)u^*Ku$ for unit $u$, and it has a positive eigenvalue by interlacing. If each basis offers an outcome with nonnegative $K$-expectation and $\operatorname{tr}(HG)<0$, select those outcomes. Their word admits no decomposition.

### Upper bound from two singly repeated axes

For types 12 and 33 label the multiply repeated axis $c$. Select $c$ wherever available. In each of the two remaining bases select a ray in $(c,a)$ or $(c,b)$ having coordinate on $c$ at least as large in modulus as its other coordinate. Denote the two ratios (other coordinate magnitude divided by $c$ coordinate magnitude) by $z_a,z_b\le1$.

In order $(c,a,b)$ set the diagonal of $K$ to $(0,-B,-D)$ for $B,D>0$, set $K_{ab}=0$, and choose $|K_{ca}|=Bz_a/2$, $|K_{cb}|=Dz_b/2$ with phases that make the respective cross terms positive. All selected expectations vanish. The lower diagonal $2\times2$ block is negative definite; a nonzero coupling gives one positive eigenvalue by its Schur complement. The couplings are nonzero for the distinct incidence rays here. Viability therefore requires
$$
p_cBD\le p_aD^2z_b^2/4+p_bB^2z_a^2/4
$$
for every $B,D$. Minimizing after dividing by $BD$ gives
$$
2p_c\le\sqrt{p_ap_b}\,z_a z_b\le\sqrt{p_ap_b}.
$$
In particular $p_c\le1/5$. The next test rules out even this range.

### A complementary lower bound from the rotating bases

Consider a distinguished basis with at most three remaining bases through $c$, exactly one through $b$, and any number through $a$. Use the Bloch sphere of the plane $(a,b)$. The coordinate basis and the orthonormal pairs in the bases through $c$ give at most four unoriented unit axes $n_j$. The zones $|w\cdot n_j|\le t$ on the unit sphere have angular widths $2\arcsin t$. If their summed widths are below $\pi$, some unit vector $w$ satisfies $|w\cdot n_j|>t$ for every $j$. This is the spherical zone theorem of Jiang and Polyanskii. We use $t=1/3$ for at most four axes, since $1/3<\sin(\pi/8)$; the latter follows from $14^2>2\cdot9^2$. For at most three axes every $t<1/2$ works. [Jiang and Polyanskii, *Proof of László Fejes Tóth's zone conjecture*](https://arxiv.org/abs/1703.10550)

Flip the sign of $w$ if necessary so its coordinate-axis component $d$ points toward $a$, with $d>t$. On $(a,b)$ set $K=w\cdot\sigma-tI$. Its diagonal entries are $A=d-t>0$ and $B=-d-t<0$ and its determinant is $t^2-1$. All bases through $a$ can select $a$. All bases through $c$ can select a ray in $(a,b)$ with positive expectation because their two expectations are $\pm w\cdot n_j-t$.

Set $T=p_aB+p_bA$. When $T<0$, take $C=A-2T/p_b>A$ and put $K_{cc}=-C$, $K_{bc}=0$. In the sole remaining basis through $b$, select the outcome in $(a,c)$ with coordinate ratio $z=|u_c/u_a|\le1$. Choose $K_{ac}$ of magnitude $(C-A)/2$ and phase making its cross term positive. The expectation divided by $|u_a|^2$ is $(1-z)(A+Cz)\ge0$. The $(b,c)$ compression of $K$ is negative definite and $A>0$, so $K$ has the required signature. The trace of its dual at the marginal is exactly
$$
\operatorname{tr}(HG)
=CT+p_b|K_{ac}|^2+p_c(1-t^2)
= AT-T^2/p_b+p_c(1-t^2).
$$

For types 12 and 33 choose $a,b$ in order $p_a\ge p_b$. Then $T=-2tp_a-(p_a-p_b)(d-t)\le-2tp_a$. Also $p_c\le p_a/2$ by the two-axis bound. With $t=1/3$, $T^2/p_b\ge4t^2p_a=(1-t^2)p_a/2$ and $AT<0$. The trace is strictly negative. This proves the two all-state exclusions, uniformly in all rotations and phases.

### Bounds for type 39

Here let $b$ be the singly repeated axis and order the two doubly repeated axes so $p_a\ge p_c$. If $p_a\ge p_b$, use $t=9/20<1/2$ for the three Bloch axes above. Then $T^2/p_b\ge4t^2p_a>(1-t^2)p_c$, giving a contradiction.

In fact put $r=p_b/p_a$ and assume $1\le r<4/3$. Write $L=-T/p_a=(1+r)t-(r-1)d$. For $t$ sufficiently close to $1/2$ from below, $L>0$ throughout $t\le d\le1$. Viability and the trace formula would require
$$
\frac{p_c}{p_a}\ge \frac{(d+t)[(1+r)t-(r-1)d]}{r(1-t^2)}.
$$
The right side is concave in $d$, so it is bounded below by its smaller endpoint value. As $t\uparrow1/2$, the two endpoint values tend to $4/(3r)$ and $3/r-1$. Both exceed one for $r<4/3$, contradicting $p_c\le p_a$. Thus $p_b\ge(4/3)\max(p_a,p_c)$. Also $p_b\le1/2$: in every basis one may select either $b$ or a ray with squared $b$-component at least $1/2$ (each remaining basis contains a coordinate axis). The form $I-2P_b$ has positive semidefinite compression on all those perpendicular planes and trace pairing $1-2p_b$. Therefore $2/5\le p_b\le1/2$; viability inside this interval is open.

## Replay

Run `python3 -B verify.py` with standard-library Python 3.9 or later. It checks all 68 incidence types against the pinned census, the three degree profiles, the exact census multiplicities, the scalar witness identities and boundary inequalities, and an explicit non-diagonal rational lifting example. The universal geometric steps, including the spherical zone theorem, are analytic and are given above.
