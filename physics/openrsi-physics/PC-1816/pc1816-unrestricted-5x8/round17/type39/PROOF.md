# No viable marginal for shared-ray type 39

**Theorem.** Every complex qutrit realization of Alice type 39 at $6\times7$ has an empty viable-marginal region. For every shared state and every finite collection of Bob POVMs, some word survives all Bob settings. This extends the exclusion at maximal entanglement to every state for this type, whose archived projective skeleton multiplicity is 141,107. Round 16 already excluded type 39 at maximal entanglement. [Round 16 results](../../round16/planes/PROOF.md) · [Census](../../round12/shared_ray_exclusions/aa_sharing_census_r11.json)

## Reduction to two rotations in each plane

Use the distinguished Alice basis $(a,b,c)$. Apart from this basis, there are two bases through $a$, one through $b$, and two through $c$. In each such basis the other two outcomes form a qubit basis of the perpendicular plane. Round 16 proved that any viable marginal must be full rank, diagonal in $(a,b,c)$, and satisfy $p_b\ge(4/3)\max(p_a,p_c)$. Relabel $a,c$ to arrange $p_a\ge p_c$ and put $x=p_a/p_b$, $y=p_c/p_b$. Thus $0<y\le x\le 3/4$.

We use the word obstruction from Round 16. If a Hermitian $K$ has one positive and two negative eigenvalues and every Alice basis offers at least one ray $u$ with $u^*Ku\ge0$, viability implies $\operatorname{tr}(-\operatorname{adj}K\,G)\ge0$. Indeed, the determinant of the compression of $-\operatorname{adj}K$ to $u^\perp$ is $(\det K)u^*Ku$ for unit $u$. The compression has a positive eigenvalue by interlacing and consequently is positive semidefinite. Summing its pairings with a positive decomposition of $G$ for the chosen word proves the claim. [Word decomposition and singular-marginal argument](../../round16/planes/PROOF.md)

## A population bound uniform in the angles

Take $K_{bb}=1$, $K_{aa}=K_{cc}=-2$, $K_{ac}=0$ and $|K_{ba}|=|K_{bc}|=3/(2\sqrt2)$. Its $(a,c)$ block is negative definite and its $bb$ entry is positive, giving the required signature. The central basis and the basis through $b$ can select $b$. The phases of the two couplings may be chosen independently for the two pairs of rotating bases.

In one of the two planes containing $b$, orient the Bloch $z$ axis toward $b$. For either rotating basis let $s\ge0$ be its absolute $z$ component on the Bloch sphere, and let $\phi$ be the azimuth of that representative. For a coupling phase $\theta$, one of the two outcomes has nonnegative expectation precisely when
$$
\left|s+\sqrt{(1-s^2)/2}\cos(\theta-\phi)\right|\ge 1/3.
$$
This follows by writing the two expectations as the half-trace plus or minus the Bloch dot product. If $s\ge1/3$, a matching semicircle of phases suffices. If $s<1/3$, write $h=1/3$, $B=\sqrt{(1-s^2)/2}$. The numbers $(h-s)/B$ and $(h+s)/B$ are nonnegative and their squared sum is at most one because $B^2-2(h^2+s^2)=(5/2)(1/9-s^2)$. The open set of failing azimuths has length $2[\arcsin((h-s)/B)+\arcsin((h+s)/B)]\le\pi$. Two such open bad sets, each of length at most $\pi$, cannot cover the circle. A cover would require zero overlap in length, hence disjointness by openness, contradicting connectedness. Choose an admissible phase in each plane. The diagonal cofactors now give
$$
0\le -4p_b+(2+9/8)(p_a+p_c),\qquad
p_b\le25/57,\qquad x+y\ge32/25.
$$

## A local inequality from tilted Bloch directions

For the two rotating qubit bases in the $(a,b)$ plane, orient the $z$ axis toward $a$. Given a unit Bloch direction $w$, put $d=w_z>0$. Suppose all three absolute dot products with the coordinate axis and the two rotating axes exceed $t>0$. Round 16's separator for the bases through $c$ gives the following necessary condition whenever $L=(1+r)t-(r-1)d>0$, with $r=p_b/p_a$.
$$
\frac{p_c}{p_a}\ \ge\ \frac{(d+t)L}{r(1-t^2)}. \tag{1}
$$
For completeness, use the block $w\cdot\sigma-tI$ on $(a,b)$ and set $A=d-t$, $T=-p_a L$. Put $K_{cc}=-C$ with $C=A-2T/p_b$, $K_{bc}=0$, $|K_{ac}|=(C-A)/2$. Bases containing $a$ select $a$. Each basis through $c$ offers a positive outcome by its Bloch dot product. In the sole other basis through $b$ select a ray with $z=|u_c/u_a|\le1$ and choose the coupling phase making its expectation $|u_a|^2(1-z)(A+Cz)\ge0$. The negative $(b,c)$ block and $A>0$ give the signature. The trace against $-\operatorname{adj}K$ is $AT-T^2/p_b+p_c(1-t^2)$. Its necessary nonnegativity simplifies to (1).

Two applications of (1) will be used.

1. **The relative populations.** Since $x\ge(x+y)/2\ge16/25$, one has $4/3\le r\le25/16<5/3$. For each $t<1/2$ sufficiently near $1/2$, three Bloch axes admit a $w$ with all three absolute dot products above $t$. Each bad spherical zone has width $2\arcsin t$ and the sum of widths is less than $\pi$. Orient $w$ so $t<d\le1$. Then $L>0$ uniformly since its lower bound $(1+r)t-(r-1)$ tends to $(3-r)/2>0$. The right side of (1) is concave in $d$ on $[t,1]$. Its two endpoint values tend to $4/(3r)$ and $3/r-1$ as $t\uparrow1/2$. In this range $r\le5/3$, the former is smaller. Thus $y\ge4x^2/3$. This is the same zone estimate used in Round 16, retaining its dependence on the weight ratio. [Spherical zone theorem](https://arxiv.org/abs/1703.10550)
2. **The actual tilt of the rotations.** Let $u$ be the smaller of the absolute $z$ components of the two rotating axes. Distinctness of the bases gives $u<1$. Rotate the horizontal coordinates and orient the minimizing axis so it is $(\sqrt{1-u^2},0,u)$. Put $d=\sqrt{(1-u)/(3-u)}$ and $X=d\sqrt{(1+u)/(1-u)}$. All eight directions $(\pm X,\pm d,\pm d)$ are unit vectors. Each has absolute dot product with the minimizing axis at least $X\sqrt{1-u^2}-du=d$. Choosing signs agreeing with the components of the *other* rotating axis gives an absolute dot product of at least $d$, using $X\ge d$ and its $\ell^1$ norm at least one. A common sign flip gives $w_z=d$ while preserving both absolute dot products. Now let $t\uparrow d$ in (1) for this fixed choice of $w$. Here $L\to2d>0$, and $4d^2/(1-d^2)=2(1-u)$. Consequently $p_b p_c\ge2(1-u)p_a^2$. Applying the same argument with $a,c$ exchanged, and writing $v$ for the corresponding tilt in the $(c,b)$ plane, gives $p_b p_a\ge2(1-v)p_c^2$. This second application needs only $L>0$ near $t=d$.

## A diagonal separator closes the remaining interval

Take $K_{bb}=1$, $K_{aa}=-(1+u)/(1-u)$, $K_{cc}=-(1+v)/(1-v)$ with zero off-diagonal entries. This $K$ has signature $(+,-,-)$. In each $(a,b)$ rotating qubit basis, a ray has squared $b$ component at least $(1+u)/2$ and therefore nonnegative $K$-expectation. The analogous statement holds in $(c,b)$, and the other bases can select $b$. Taking the trace bound and dividing by $p_b|K_{aa}K_{cc}|$ yields
$$
1\le x\frac{1-u}{1+u}+y\frac{1-v}{1+v}.
$$

The population inequalities force $y\ge3/5$. Otherwise $x\ge32/25-y>17/25$ would imply $y\ge4x^2/3>3/5$. Also $x/y\le\sqrt{3/(4y)}\le\sqrt{5/4}<9/8$. The tilt inequalities from (1) now bound the right side by
$$
\frac{xy}{4x^2-y}+\frac{xy}{4y^2-x}
\le \frac{x}{4x-1}+
       \frac{(9/8)y}{4y-9/8}
\le \frac37+\frac9{17}=\frac{114}{119}<1.
$$
Here $4x-y/x\ge4x-1>0$ and $4y-x/y\ge4y-9/8>0$. Each last bounding fraction is decreasing in its positive denominator range. This contradiction excludes every putatively viable marginal, including the endpoints of the previous closed interval.

## Replay

Run `python3 -B verify.py` in this directory. It verifies the incidence profile against the pinned census, the scalar identities and rational thresholds for the analytic proof, and tests the separator and complex phases on exact rational examples. The proof above supplies the geometric universal statements.
