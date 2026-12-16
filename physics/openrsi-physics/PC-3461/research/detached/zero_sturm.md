# A moving-length Jacobi test for the angular derivative

The [one-end derivative test](README.md) has an exact reformulation on
a **single regular profile**, with simple boundary conditions and no
derivatives of a terminal value. It applies to every non-affine order.
At order zero the length functional in the result has a strictly
one-signed density. The [order-zero proof](../../ORDER_ZERO_CONNECTIVITY.md)
settles the one-end criterion by other means. The sufficient integral
inequality developed here remains open.

The point of allowing the length to vary is that a critical angular
constant forces the *ratio* of the slopes to be stationary in a
particular shooting direction. After fixing both slopes in that
direction the interval can change. The extra term is a single square
with an explicitly positive denominator. An endpoint condition is
also essential, since an extremum of the slope ratio can occur at a
regular angular level.

## Criterion

Use the unit volume interval $[0,1]$ for the reference solution,
$\Lambda=-1,c=1$. Put
$$
 R=Q',\quad F=Q(\log G)',\quad H=Q(\log GP)',\quad
 L=P/G,\quad J=K/(GP^2),\quad W=G'''/G,
$$
$$
 S=\frac{GP}{12K}\left[-(\log G)''+(\log G)'(\log P)'\right],
 \qquad \ell(y)=\int_0^1 Q^3 W y\,dx.
$$
For smooth real triples $v=(\alpha,y,z)$, use the
[mode form](../../MODE_INDEX.md) with its usual polarization
$$
 \mathcal A[v]=\int_0^1 Q^2P\left[
 Q(\alpha'-Jy)^2+(4-20G)\alpha^2
 + QJ\{Qy'^2+(4-20G)y^2\}+4z\alpha
 -\frac{Qz'^2+(10-20G-L)z^2}{L}\right]dx .
$$
Define
$$
 \begin{aligned}
 M=\int_0^1\bigg(&-6+\frac1G+\frac8{3L}+\frac2{3J}
  +\frac{F^2}{QP}+\frac{2(F-2H)^2}{3QLJ}
  +144 Q^2PJ S^2\bigg)dx,\\
 \mathcal B[v]&=\mathcal A[v]-\ell(y)^2/M,\qquad
 E=\frac{2(L+G+1-6P)}{3P}.
 \end{aligned}
$$
All quotients extend smoothly at the axes. Writing $m=\int G$, the
three flux integrals give $m<1/3$, $\int L=2(1-m)$, $\int J=2(1-2m)$.
Jensen's inequality gives the useful bound
$$
 M\ge -6+\frac1m+\frac4{3(1-m)}+\frac1{3(1-2m)}
   =\frac{(1-3m)^2(3-4m)}{3m(1-m)(1-2m)}>0.
$$

**Theorem.** The differential of the divided angle at fixed $K$ vanishes
at a non-affine match if and only if there is a nonzero smooth triple
satisfying
$$
 \boxed{\quad \mathcal B(v,\widetilde v)=0
       \ \text{for every smooth triple }\widetilde v,\qquad
 2R(0)^2(2z(0)-\alpha(0))+\frac{3\ell(y)}M E(0)=0.\quad}        \tag{1}
$$
The endpoint condition then holds at $1$ as well. It is imposed
**after** testing against all triples. There is at most one independent
such field. The denominator $M$ and the trace coefficient $E$ are
computed entirely from the profile. No sign assumption on $E$ is used.

### Why this is the angular test

At the two-cap match write $U=\log(G^2P)$ and $h=-\tfrac12\log P$.
The [cap rank equations](../../ADS_ISOLAS.md#1-the-rank-equations)
give the following equivalence. The two-variable angular gradient
vanishes precisely when the variation $\chi=\partial_{h_L}$ at fixed
$U_L,K$ is regular at both ends to first order and preserves the slope
ratio. Indeed when $\theta_\chi=0$, those equations give
$(1/\kappa)_\chi=-(\tan\theta)_{U_L}(2\sqrt3 h_R+4\theta)_\chi$,
where $\kappa$ is the slope ratio and the last factor does not vanish.
By the [first variation](../../ADS_VARIATION.md), $\delta U_L=0$
implies $\delta U_R=0$ at fixed $K$ on a regular field.

Here the cap angle $\theta$ and the divided residual have proportional
differentials at a non-affine match. To see this before restricting to
the incoming shots, take the outgoing cut $r=-32$ in
[the divided shot](../../UNIFORM_SHOT.md#3-the-shooting-function).
Its variables $(G,A,u,v)$ are local coordinates when $K$ is allowed to
vary. Indeed $A=G_s$, $P=rA+u-A^2/G+2G(1-G)$ and the derivative
of $P_s$ with respect to $v$ is $-G$. The energy recovers $K$
from $G,P,G_s,P_s$. The regular outgoing states are a graph
$v=h_R^{\rm cut}u/32$ with $h_R^{\rm cut}$ depending on the first
three coordinates. Here $u\ne0$ by cap regularity and nonzero mode.
The divided angle has nonzero partial derivative in $v$.
The [cap coordinates](../../ADS_SPHERE.md#2-singular-cap-coordinates)
give a second defining submersion for that graph, namely the singular
angle. Their differentials therefore differ by a nonzero factor, also
after pullback. The two directions in the README span the plane of
constant $K$. This reasoning does not assume regularity of the
incoming intersection.

Choose the dilation of each shot to normalize its left slope to
the reference value. This preserves the dimensionless data and the
slope ratio. Preserving the ratio then fixes both slopes. After putting the **reference** interval at length one
let $\lambda$ denote its length variation, with left endpoint held
at zero. A nonzero regular field fixing both slopes, $K$ and $U_L$
has to be a nonzero multiple of $\chi$ by uniqueness at the left
cap. We now derive (1) for exactly these fields.

## Removing the changing total integrals

Use the cumulative system of
[the slope calculation](../../SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities).
Let $dx/dt=Q$, dots denote $t$ derivatives and $i=-1,0,1,2$. Write
$$
 C=(-4Q,6QG,QL,QJ),\quad c_i=(\log|C_i|)^{\displaystyle\cdot},
 \quad n=(-6,3,2,1),\quad \sigma=2n/3 .
$$
The symmetric matrix $N$ with diagonal $(1/2,4/3,-2,-2)$, both
adjacent diagonals equal to one and all other entries zero satisfies
$\dot c=NC$, $Nn=0$, $n\cdot c=0$. Initially allow $K$ to vary.
Since the slopes stay fixed, integration of the fluxes gives
$$
 \delta\int_{-\infty}^\infty C_i\,dt=\lambda\sigma_i.
$$
For instance $\int 6G\,dx=2\,\mathrm{length}-k_L-k_R$.
Use the **corrected** primitives at fixed $t$
$$
 C_i Z_i=\delta\int_{-\infty}^t C_i\,dt-\lambda\sigma_i x,
 \qquad w_i=C_i\dot Z_i,\qquad p_i=\sum_{j=i}^2 w_j.
$$
Both endpoint constants cancel. The $Z_i$ are smooth through each end
and $w_i=O(Q^2)$. Indeed the logarithmic term of $t$ at a simple cap
is unchanged because the slope is fixed. The inward distance variation
at fixed $t$ is thus a smooth multiple of the distance. This also
works at the right end upon subtracting the change of total length.

Set $h_i=\sigma_i Q/C_i$. Logarithmic variation gives
$$
 D_i=\delta\log|C_i|=\dot Z_i+c_i Z_i+\lambda h_i,
 \qquad \dot D=N(C_i Z_i)_i.
$$
Consequently
$$
 \dot w_i=C_i\sum_j N_{ij}C_j(Z_j-Z_i)+\lambda\sigma_i Q(c_i-R).
$$
The sum of the right sides is zero, so $p_{-1}=0$ and we take $p_3=0$.
With $p_0=4u$, $p_1=A$, $p_2=-B$ this gives
$$
 \begin{aligned}
 Z_0-Z_{-1}&=u'/(6QG),\\
 Z_0-Z_1&=A'/(6QP)-\lambda b_1,& b_1&=-F/(3QP),\\
 Z_2-Z_1&=B'/(QLJ)-\lambda b_2,& b_2&=-2(F-2H)/(3QLJ).
 \end{aligned}                                                    \tag{2}
$$
In fact $c-R=(0,F,H-2F,F-2H)$, so the three tail source sums
divided by $Q$ are $0,-2F,2(F-2H)/3$. This is where changing
the length first enters.

Conversely, after differentiating (2) with
$\dot Z_i=(p_i-p_{i+1})/C_i$, recover the smooth $Z_i$ by integration,
choosing constants to match (2) at one point. Their common additive
constant is a change of time origin. With
$\delta x=QZ_{-1}+\lambda x$ the equations reconstruct the variation
with both slopes fixed and length change $\lambda$. In detail
$\delta\dot x=QD_{-1}$ and $\ddot D=N(C_iD_i)_i$ follow directly,
so the logarithmic fluxes and the constant $n\cdot D=\delta\log K$
are recovered. The linearized energy holds since its derivative is
zero and its limiting value at a regular cap vanishes, as in the
[fixed-length inverse](../../MODE_INDEX.md#reversibility-of-the-primitive-system).
The reconstructed $x$ has the required endpoint limits, and
$\delta c_{-1}=\delta Q_x$ at fixed $t$ tends to zero at both ends.
Thus the moving endpoint introduces no extra solution.

## The rank-one term

Direct differentiation gives
$$
 b_1'=4JS,\qquad b_2'=24GS,\qquad S'=-GPW/(12K).
$$
These use $2(\log G)''+(\log P)''=
-[(\log G)'^2+(\log G)'(\log P)'+(\log P)'^2]$.
Differentiate (2) and integrate against test functions. The first
row is unchanged from the fixed-length system. In the other two
rows the new linear functional added to the left hand side of the
polarized slope form is
$\lambda\int(b_1'\widetilde A+b_2'\widetilde B)dx$.
Under the same substitution as in [the mode form](../../MODE_INDEX.md)
$$
 A=6Q^2P\alpha,\qquad B=Q^2LJ\beta,\qquad u=3Q^2Gz,
$$
this adds $8\lambda\int S D(\alpha+\beta)dx$ to the quadratic
functional in its equation (3), with $D=Q^2PJ$.
The factor is $2\cdot24/6$ because the slope form is divided by
six and the linear term is not polarized.

Replace $-D(\alpha+\beta)^2+8\lambda SD(\alpha+\beta)$ by
$$
  \xi'^2/D+2\xi'(\alpha+\beta-4\lambda S)+16\lambda^2DS^2,
  \qquad \xi=QD y.
$$
To justify the replacement, start with the original stationary
functional in $\alpha,\beta,z$. Its constant $\beta$ test gives
$\int D(\alpha+\beta-4\lambda S)=0$, so one can set
$\xi'=-D(\alpha+\beta-4\lambda S)$ with $\xi$ vanishing cubically
at both ends. The $\beta$ equation now gives $\beta'=6Gy$.
For the reverse direction, integrate the $\xi'\beta$ term by
parts and eliminate $\beta'$ by stationarity. This permits every
smooth derivative. The reduced $y$ equation then says that
$4\lambda S-\alpha-Qy'-(3R-H)y$ has derivative $6Gy$.
Choose this expression as $\beta$, thereby fixing its additive
constant and recovering the exact $\xi'$ equation. Integrating the new $\xi'$ term
by parts gives $8\lambda\int S'\xi=-(2/3)\lambda\ell(y)$.
Thus the triple satisfies
$$
 \mathcal A(v,\widetilde v)=\frac{\lambda}3\ell(\widetilde y).
                                                                    \tag{3}
$$

Finally integrate $\delta\log K=\sum_i n_i D_i$ over $dx$ on the
reference interval.
Integrating each $\dot Z_i$ by parts replaces $c_i$ by $c_i-R$.
Substitute (2) to obtain
$$
 \delta\log K=\int\left[
 -\tfrac32(b_1 A'+b_2 B')
 +\lambda\left(-6+1/G+8/(3L)+2/(3J)+F^2/(QP)
 +2(F-2H)^2/(3QLJ)\right)\right]dx.
$$
The first term integrates to $36\int SD(\alpha+\beta)$.
Since $D(\alpha+\beta)=4\lambda DS-\xi'$, this proves
$$
                 \delta\log K=\lambda M-3\ell(y).                 \tag{4}
$$
At fixed $K$ substitute $\lambda=3\ell(y)/M$ into (3).
This gives precisely the radical of $\mathcal B$.

At either endpoint the trace of $D_i$ is $R Z_i+\lambda h_i$.
Compute $\delta U=3(D_0-D_{-1})+(D_1-D_{-1})$ there using (2)
and $R(\log G)'=2G-2+L$. It is
$2R^2(2z-\alpha)+\lambda E$, proving (1). A zero triple under
(4) at fixed $K$ has $\lambda=0$, then $\beta=0$, and reconstructs
only the time-origin freedom.

## What this excludes and what still needs proof

At order zero choose $W>0$. By (4), a field with zero length
variation and nonzero $y$ must change sign in $y$. Otherwise its
length response has the sign of its weighted mean. If the radical
of $\mathcal B$ is zero, or one-dimensional with a nonzero trace in
(1), the angular derivative test succeeds. The converse is exact,
including at singular matches. A radical of dimension at least two
would force a failed derivative test.

A useful version for estimates uses the codimension-one space
$\ell(y)=0$. Suppose the restriction of $\mathcal A$ to this space
has trivial radical. Any nonzero solution of (1) then has
$\ell(y)\ne0$. Normalize $\ell(y)=1$. There can be at most one
triple $v$ orthogonal under $\mathcal A$ to this space with that
normalization. Failure requires **both**
$\mathcal A[v]=1/M$ and $2R(0)^2(2z(0)-\alpha(0))=-3E(0)/M$.
Conversely these equalities on that normalized triple imply (1).
In fact the normalized triple exists whenever the restricted radical
is trivial. At fixed left slope, allow all three initial parameters
including $K$ to vary. Impose only the two linear conditions of
outgoing regularity and stationary slope ratio. A nonzero field
exists by dimension. Equations (2)–(3) recover a nonzero triple
orthogonal to the restricted space. A zero triple in (3) would
force $\lambda=0$ since $W$ is nonzero. If $\ell(y)=0$ the
restricted-radical hypothesis would give the same contradiction.
Rescale to get $\ell(y)=1$.

## A sufficient inequality requiring no Jacobi solution

The restricted-radical hypothesis holds, for example, throughout
the warp window $1/5\le G\le8/35$. More generally use the two
strict bracket bounds of [the warp-factor test](../../ORDER_ZERO_WINDOW.md#2-a-sufficient-test-for-the-fixed-slope-problem)
for some constant $r$. They give
$\mathcal A(\alpha,y,r\alpha)>0$ for each nonzero pair
$(\alpha,y)$ with $\ell(y)=0$. The $z$ form is strictly negative.
For a restricted radical element, replacing its $z$ by $r\alpha$
would therefore give a nonpositive value, since both the original
element and the change are in the restricted space. This proves
the claim. No smallness of the length derivative was assumed.

Write $v_*$ for the normalized triple just proved to exist, and
$\rho=\mathcal A[v_*]$. For arbitrary smooth trial functions
$(a,b,c)$ with $\ell(b)\ne0$, define
$$
 \begin{aligned}
 c_0&=1-G+L/4+3J/2,\\
 T_z c&=-Q c''-(3R+F)c'+(10-20G-L)c .
 \end{aligned}
$$
Then **the angular derivative succeeds** if even one trial satisfies
$$
 \mathcal A[a,b,c]+\int_0^1 Q^2G\frac{(2La-T_z c)^2}{c_0}\,dx
          <\frac{\ell(b)^2}{M}.                                  \tag{5}
$$
Indeed choose $\widehat z=\ell(b)z_*+r(a-\ell(b)\alpha_*)$. Subtract $\ell(b)v_*$ from
$(a,b,\widehat z)$. The cross term vanishes and the difference has
nonnegative form by the strict bracket test. It follows that
$\rho\ell(b)^2\le\mathcal A[a,b,\widehat z]$.
For any $\widehat z$, the expansion at $c$ and
[scalar coercivity](../../SLOPE_INDEX.md#2-a-positive-lower-bound-for-the-scalar-equation)
under $u=3Q^2Gz$ bound $\mathcal A[a,b,\widehat z]$ by the left side
of (5), by completing the square in $\widehat z-c$. Hence (5) gives
$\rho<1/M$, contradicting the first scalar equality required
by (1). At signed order zero $b=1$ is always admissible as a
trial since $W$ has fixed nonzero sign. A natural reference is
$$
      a(x)=\tfrac67(x-1/2),\qquad b(x)=1,\qquad c(x)=a(x)/2.
$$
At the homogeneous order-zero seed these three functions solve
all three stationary mode equations and make the left side of
(5) zero. The seed itself has $W=0$ and does not pass the strict
test. The replay checks this calibration.

The restricted argument and (5) are sufficient tests.
I have no proof of the bracket bounds or of (5) over the full
order-zero region. In particular (5) alone cannot distinguish a
stationary ratio at fixed $K$ from simultaneous stationarity of
both angular derivatives. The endpoint trace in (1) addresses
this distinction.

[The replay](zero_sturm.py) checks the new local identities over
the rationals, including the length source, completed square,
coefficient of the angular variation, lower bound factorization
and endpoint trace. Run from the project root with SymPy installed.

```sh
python3 -B research/detached/zero_sturm.py
```

The analytic arguments here are outside Lean.
