# Eliminating the fifth measurement from the two strip-width bounds

Let the Alice marginal in the repeated-ray frame be proportional to
$G=\operatorname{diag}(x,y,1)$ with $x,y>0$. Write $L_u,L_v$ for the sums
of the strip half-widths in $(u,w)$ and $(v,w)$. An upper bound on either
sum can be used in its place. Put
$$
 A=(y/x)^2 L_u^2,\qquad B=(x/y)^2 L_v^2.
$$
For a refined fifth ray $f$ put $(U,V,W)=(|f_u|^2,|f_v|^2,|f_w|^2)$.
The planar negative-disk radius bound in each plane requires
$$
 U(W+yV)\le A V^2,\qquad V(W+xU)\le B U^2 \qquad (U,V>0).
$$
This follows by completing the square in the planar separator, whose
negative disk in the first plane has radius $(x/y)\sqrt{U(W+yV)}/V$.
Both bounds hold for the same fifth ray. [Planar disk argument](../../round23/planar/PROOF.md)

**Exact width criterion.** A finite fifth POVM with all $U,V>0$ can
satisfy both displayed inequalities at every ray if and only if $A>y$,
$B>x$, and both inequalities below hold, including equality:
$$
\begin{aligned}
 B(A-y)^3+y(A-y)&\ge A+x(A-y)^2,\\
 A(B-x)^3+x(B-x)&\ge B+y(B-x)^2 .
\end{aligned}
$$
These conditions characterize feasibility of the two width inequalities.
The full problem also requires positive word decompositions. The coordinate
argument below shows why every ray of an actually viable fifth POVM must
have $U,V>0$.

## The upper boundary of the convex hull

Give an outcome of weight $p$ probability mass $pV$ and set
$d=U/V$, $h=W/V$. Completeness of the POVM gives probability one and
mean $(d,h)=(1,1)$. The allowed points satisfy
$$
 x/B\le d\le A/y,\qquad
 0\le h\le H(d)=\min(A/d-y,\,Bd^2-xd).
$$
If either width vanishes the necessary inequalities already fail. For
positive widths, the feasible interval must contain 1 strictly in its
interior. Otherwise all mass lies at a zero-height endpoint, or the mean
$d=1$ is impossible. Thus $A>y$ and $B>x$.

On this interval the quadratic increases, the reciprocal decreases, and
both are convex. Write $d_0$ for their unique intersection. The upper
boundary of the convex hull consists of the chords from the two zero-height
endpoints to $(d_0,H(d_0))$. Each chord bounds the corresponding convex
branch from above and is attainable by a mixture of its two endpoints.
The maximum possible mean height at mean $d=1$ is consequently
$$
 \min\big((B-x)d_0,\ (A-y)/d_0\big).
$$
It reaches 1 precisely when $1/(B-x)\le d_0\le A-y$. The crossing
polynomial is $P(d)=Bd^3-xd^2+yd-A$. On the allowed interval its sign
is negative below $d_0$ and positive above it. This remains true on
$0<d<x/B$, since $Bd^2-xd<0<A/d-y$, and on $d>A/y$ by the opposite
signs. Consequently the two root bounds are exactly the two cubics in
the criterion.

For the converse, choose a mixture of the endpoints of the chord containing
$d=1$ and scale its two heights by a common factor to give mean height 1.
For each resulting point $(d,h)$ of mass $m$, take the three unnormalized
vectors $D^k(\sqrt d,1,\sqrt h)$, $k=0,1,2$, each with effect weight
$m/3$, where $D=\operatorname{diag}(1,\omega,\omega^2)$ and
$\omega^3=1$, $\omega\ne1$. The three outer products average to
$\operatorname{diag}(d,1,h)$. Summing the at most six effects gives $I$,
and each ray satisfies the homogeneous width inequalities. [Exact identities and examples](verify.py)

For example, $x=1/2$, $y=1/4$, $A=13/2$, $B=1$ give $d_0=2$. A single
flat-modulus profile $(d,h)=(1,1)$ fails the quadratic bound. The profiles
$(1/2,0)$ and $(2,3)$ with respective masses $2/3,1/3$ attain exactly
$(1,1)$ in mean. In the other direction, take $x=2/3$, $y=1/3$ and
$L_u=L_v=5/4$ (two slopes $1/2$ in each plane). The product
$L_u L_v$ exceeds $1+\sqrt{xy}$, yet the width criterion excludes this
choice.

## Coordinate outcomes for unequal populations

Rank-deficient marginals fail the positive word decompositions. Relabel
the two anchors so $x\ge y$. The coherence theorem of Round 26 rules out
$x\ge5/6$ for every diagonal marginal. [Coherence bound](../../round26/eight/PROOF.md)

If $U=0$ and $V,W>0$, the anchor-exchanged planar separator has a
nonconstant linear condition in its complex parameter. Two strips of
finite widths cannot cover its entire negative half-plane. If $f=u$ or
$f=v$, a planar separator with diagonal $(-1,0)$ in the plane of that
anchor and $w$ has negative trace on $G$ and vanishes on that anchor's
perpendicular after compression. Give its off-diagonal a sufficiently
large modulus and a phase with nonzero projection onto every
noncoordinate companion direction to admit selections in all four old
slots. The same arguments with $u,v$ exchanged cover $V=0$ and $U>0$.
[Single-ray planar tests](../../round26/eight/PROOF.md)

It remains to rule out $f=w$. Let $s,t$ denote the larger amplitude slopes
in $(u,w)$ and $(v,w)$. The four old slots can select the companions
nearer to $w$. Their perpendiculars and $w^\perp$ have positive
semidefinite compression under $H=\operatorname{diag}(s^2,t^2,-1)$.
A necessary condition at this ray is therefore $xs^2+yt^2\ge1$.
The one-plane tilt tests also require
$$
 4x^2s^2\le y(1+s^2),\qquad 4y^2t^2\le x(1+t^2).
$$
They follow from the planar trace applied to all fifth rays, including
the other outcomes of the POVM. [Tilt inequalities](../../round23/planar/PROOF.md)

For $x<1/2$, even $s=t=1$ makes the trace negative. For $x=1/2$ equality
also requires $y=1/2$ and $s=t=1$. The equatorial-kernel argument of
Round 26 eliminates this equality: its selected kernel projectors within
one plane can all be oriented with off-diagonals in the same open
half-plane, whereas $G$ is diagonal. [Equality case](../../round26/eight/PROOF.md)

For $1/2<x<5/6$ put $z=\sqrt{x/2}$, so $1/2<z<2/3$ and $z<x$. Since
$4x^2-y>0$, the bound on $xs^2$ is $xy/(4x^2-y)$. For $0<y\le z$,
adding $y$ gives an increasing upper bound on $xs^2+yt^2$. For
$z\le y\le x$, adding $xy/(4y^2-x)$ gives a convex upper bound. The
second derivatives of the two rational terms with respect to $y$ are
$8x^3/(4x^2-y)^3$ and $8xy(4y^2+3x)/(4y^2-x)^3$, respectively. The
largest upper bound occurs at $y=x$ or $y=z$. At $y=x$ it is
$2x/(4x-1)<1$. At $y=z$ it is $z+2z^2/(16z^3-1)<1$ because
$$
 (1-z)(16z^3-1)-2z^2=(2z-1)(1+z+4z^2-8z^3)>0.
$$
Indeed $4z^2(2z-1)<16/27$. This contradicts $xs^2+yt^2\ge1$ throughout
the unequal-population region.

## Linear upper bounds with anchor coherence

More generally suppose $w$ is an eigenray of the marginal. Rephase one
anchor and rescale so $G_{ww}=1$, $G_{uu}=x$, $G_{vv}=y$ and
$G_{uv}=e\sqrt{xy}\ge0$, with $0\le e<1$. Write $a=y(1-e^2)$,
$b=x(1-e^2)$, $p=(Gf)_u$, $q=(Gf)_v$. The planar determinant inequality
at the same fifth ray gives
$$
 |p|^2(W+aV)\le L_u^2 a^2V^2,\qquad
 |q|^2(W+bU)\le L_v^2 b^2U^2 .
$$
Indeed the first planar form has trace $-x$, the $(u,w)$ determinant
of $G$ is $x$, and $\det G=x a$. The negative disk in its complex coupling
has radius $|p|\sqrt{W+aV}/(aV)$. Exchange $u,v$ for the second disk.
The formula only uses upper bounds on the radius of a disk covered by the
respective two strips.

The coordinate outcome arguments continue to apply. For $U=0$ and $V,W>0$
the exchanged planar inequality has a nonzero linear term since
$q=y f_v$. At $f=u$ the anchor separator still has trace $-x$ since
$G_{uw}=0$. The tilt bounds hold since the planar trace picks up a
nonnegative term from the other anchor column. At $f=w$ the diagonal trace
and the equatorial-kernel argument use the same $x,y$ and $G_{uw}=0$. Thus
all actual rays have $U,V>0$.

Here is a scalar test with one rational parameter $h>0$. Write the first
bound as $X_u=L_u^2aV-|p|^2\ge W|p|^2/(aV)$, and define $X_v$ by
exchange. The physical sum over fifth effects, with their given weights,
satisfies
$$
 C=\sum X_u/x=(1-e^2)(y/x)L_u^2-x-e^2y,\qquad
 D=\sum X_v/y=(1-e^2)(x/y)L_v^2-y-e^2x.
$$
In this notation $C,D\ge0$. Put $t=\sqrt{xU/(yV)}$. In
$h^4X_u/x+X_v/y$ the coefficient bounding $W$ from below is at least
$[h^4(t-e)^2+(1/t-e)^2]/(1-e^2)$ by the reverse triangle inequality.
Cauchy–Schwarz and $h^2t+1/t\ge2h$ give
$$
 2(1-e^2)(h^4 C+D)\ \ge\ \max(0,\,2h-e(h^2+1))^2
$$
after summing. In particular, when $x=y=2/5$ and $L_u=L_v=1$, taking
$h=1$ rules out relative coherence $e=1/3$.

For a sharper test define
$$
 S=xU+yV,\quad T=xU/S,\quad P=\sqrt{xy}\,\Re(\bar f_u f_v)/S,
 \quad Z=W/[(1-e^2)S].
$$
Give each fifth ray mass proportional to its weight times $S$. The finite
averages obey
$$
 \mathbb E T=x/(x+y),\qquad \mathbb E P=0,\qquad
 \mathbb E Z=1/[(1-e^2)(x+y)],\qquad |P|\le1/2 .
$$
The zero mean uses completeness on the $uv$ off-diagonal. Let
$K=(1-e^2)L_u^2/x$, $L=(1-e^2)L_v^2/y$. The two disk bounds are
$$
 Z\le f(T,P)=\frac{K(1-T)^2}{T+e^2(1-T)+2eP}-(1-T),\qquad
 Z\le g(T,P)=\frac{L T^2}{1-T+e^2T+2eP}-T .
$$
When an original denominator vanishes at the ray, only that inequality is
dropped.

Select a split point $z(P)$ affine in $P$, taking interior values $z_-$
and $z_+$ at $P=-1/2,+1/2$. Require both displayed denominators evaluated
at the split to be positive at both endpoints. They are then positive
at the split for every $P$. On $T\ge z(P)$, use $f$. Its denominator
increases with $T$ and its numerator factor $(1-T)$ decreases. Feasibility
requires $T\le T_u=(K-e^2-2eP)/(K+1-e^2)$, after dividing the original
inequality by $1-T>0$. The function $f$ is convex in $T$, being a
quadratic-over-positive-affine function plus a linear term, and $f(T_u,P)=0$.
The chord from the split to that endpoint gives
$$
 Z\le f(z,P)-s_u(P)(T-z),\qquad
 s_u(P)=\frac{(K+1-e^2)(1-z)}{z+e^2(1-z)+2eP}.
$$
This formula holds by continuity if $T_u=z$. If $T_u<z$ that branch of
the feasible domain is empty. On $T\le z(P)$ the symmetric argument gives
$Z\le g(z,P)-s_v(P)(z-T)$, where
$s_v(P)=(L+1-e^2)z/[1-z+e^2z+2eP]$. Both are linear-fractional
functions of $P$ with positive denominator, hence their minima $s_u,s_v$
occur at one of the two endpoints.

For any $-s_u\le k\le s_v$,
$$
 Z\le\max(f(z(P),P),g(z(P),P))+k(T-z(P)).
$$
The maximum is convex in $P$ by the same quadratic-over-affine property.
Its two endpoint values $H_-,H_+$ give a linear upper bound for every
$P$. Write $\bar z=(z_-+z_+)/2$, $m=x/(x+y)$. Taking the expectation and
minimizing over $k$ now gives the necessary inequality
$$
 \frac{1}{(1-e^2)(x+y)}\ \le\
 \frac{H_-+H_+}{2}-s_u\max(m-\bar z,0)-s_v\max(\bar z-m,0).
$$
The checker takes rational lower bounds on the two slopes and rational
upper bounds on the endpoint heights over a closed population and
coherence cell. Every split in the proof is checked using exact arithmetic;
integer bisection proposes split points on the grid of denominator 4096. For example,
at $(x,y,e,L_u,L_v)=(11/20,1/2,1/5,208/125,47/50)$ the rational split
$(2371/4096,1269/2048)$ gives a strict exclusion. [Interval tests](coherent.py)
