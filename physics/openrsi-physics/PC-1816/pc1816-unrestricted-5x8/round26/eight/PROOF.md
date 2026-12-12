# Every marginal axisymmetric about the common perpendicular is excluded

Let the first four qutrit bases be two through each of the perpendicular rays
$u,v$. Put $w\perp u,v$. Their companion bases can have arbitrary tilts and
azimuths. For every finite fifth Alice POVM and every finite number of Bob
POVMs, no marginal proportional to $\operatorname{diag}(x,x,1)$ in $(u,v,w)$
can exclude every word, for any $x\ge0$. A marginal with $g_w=0$ is singular
and also excluded. A second result applies to a general marginal. If
$g_u\ge g_v$ and $g_u\ge5g_w/6$, viability requires
$|G_{uw}|>g_u/10000$. The statement is symmetric under exchanging $u,v$.

## The fifth measurement

Write a rank-one refinement of the fifth POVM as $\{p_j f_jf_j^*\}$ with
unit $f_j$, $p_j>0$ and $\sum_j p_j f_jf_j^*=I$. A strategy excluding every
original word would exclude every refined word, since positive summands
annihilating an effect are supported perpendicular to all its eigenvectors
of positive eigenvalue. Each word needs a positive decomposition of the same
$G$. The singular-marginal proof carries over, since the weighted transformed
fifth rays sum to $G$ on its support. [Word decomposition and rank argument](../../round16/planes/PROOF.md)

Suppose $H$ has one negative eigenvalue, is nonnegative on the perpendiculars
of four selected old outcomes and $T=\operatorname{tr}(GH)<0$. At each fifth
ray $f$, viability implies
$$
 f^*[GHGHG+\sigma_2(GH)G]f\le0. \tag{1}
$$
Here $\sigma_2$ is the second elementary symmetric function. This follows
by conjugating the word decomposition by $G^{-1/2}$ and taking the determinant
of the compression of $G^{1/2}HG^{1/2}-TI$ to $(G^{1/2}f)^\perp$.
Consequently the trace of the bracket must be nonpositive, by summing with
weights $p_j$. Both the per-ray and trace conditions use only completeness
of the fifth POVM. [Compression proof](../../round22/endpoint/PROOF.md)

## Two oriented arcs from a companion pair

In the $(u,w)$ plane, write each orthogonal pair, up to normalization, as
$(1,r e^{i\phi})$ and $(r,-e^{i\phi})$, $0\le r\le1$. Sort the two slopes
as $r\le s$. Select $u$ from both bases through $u$. On $(u,w)$ let
$$
 H=\begin{pmatrix}-1&\zeta\\\bar\zeta&b\end{pmatrix},\qquad b\ge0,
$$
extending by zero on $v$. The compression to the perpendicular of one
member of a companion pair is nonnegative if
$$
 \Re(\zeta e^{i\phi})\le(b-r^2)/(2r)
 \quad\text{or}\quad
 \Re(\zeta e^{i\phi})\ge(1-br^2)/(2r).
$$
At $r=0$ a choice always exists. For $b=0$ and $|\zeta|=\sqrt P$ the two
arcs of allowed phases have half-angles
$L_r=\arccos(r/(2\sqrt P))$ and $D_r=\arccos(1/(2r\sqrt P))$ when
their arguments are at most one. The directions of the two centers are
opposite. If $2L_r+L_s+D_s\ge\pi$, either the two first arcs intersect
or the first arc at $r$ intersects the opposite arc at $s$. Indeed the two
center distances sum to $\pi$. For $4P\ge1$ and $4Ps^2\ge1$ the condition is
equivalent to
$$
 2r^2+1-4P\le\sqrt{(4P-s^2)(4P-1/s^2)}. \tag{2}
$$
This uses the cosine of $2L_r$ and that of $\pi-L_s-D_s$ on $[0,\pi]$.
The right side increases with $s\le1$.

For an axisymmetric marginal, the planar trace version of (1) requires
$$
 (x-b)(x^2-b)\le x^2(b+|\zeta|^2)\qquad (x>b).
 \tag{3}
$$
Thus (2) excludes when $P<x$. Another always-admissible choice is $b=rs$
and $\zeta=-(s-r)e^{-i\phi_s}/2$. The smaller slope then passes even for its
worst phase, and $b+|\zeta|^2=(r+s)^2/4$. For $r=s=0$ the trace witness is
just the negative anchor projector. The strict exclusion from (3) can be
checked at the lower endpoint of an $x$ interval provided $x>b,x^2>b$,
since $(x-b)(1-b/x^2)$ increases there.

The one-plane tilt constraint is $4xs^2\le1+s^2$. For $s>0$, in the phase
frame of the larger slope choose $\zeta$ at one of the four corners with
real part $\pm1/(2s)$ and imaginary part $\pm1/2$. Both signs of the real
part pass that pair. At the smaller slope there is a sign choice with
projection at most $-1/2$, since the maximum absolute projection of the four
corners on any axis is at least $1/2$. This passes the other pair.
Equation (3) with $b=0$ and $|\zeta|^2=(1+s^2)/(4s^2)$ gives the constraint.
For the lower tail $x\le3/8$, take $H=\operatorname{diag}(1,1,-1)$ and the
four companions nearer to $w$. All four perpendiculars are nonnegative,
$T=2x-1<0$, and the trace in (1) is $(1-x)(1-x-4x^2)>0$ even at $3/8$.
[Earlier tilt and population inequalities](../../round23/planar/PROOF.md)

## Using the disk constraints at all fifth rays

Let $U=|f_u|^2,V=|f_v|^2,W=|f_w|^2$. When $U,V>0$, the planar strip
argument at a single fifth ray gives
$$
 U(W+xV)\le A V^2,\qquad V(W+xU)\le B U^2,
$$
where $A,B$ are upper bounds on the squared sums of strip half-widths
in the two planes. For positive slopes $(r,s)$ the sum of half-widths is
$(r+1/r+s+1/s)/4$. A slope of zero gives an empty strip and that strip can
be omitted. Taking a fifth ray with $W\ge1/3$ gives $\sqrt{AB}\ge1+x$ by
the earlier two-disk argument. Such a ray exists because $\sum p_j W_j=1$
and $\sum p_j=3$. [Per-ray disks and strip bounds](../../round23/planar/PROOF.md)

Here are the coordinate exceptions for a general fifth POVM. If $U=0$
and $V,W>0$, the exchanged planar inequality is a nonconstant linear
inequality in $\zeta$. Two finite-width strips cannot cover its negative
half-plane. The case $V=0$ with $U,W>0$ is symmetric. If $f=u$, set
$b=0$ and choose $|\zeta|$ large in a direction with nonzero projection on
each noncoordinate companion axis. The planar form then admits all four
old selections, has nonnegative compression on $u^\perp$, and has negative
trace against $G$. The same applies to $f=v$.

If $f=w$, put $H=\operatorname{diag}(s^2,t^2,-1)$ where $s,t$ are the
two planes' larger slopes, and select a companion nearer to $w$ in each
basis. All five compressions are nonnegative. Its trace against $G$ is
negative when $x<1/2$, since $s,t\le1$. When $x>1/2$ the tilt inequality
bounds both squares by $1/(4x-1)$ and again the trace is negative. At
$x=1/2$ equality needs $s=t=1$. For $H=\operatorname{diag}(1,1,-1)$
the fifth perpendicular and the perpendiculars from all slopes less than
one have strictly positive compressions. Their summands must vanish in a
trace-zero decomposition. Each equatorial selection leaves a one-dimensional
kernel, its perpendicular equatorial qubit ray. In $(u,w)$ orient the choices
so their kernel projectors have $uw$ entries in a single open half-plane
through the origin. This is possible by choosing a real linear functional
nonzero on every such entry and choosing its positive sign in each pair.
Some kernel there must have positive weight to produce $G_{uu}>0$, and no
kernel from $(v,w)$ contributes a $uw$ entry. This contradicts $G_{uw}=0$.

We may thus use $U,V>0$ for every fifth ray. Write $d=U/V$ and let $d_0$
be the intersection of $A/d-x$ and $Bd^2-xd$ on $[x/B,A/x]$. Any ray
requires that interval to be nonempty, and the decreasing first function
and increasing second one give a unique intersection (including a singleton).
On $d\ge d_0$, $A/d-x=(A-xd)/d\le(A-xd)/d_0$. On $d\le d_0$, the
increasing second function is bounded by its value at $d_0$, hence by the
same decreasing affine bound $(A-xd)/d_0$. We obtain
$d_0 W\le A V-xU$. Summing over the fifth rays requires $d_0\le A-x$.
In particular the following strict inequalities each exclude:
$$
 A\le x,\qquad B(A-x)^3+x(A-x)<A+x(A-x)^2\quad(A>x).
 \tag{4}
$$
The latter means the second function is still below the first at $A-x$.
If $A-x$ lies to the right of the interval the inequality cannot hold.
Exchanging $A,B$ gives the opposite-plane test.

## A form coupling the two planes

Let $R,S$ be upper bounds on the smaller and larger slopes of one plane,
and let $Q$ bound the other plane's slopes. Give $H$ diagonal $(a,b,-1)$
and a single off-diagonal pair $H_{uw}=z e^{-i\phi_s}$ and its conjugate,
where $z\ge0$ and $\phi_s$ is the true larger slope's azimuth. Put
$$
 a=\max(R^2+2Rz,S^2-2Sz),\qquad b=Q^2(1+z^2/a).
$$
In the coupled plane the qubit perpendicular to the nearer-to-$w$ selection
has nonnegative expectation. The smaller slope has worst requirement
$r^2+2rz\le R^2+2Rz$ and the larger one has
$s^2-2sz\le\max(0,S^2-2Sz)$ by convexity. In the other plane the
off-diagonal coupling to the anchor contributes at most $z^2Q^2/a$ by
Schur complement. Thus all four compressions are positive semidefinite.
The choice $z=0$, $a=S^2$, $b=Q^2$ always works. The form with $a,b>0$
has one negative eigenvalue. When $x(a+b)<1$, the trace condition (1) gives
$$
 1+(a^2+b^2)x^3+(1+2x)abx^2\le(1+2x)(a+b)x+x^2 z^2. \tag{5}
$$

The verifier partitions $[3/8,9/10]$ into 105 closed half-percent cells
and sorts the two slopes of each plane independently. First (2), (3) and
the tilt bound discard impossible one-plane cells. Within a fixed range
of smaller slopes, larger upper bounds on both the larger slope and width
cover every cell they dominate. The checker tests every unordered pair of
these retained bounds by the product bound, (4) and (5). Positive and
negative terms are bounded separately by rational endpoints. All but one
$x$ cell close at this scale. Dividing the remaining cell in two and
doubling the slope resolution proves both halves. Degenerate and endpoint
choices are included by the closed bounds. The general population result
below covers the upper tail, and the common-perpendicular bound covers the
lower tail. [Exact arithmetic replay](verify.py)

## Uniform separation in marginal space

There is a positive distance from the compact, normalized axisymmetric
segment to the set of viable marginals for this profile, even allowing the
four companion bases and the finite fifth POVM to vary. Indeed, from any
viable refined fifth POVM retain a subset of at most nine rays whose
nonnegative multiples sum to $I$. This follows by removing real linear
dependencies among the Hermitian projectors, adjusting the weights until a
positive weight vanishes at each step. Reweighting or dropping outcomes
preserves the necessary word decompositions. In a sequence approaching the
segment, pass to a subsequence with the same number of rays, then take
limits of the four bases, fifth rays, weights, marginals and the finitely
many positive word summands. All are bounded. Supports, sums and
nonnegativity persist, and rays of limiting weight zero can be dropped.
This would give all the word decompositions at a point of the excluded
segment. The argument supplies no explicit distance.

## A coherence bound without the axisymmetry assumption

Scale $g_w=1$ and set $x=g_u\ge y=g_v$, $h=|G_{uw}|\le\epsilon x$,
$\epsilon=1/10000$. Suppose $x\ge x_0=5/6$. Write $C$ for the compression
of $G$ to $(u,w)$ and $c$ for the remaining off-diagonal column. The planar
form above requires
$$
 T\operatorname{tr}(C^2H)+c^*HCHc\le\det(C)(b+|\zeta|^2)y.
$$
The second term is nonnegative. Set $P=104/125$, $\rho=\sqrt P$. When
$s\le1/(2\rho)$ choose $b=1/(4P)$ and $\zeta=0$. Then $b\ge s^2$, so both
pairs admit a selection. Here $T=b-x$ and
$\operatorname{tr}(C^2H)=b-x^2+(b-1)h^2\le b-x^2$. Since
$(x_0-b)(x_0^2-b)>x_0^2b$, monotonicity of $(x-b)(1-b/x^2)$ contradicts
the displayed inequality at all $x\ge x_0$.

When $s\ge1/(2\rho)$ choose $b=0$, $|\zeta|=\rho$. If $s\le\rho$ then
$L_r\ge L_s\ge\pi/3$ and $D_s$ exists. If $s\ge\rho$, then $L_r,L_s,D_s$
are all at least $\pi/4$, since $s\le1$, $2P^2>1$. Thus both pairs admit
a choice by the arc condition. For $r=0$ its own pair needs no arc
condition. Using $\rho<1$ gives $-T\ge x(1-2\epsilon)$ and
$-\operatorname{tr}(C^2H)\ge x^2[1-2\epsilon(1+1/x)]$. Their product
exceeds $x^2P$ already after replacing the remaining factor
$x(1-2\epsilon)[1-2\epsilon(1+1/x)]$ by its value at $x_0$. But the
right side is at most $x^2P$. This concludes the proof for arbitrary other
coherences and arbitrary finite fifth POVMs.
