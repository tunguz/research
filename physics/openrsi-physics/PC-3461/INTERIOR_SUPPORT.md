# Regular-profile tests for a compact component in the angular interior

Work at \(\Lambda=-1,\ c=1\), with axes ordered. Let \(C\) be a
hypothetical compact connected component of non-affine regular profiles,
of a fixed order and sign, disjoint from the affine locus, with
\(0<K<32/729\). This includes the possibility of a singular component
or a single isolated profile.

The tests below use only **regular profiles on the component** and
their first variations. In particular they require no search in the
region bounded by a proposed surface. They are necessary conditions.
They leave open whether a component meeting them exists.

**Every such component has a regular profile with a nonzero Jacobi
field fixing the angular constant and both endpoint slopes**, by §6.
That field obeys a five-sign-change condition. At order zero there
is also a pair of moments against a constant and a strictly monotone
weight.

**A local exclusion test.** To rule out compact components throughout
a region it suffices to verify these two conditions there.

1. At each zero of the matching angle with vanishing full gradient,
   the three-dimensional quadratic form in §2 takes both signs.
2. At every other regular profile the binary cubic on the two
   regular tangent directions in §5 has **nonnegative discriminant**.

Indeed a compact component avoiding the first type of obstruction
would need an open set of strictly negative discriminant and
the signed and directional requirements below. The tests need
no assumptions about the topology of a proposed component.

Use the three left shooting coordinates
\[
      r=(U_L,t),\qquad t=\log K,\quad U=\log(G^2P),\qquad
      h_L=-\tfrac12\log P_L .
\]
The right cap angle \(\theta\) of [the reflection construction](ADS_REFLECTION.md)
cuts out the regular shots by \(\theta=0\). Use \(\chi=\partial_{h_L}\)
at fixed \(r\). Normalize all intervals to \([0,1]\) and write
\[
      a=Q'(0),\qquad b=-Q'(1),\qquad
      s_v=\partial_v\log a,\qquad q_v=\partial_v\log b .
\]
Both \(a,b\) are strictly between zero and one by integrating
\(Q''=6G-2\) with zero endpoints.

## 1. A consequence for endpoint slopes

**Theorem.** One of the following alternatives is necessary at every
order, including order zero.

* A profile on \(C\) has \(d\theta=0\) and the full symmetric
  \(3\times3\) matrix of §2 is semidefinite, allowing either sign.
  Here \(s_\chi=q_\chi=0\). All three coordinate variations are
  regular to first order.
* For each nonzero linear function of \((U_L,t)\), its maximum
  and minimum on \(C\) occur at distinct values. Every such support
  point is a smooth matching point with \(d\theta\ne0\),
  \(\theta_\chi=0\). The \(2\times2\) matrix in §2 obeys the
  two opposite sign tests of §3. In particular each row in the
  table below must occur at **two distinct profiles**. The four
  pairs are disjoint.

| Function at its extrema | Necessary slope derivatives |
|---|---|
| \(t\) | \(s_\chi=q_\chi\ne0\) |
| \(U_L\) | \(s_\chi=(1+1/a)q_\chi,\quad q_\chi\ne0\) |
| \(U_L-2t/3\) | \(q_\chi=0,\quad s_\chi\ne0\) |
| \(U_L-t=-\log(L_L J_L)\) | \(s_\chi=(1-2/a)q_\chi,\quad q_\chi\ne0\) |

Here \(L=P/G,\ J=K/(GP^2)\). In particular a compact component
without the first alternative must have both strictly same-sign and
strictly opposite-sign slope responses among the regular shots with
\(\theta_\chi=0\). At the last pair **all** infinitesimal ray
variations at fixed \(L_L,J_L\) are regular, as is \(\chi\).
This follows since the ray has fixed \(U_L-t\) and fixed
\(t+6h_L=\log(J_L/L_L)\). Its tangent together with \(\chi\)
spans the kernel of \(d(U_L-t)\).

There is a stronger curvature constraint. Except for finitely many
unit directions, at every point maximizing that linear function the
sign test is strict in each direction projecting nontrivially to
\((U_L,t)\). If its two-dimensional matrix has zero determinant,
its nullspace must then be precisely the \(h_L\) line.
Section 4 gives the quantitative inequality.

The first alternative strengthens the regular rank test of
[ADS_ISOLAS.md](ADS_ISOLAS.md) by imposing a cubic sign condition.
It still implies the six combined sign changes there. The second
alternative adds an obstruction even for a component on which
every point is smooth. For example a candidate compact region
with no first alternative and no opposite-sign slope responses
cannot contain any such component. The proof does not assume
that a regular matching zero is simple.

## 2. The cubic integral

At a regular shot with \(\theta_\chi=0\), the variation \(\chi\)
is regular at both ends to first order. Define the two-vector
\[
       B_v=\left(a(s_v-q_v),\quad
                    \frac23((1+a)q_v-a s_v)\right) .
\]
For each shooting direction \(v\) with \(\theta_v=0\), put
\[
 (A_v,u_v,d_v)=(\partial_v Q,\partial_v U,\partial_v h),
 \qquad h=-\tfrac12\log P,\qquad
 r_v=(\partial_v U_L,\partial_v t).
\]
These are taken at fixed coordinate in the normalized interval.
Use
\[
 g_v=u_v/2+d_v,\quad l_v=-u_v/2-3d_v,\quad
 j_v=\partial_v t-u_v/2+3d_v,
 \qquad
 E(v,w)=u_v'u_w'/2+6d_v'd_w'.
\]
Here \(g_v,l_v,j_v\) are the logarithmic variations of
\(G,L,J\). Define
\[
 \begin{split}
 \mathcal C(\chi,v,v)=\int_0^1\big[
 &6Gg_\chi g_v^2+L l_\chi l_v^2+J j_\chi j_v^2\\
 &-A_\chi E(v,v)-2A_v E(\chi,v)\big]dx,\\
 \mathcal M[v,v]&= \mathcal C(\chi,v,v)+q_\chi\,B_v\cdot r_v .
 \end{split}                                                       \tag{1}
\]
Use polarization in \(v\) for the symmetric matrix.
For the symmetric trilinear form \(\mathcal C(\eta,v,v)\) with
other first arguments \(\eta\), replace each \(\chi\) on the first
two lines by \(\eta\), retaining the \(\partial_\eta t\) term
in \(j_\eta\). This is just the third differential of the action.
In contrast, the matrix \(\mathcal M\) specifically uses \(\chi\).
When \(d\theta=0\), take all three coordinate directions.
Otherwise the domain is the two-dimensional kernel of \(d\theta\),
calculated next. The integral requires just solutions of the
linearized regular equations.

**Identity.** Put \(e=d_\chi(1)\). Then \(e\ne0\), and for
\(\theta_\chi=0\) at a regular shot,
\[
 \boxed{\displaystyle
  2\sqrt3\, b e\ d\theta=-B_\chi\cdot dr,\qquad
  2\sqrt3\, b e\ \partial^2_{vv}\theta=\mathcal M[v,v]
       \quad (\theta_v=0).}                                       \tag{2}
\]
Second derivatives here are on straight lines in the three shooting
coordinates. The second identity does not require that such a line
stay within the regular solutions.

### Endpoint calculation

In the unit inward left normalization the total length and right
slope are \(1/a,b/a\) respectively. Let \(U_R,h_R\) denote the
constant terms in the unit inward right cap. Use the
[two-cap differential](ADS_ISOLAS.md#1-the-rank-equations)
\[
 dU_R=p\,dH-A\,dU_L+Z\,dt,\qquad
 p=\tan\theta,\qquad H=2\sqrt3 h_R+4\theta .
\]
At \(\theta=0\), \(A=a/b,\ Z=2(1+a+b)/(3b)\).
These two formulas may also be differentiated along
\(\theta_v=0\), since the omitted factors depend smoothly on
the angle. In particular
\[
     (A_v^{\rm cap},-Z_v)=B_v/b ,
\]
where \(A_v^{\rm cap}=\partial_v A\), unrelated to the function
\(A_v(x)\) in (1). At \(\theta_\chi=0\), both
\(\partial_\chi U_R=0\) and \(H_\chi=2\sqrt3 e\).
The cap immersion gives \(e\ne0\), since otherwise the three
right cap coordinates and \(t\) would all be stationary.
The exterior derivative of the displayed differential evaluated
on \(\chi\) and an arbitrary direction gives the first identity
in (2). Differentiating along a straight line with \(\theta_v=0\)
also gives
\[
                  U_{R,vv}=-B_v\cdot r_v/b .                     \tag{3}
\]

### Differentiating the action

Use the [action of the profile equations](ADS_VARIATION.md)
\[
 \mathscr L=Q'U'-Q(U'^2/4+3h'^2)+6G+L+J-4 .
\]
For fixed \(t\), the Euler–Lagrange equations hold at every interior
point on the full shooting domain, allowing singular right caps.
We include \(t\) in parameter derivatives through \(J\).
Test the first variation against the fixed triple
\(z_\chi=(A_\chi,u_\chi,d_\chi)\), with test variation of \(t\)
zero. On \([0,x]\) with \(x<1\) the result is the boundary
difference of
\[
 U'A_\chi+(Q'-QU'/2)u_\chi-6Qh'd_\chi .
\]
Differentiate twice along the line \(v\). Inside the integral
the part with only first fields is exactly the integrand
of \(\mathcal C(\chi,v,v)\). The remaining term is the second variation
on \(z_\chi\) and the acceleration
\((Q_{vv},U_{vv},h_{vv})\). Because \(z_\chi\) solves the linearized
equations at fixed \(t\), integration by parts turns this term
into the boundary difference of
\[
 u_\chi'Q_{vv}
 +(A_\chi'-(A_\chi U'+Q u_\chi')/2)U_{vv}
 -6(A_\chi h'+Q d_\chi')h_{vv}.
\]
At zero these expressions vanish, since the left data
\(U_L,h_L\) vary linearly, \(Q(0)=0\), and the test vanishes
there in the \(Q,U\) components.

For the right endpoint let \(y=1-x\). The
[cap asymptotics](ADS_SPHERE.md#2-singular-cap-coordinates) give
\[
 U=U_R+2(1-\cos\theta)\log(cy)+O(y^\eta),\qquad
 h=h_R+\frac{\sin\theta}{\sqrt3}\log(cy)+O(y^\eta)
\]
for a positive smooth scale \(c\) and some \(\eta>0\).
The estimates persist under two parameter derivatives and one
\(y\partial_y\) derivative after reducing \(\eta\).
When \(\theta_v=0\), the first fields agree with smooth regular
germ variations by differentiating the cap construction at
angle zero. At second order
\[
 Q_{vv}=O(y),\quad U_{vv}\to U_{R,vv},\quad y U'_{vv}\to0,
 \quad h_{vv}=O(1+|\log y|),\quad
                  y h'_{vv}\to-\theta_{vv}/\sqrt3 .
\]
Indeed the angular coefficient of the logarithm in \(U\)
has a double zero and the angle is stationary on the line.
Also \(A_\chi(1)=u_\chi(1)=0\).
Thus the twice differentiated test boundary contributes
\(2\sqrt3 b e\theta_{vv}\), and the acceleration boundary
contributes \(-b q_\chi U_{R,vv}\). Substituting (3) proves
the second identity in (2).

## 3. Signs at support points

Near any point of the hypothesized component the zero set of
\(\theta\) is locally in that component. For instance the
[definable compactness argument](BRANCH_TOPOLOGY.md#finitely-many-changes-away-from-zero)
applies on a closed positive level strip containing the component
in its interior. Shrink the box away from affine profiles and
use persistence of the mode count and sign. There are finitely
many local connected components of the analytic zero set and
those missing the center can be avoided by shrinking again.
Equivalently one may use curve selection at the center.

Fix a unit vector \(n_0\) in the \((U_L,t)\) plane and maximize
\(n_0\cdot r\) on the component. If \(d\theta=0\) at that point,
\(\theta\) has a fixed strict sign in the outward open half-ball
in shooting space, since that connected half-ball contains no zero.
Consequently its full Hessian is semidefinite. Indeed a strictly
positive and a strictly negative direction could both be chosen
in that half-ball by small perturbations and reversal of directions.
The first alternative follows from (2) and the invertibility
of the transformation \((s_\chi,q_\chi)\mapsto B_\chi\).

Otherwise the normal to the regular surface is parallel to
\((n_0,0)\). Thus \(\theta_\chi=0\) and
\(B_\chi=\gamma n_0\) with \(\gamma\ne0\) by (2).
For any tangent direction \(v\), choose a smooth curve on the
component with that velocity. Using (2) along the curve yields
\[
     (n_0\cdot r)''=\mathcal M[v,v]/\gamma .
                                                                    \tag{4}
\]
In particular \(\mathcal M/\gamma\) must be negative semidefinite
at the maximum, and positive semidefinite at the minimum.
This also describes a test using a single matrix at each regular
candidate. Take any \(w\) with \(r_w\) a unit vector perpendicular
to \(B_\chi\) and \(\partial_w h_L=0\). In the ordered basis
\(\chi,w\) its entries are
\[
 \mathcal M=
 \begin{pmatrix}
 \mathcal C(\chi,\chi,\chi)&\mathcal C(\chi,\chi,w)\\
 \mathcal C(\chi,\chi,w)&
  \mathcal C(\chi,w,w)+q_\chi B_w\cdot r_w
 \end{pmatrix}.
\]
The mixed correction vanishes by \(B_\chi\cdot r_w=0\).
In particular the test at a \(t\)-extremum has
\(\gamma=2q_\chi/3\) when \(n_0=(0,1)\).
At a \(U_L-2t/3\) extremum the entire correction vanishes.

In the absence of the first alternative, the maximum and minimum
of every such linear function must differ. Otherwise every point
would be a regular support point. The component would then lie
in a plane and be relatively open in it by the implicit function
theorem, contradicting compactness. Solving
\(B_\chi=\gamma n_0\) in the four stated directions gives the table.
Distinct unoriented normals cannot occur at a common regular
support point. This proves the paired tests.

## 4. A quantitative curvature obstruction

Let \(P\) be the projection of the component into the \(r\)-plane.
Suppose a closed Euclidean disk of radius \(D>0\) contains \(P\)
and touches \(P\) at \(r_*\), with outward unit normal \(n_0\).
At any regular support point above \(r_*\), (4) gives
\[
   -\operatorname{sgn}(\gamma)\,\mathcal M
        \ \succeq\ \frac{|B_\chi|}{D}
                 \begin{pmatrix}0&0\\0&1\end{pmatrix}            \tag{5}
\]
in the basis just specified. Indeed differentiate squared distance
to the disk center twice on any surface curve through the point.
The right side is strict on every vector with nonzero projection.
Thus either \(\mathcal M\) is definite with the required sign or
it has rank one with kernel spanned by \(\chi\). In the latter
case both cubic integrals in its first row must vanish.
In the former case (5) implies
\[
 -\operatorname{sgn}(\gamma)
   \left(\mathcal M_{22}-\mathcal M_{12}^2/\mathcal M_{11}\right)
      \ge |B_\chi|/D .
\]
One can use any containing disk with contact. For example, if
a region is contained in a disk of given radius, taking the
farthest point of the component from that center gives a
contact radius no larger than the given one.

To see the assertion about directions, assume the first alternative
fails. The compact component and its projection are definable in the
same restricted analytic structure as in §3. Indeed the component is a
whole connected component of the chosen positive strip and those
components are definable by finite cell decomposition. Directions of
contacting disks form a definable subset of the unit circle, since the
contact and containment conditions use only quantifiers over the
projected set and real variables. They are dense. Given any unit
direction \(n_0\), take a farthest point from \(-R n_0\) as
\(R\to\infty\). The corresponding outward directions tend to
\(n_0\) by boundedness of \(P\). The complement of a dense
definable subset of the circle is finite by one-dimensional cell
decomposition. Finally any such disk intersects its supporting line
only at the indicated contact point, so every maximizing profile
for that direction projects to that same point. This proves (5)
for all of them.

## 5. The full cubic and an exclusion by its discriminant

The stronger test uses both caps at once. Put
\[
   y=(U_L-2t/3,\ U_R-2t/3),\qquad k=(a,b),\qquad
   \Pi=(y,k) .
\]
On the regular surface, \(k\cdot dy=2dt/3\) by
[the first variation](ADS_VARIATION.md). This holds as an
identity of covectors in the full shooting space at a regular
profile, including for variations leaving that surface, by the
cap differential in §2. In particular \(dy\) has rank two
there, with kernel the line of \(\chi\).

At a smooth matching point \(d\theta\ne0\), \(\Pi\) restricts
to a Lagrangian immersion of the matching surface.
In fact if a tangent direction annihilates \(dy,dk\), a
nonzero such direction would give \(\theta_\chi=0\) and
\(s_\chi=q_\chi=0\), contradicting (2).
The symplectic form \(\sum_i dk_i\wedge dy_i\) vanishes on the
tangent plane by differentiating the first variation there.
This is a version of [the endpoint immersion](ADS_LAGRANGIAN.md)
adapted to the fixed interval.

**Curvature identity.** Let \(\eta,v\) be arbitrary tangent
directions at such a point. Let a curve of regular profiles have
initial velocity \(v\), using dots for differentiation along
that curve. Then
\[
   \boxed{\mathcal C(\eta,v,v)
     =dk(\eta)\cdot\ddot y-dy(\eta)\cdot\ddot k.}                \tag{6}
\]
In particular the combination of accelerations on the right
is independent of the choice of regular curve.

To prove it, let \(\mathcal S\) be the integral of
\(\mathscr L\) over \([0,1]\). At any profile on the curve,
pair its first derivative with a **fixed** variation \(w\) of
the fields and of \(t\), requiring only \(A_w(0)=A_w(1)=0\).
By integrating by parts,
\[
 D\mathcal S[w]=
   -a u_w(0)-b u_w(1)+\tfrac23(1+a+b)\,t_w
   =-k\cdot y_w+\tfrac23 t_w .
\]
Here \(t_w\) is the test variation of \(t\),
\(y_w=(u_w(0),u_w(1))-(2/3)(t_w,t_w)\), and the coefficient
of \(t_w\) is \(\int J\) by the integrated equations.
Differentiate once in the direction \(\eta\), with the test
still fixed. This gives
\(D^2\mathcal S[\eta,w]=-dk(\eta)\cdot y_w\), identifying
tangents with their fields and their variation of \(t\).
Now differentiate twice along the given curve with fixed test
\(w=\eta\). The acceleration term in the chain rule is the
second variation just evaluated, with the curve acceleration
in the test slot. Its endpoint vector is \(\ddot y\), since
the map from fields and \(t\) to \(y\) is linear. Thus
\[
 -\ddot k\cdot dy(\eta)
       =\mathcal C(\eta,v,v)-dk(\eta)\cdot\ddot y ,
\]
proving (6).

### Every direction of the slope response

Suppose the first alternative of §1 fails throughout \(C\).
For **every** unit vector \(n_0\) in the plane, both extrema of
\(n_0\cdot y\) on \(C\) are smooth matching points. Indeed the
ambient differential of this function is nonzero since \(dy\)
has rank two. If \(d\theta=0\) at such an extremum, straighten
the objective to a coordinate and use the half-ball proof of
§3. Semidefiniteness of the Hessian of \(\theta\) at a zero
of its differential is invariant under the change of coordinates.
This would be the first alternative.

The extremal values are distinct. Otherwise \(C\) would be a
compact smooth surface with the objective constant, hence
\(\chi\) would be tangent at every point because its objective
derivative is zero. This contradicts attainment of the maximum
of \(h_L\), since \(\partial_\chi h_L=1\).
At each extremum \(\chi\) is tangent and (2) gives
\[
  dk(\chi)=\gamma n_0,\qquad \gamma\ne0 .
\]
Indeed \(B_\chi\cdot dr=dk(\chi)\cdot dy\) by
\(k\cdot dy=2dt/3\). Hence **every line in the plane of the two
slope derivatives must occur at least twice**. Both derivatives
are taken in the same fixed shooting direction \(\chi\).
Equation (6) at these points reduces to
\[
      \mathcal C(\chi,v,v)=\gamma (n_0\cdot y)^{\displaystyle\cdot\cdot}.
\]
This is the pure cubic contraction with no correction term.
At a maximum it must be nonpositive after division by \(\gamma\),
and at a minimum nonnegative. The disk argument in §4 applies
also to this projection, now using a tangent \(w\) whose \(dy(w)\)
is a unit vector perpendicular to \(n_0\).
In particular a region where even one projective slope direction
is missing cannot contain a whole compact component avoiding
the first alternative.

### Definite contractions in four dimensions

For a unit vector \(N=(n,m)\in\mathbb R^2\times\mathbb R^2\)
consider the objective \(N\cdot\Pi\). At a smooth matching
point stationary for this objective, there is a unique tangent
\(\eta\) with
\[
                   dy(\eta)=-m,\qquad dk(\eta)=n .               \tag{7}
\]
Indeed \((-m,n)\) is symplectically orthogonal to the image
tangent plane, and that plane is Lagrangian. Equation (6)
identifies the Hessian of the objective on the surface with
\(\mathcal C(\eta,\cdot,\cdot)\).

Still assuming the first alternative fails, an open dense set
of directions \(N\) has the following property. At **all** maximum
points the contraction (7) exists and is negative definite.
At all minimum points it exists and is positive definite.

Here are details addressing possible singularities of \(C\).
The set \(S\subset C\) where \(d\theta=0\) is compact.
There the Hessian of \(\theta\) is indefinite by hypothesis,
hence has rank at least two by (2).
By the implicit function theorem applied to two independent
components of the gradient, \(S\) is locally contained in
a smooth curve in shooting space. At each point of \(S\) the
ambient derivative of \(\Pi\) has rank at least two, since
\(dy\) does. Thus the unit normals annihilating this ambient
derivative at some point of \(S\) form a closed set with empty
interior in the three-sphere. To see the dimension assertion
directly, choose two independent derivative columns in each
neighborhood. The unit vectors normal to both columns along
the local curve are parametrized by that curve and one circle
angle using a smooth local orthonormal frame. Smooth images
of compact two-dimensional boxes have zero three-dimensional
measure by covering by small squares and using a Lipschitz
bound. Countably many such boxes suffice, and closedness follows
from compactness. Outside this exceptional set any extremum at
a singularity would have nonzero ambient objective differential,
so the straightened half-ball argument again rules it out.

Directions of contacting balls in \(\mathbb R^4\) are dense by
the farthest-point argument of §4. Intersect this dense set with
the open dense complement just obtained. At every maximum over
\(C\) for such a direction, contact with the ball gives
\[
       \mathcal C(\eta,v,v)\le -|d\Pi(v)|^2/D
                               \qquad(v\text{ tangent}).
\]
This is negative definite by immersion. The property that all
maxima are smooth matching points with negative definite Hessian
is open in the direction. Otherwise take converging directions
and a convergent subsequence of bad maximizers by compactness.
The limit is a maximizer and smoothness and negative definiteness
persist locally, a contradiction. Thus the property holds on
an open dense set. Intersect with its antipodal copy for the
simultaneous minimum assertion.

### Binary discriminant

At any such maximum or minimum, complete \(\eta\) to a tangent
basis \(\eta,\zeta\), and write
\[
 \mathcal C(v,v,v)=A x^3+3B x^2 y_0+3C_0 x y_0^2+D_0 y_0^3,
 \qquad v=x\eta+y_0\zeta .
\]
Definiteness gives \(A C_0-B^2>0\). Translating
\(x=X-(B/A)y_0\) removes the squared term and gives the
discriminant
\[
 \boxed{\displaystyle
 -108A(C_0-B^2/A)^3
 -27A^2(D_0-3B C_0/A+2B^3/A^2)^2<0 .}
\]
Its sign is invariant under change of tangent basis, since the
discriminant transforms by the sixth power of the determinant.
Equivalently the binary cubic has one simple real projective
root and a nonreal conjugate pair. The strict sign persists
on an open patch of the matching surface. This proves the
local exclusion test at the beginning of the note.

## 6. An unconditional regular variation fixing both slopes

**Theorem.** Every compact component under consideration contains
a regular profile with a nonzero solution of the linearized regular
boundary problem satisfying
\[
                       \delta K=\delta a=\delta b=0 .             \tag{8}
\]
If the first alternative of §1 fails, there is a stronger statement.
For **every prescribed** \((c_1,c_2)\in\mathbb R^2\) at least
two distinct regular profiles on the component have regular
first variations with
\[
  \boxed{\displaystyle
   \delta K=0,\quad \delta U_L=1/a,\quad\delta U_R=-1/b,
   \qquad(\delta a,\delta b)=(c_1,c_2) .}                         \tag{9}
\]
These are infinitesimal fields. At a singularity of the matching
equation one need not know if the field arises from a curve of
regular profiles. The underlying profile itself has two regular
caps in all cases.

In the first alternative the field \(\chi\) gives (8) by (2).
Otherwise take both extrema on the component of
\[
                  \log(b/a)+c_1y_1+c_2y_2 .
\]
At a smooth matching extremum apply (7) with
\(n=(c_1,c_2),\ m=(-1/a,1/b)\), allowing non-unit normals.
This gives (9), since \(k\cdot dy(\eta)=0\).

If \(d\theta=0\) at the extremum, the ambient objective differential
must vanish, by the half-ball argument of §3. The image of
the **full** shooting differential \(d\Pi\) is then a Lagrangian
plane. Indeed \(dy\) has rank two, and the kernel direction
\(\chi\) also annihilates \(dk\) by (2). The cap formula in §2
expresses \(k\cdot dy-2dt/3\) on shooting space as a sum of
one-forms with coefficients divisible by \(\theta\), since
\(A=a/b,\ Z=2(1+a+b)/(3b)\) at angle zero.
Its exterior derivative therefore vanishes at the shot as
\(\theta=d\theta=0\). This proves the Lagrangian assertion.
Symplectic orthogonality gives the same pair of image vectors
\((-m,n)\). Every preimage direction is regular to first order.
Thus (9) holds also in this case.

Finally the objective cannot be constant on the component.
Take a maximum of \(U_L\). There \(\chi\) is tangent,
\(dy(\chi)=0\), and \(q_\chi-s_\chi\ne0\) by the second row
of the table in §1. Thus the objective has nonzero derivative
along the surface there. This proves distinctness.

### Oscillation of the fixed-slope field

For (8), take \(\chi\) in the first alternative or (9) with
\(c_1=c_2=0\) in the second. Define
\[
      v=\int_0^x L,\qquad f=6G/L,\qquad q=J/L
\]
as in [the moment argument](ADS_ISOLAS.md#3-a-six-sign-change-condition).
Here \(q\) is a density, distinct from the slope derivatives \(q_v\)
of earlier sections. Take the field at fixed \(v\).
Then \(\delta f,\delta q\) have **at least five combined sign
changes** on the open interval. For \(\chi\) the earlier
six-change estimate applies.

In fact the six integrals of
[the cubic pencil calculation](ADS_ANGULAR.md#1-the-six-fixed-integrals)
are stationary, since the slopes and length are fixed to first
order. This differentiation is valid for linearized solutions
by differentiating the interior differential identities with the
regular endpoint conditions. The interval of \(v\) is stationary,
and both zeroth and first moments of each variation vanish.
With \(A_0,B_0\) the second primitives of \(\delta f,\delta q\)
having zero initial values and initial derivatives, the remaining
integral gives
\[
            \int Z\,dv=0,\qquad Z=q A_0+f B_0 .                 \tag{10}
\]
Both primitives and their first derivatives vanish at both ends.

Each variation is nonzero. Indeed set \(F=\log G,\ H=\log P\)
and let \(p=\delta F\) at the left end. If \(\delta f=0\)
there, then \(\delta H=2p\) and
\(\delta(\partial_v\log f)=(4+6J)p/(aL)\) there.
If \(\delta q=0\) there, then \(\delta H=0\) and
\(\delta(\partial_v\log q)=-12Gp/(aL)\).
In either case \(p\ne0\) by the initial data in (9) or those
of \(\chi\). These derivatives follow from the axis equations
\(a F'=2G-2+L,\ a H'=2G-L+J\).
Thus both variations have at least two changes by their vanishing
moments. If each had exactly two, the convex-weight argument
of [the rank obstruction](ADS_ISOLAS.md) shows that the initial
signs must be opposite. Explicitly each second primitive then
has the sign of its density variation near the left end throughout
the interior, by convexity on the two outer pieces and concavity
between them after multiplication by that sign. Equal signs
would contradict (10).
Opposite signs persist at the other end since the counts are
even. But
\[
               \delta U=\delta\log f-\tfrac23\delta\log q
\]
has strictly opposite endpoint signs in (9), which is impossible
if these opposite density signs are the same near both ends.
The \(\chi\) case already has equal initial signs.

### A strictly monotone weight at order zero

There is a second exact moment for the **same** function \(Z\).
Put
\[
 S=\frac{GP}{12K}(-F''+F'H'),\qquad W=G'''/G
\]
with primes denoting \(x\)-derivatives. Then
\[
 \int S Z\,dv=0,\qquad
                S'=-\frac{GP}{12K} W .                           \tag{11}
\]
In particular at order zero \(Z\) itself has at least two
sign changes in the interior.

To prove this, note that
\[
 dx/dv=(f^3 q/(216K))^{1/6},\qquad
 0=\delta\!\int dx=\int \left(\frac{\delta f}{12G}
                       +\frac{GP^2}{6K}\delta q\right)dv .
\]
Use \(2F''+H''=-F'^2-F'H'-H'^2\), a form of the concavity
equation for \(U\), to compute
\[
  \partial_v^2(1/(12G))=q S,\qquad
  \partial_v^2(GP^2/(6K))=f S .
\]
Integrating twice proves the moment, and direct differentiation
of \(S\) gives (11). For order zero \(S\) is strictly monotone.
A single change of sign of a nonzero \(Z\) would contradict
(10)–(11) by subtracting the value of \(S\) at the change.

For completeness \(Z\) cannot vanish identically at any order.
For \(\chi\) its initial quadratic coefficient is positive.
For (9) with \(c_1=c_2=0\), vanishing of that coefficient would give
\(\delta\log f+\delta\log q=0\), hence \(\delta H=p/2\)
and \(p\ne0\) at the left. The following left-axis derivatives
are successive necessary tests. The values of \(G,L,J\) in
this display are their left data.
\[
 \begin{array}{c|c}
 \text{conditions}&
 a^{j-2}\partial_v^j Z(0)/(f(0)q(0)p)\\ \hline
 j=3 & -10(3G-1)/L\\
 j=4,\ G=1/3 & -20(3L-4)/(3L^2)\\
 j=5,\ G=1/3,\ L=4/3 & -45(3J-2)/16 .
 \end{array}
\]
Here are the recurrence and normalization behind the
[exact calculation](interior_support.py). One may scale \(a\)
to one, which replaces \(v\) by \(v/a\) and \(Z\) by
\(Z/a^2\). For \(Y=F,H\) and the corresponding source
\(R_Y=2G-2+L,\ 2G-L+J\), the left jets in this scale are
\[
 Y'=R_Y,\qquad 2Y''=R_Y'-Q''Y',\qquad
 3Y'''=R_Y''-3Q''Y''-Q'''Y' .
\]
Use \(Q''=6G-2,\ Q'''=6GF'\), then \(\partial_v=L^{-1}\partial_x\).
On each resulting jet \(\partial_v^i f,\partial_v^i q\), the
operator \(\delta/p\) is
\(G\partial_G-(L/2)\partial_L-2J\partial_J\).
Leibniz on (10) gives the table. Vanishing of all three forces
\(G=1/3, L=4/3, J=2/3\), hence \(K=32/729\), outside the
open range. This completes the order-zero test.

## Verification and limits

Run `python3 -B interior_support.py` with SymPy to check the
action derivatives, cap coefficients, support calculations, binary
discriminant, moment weight and fifth-order endpoint tests.
The analytic cap limits, local topology and existence of support
points are mathematical arguments outside Lean. The test permits
an arbitrary sign of the cap coefficient \(e\).
Whether every candidate fails the test remains open, including
at order zero. The compactness assumption excludes components
escaping to \(K=0\) from the scope of this argument.
