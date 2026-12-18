# A two-axis obstruction using the sum of slopes

Fix **any finite order** of the negative cosmological constant problem.
Use ordered axes, varying \(0<K<K_*=32/729\), with free inward slopes
\(a=Q'(0), b=-Q'(1)\) in the volume interval \([0,1]\).
Set
\[
 t=\log K,\qquad L=\log(G_L^2 P_L),\qquad R=\log(G_R^2 P_R),
 \qquad D=L-R,\qquad x=\frac b{a+b},\qquad s=\frac1{a+b}.
\]
Here \(D\) is a logarithmic contrast. We use \(z\) for the volume
coordinate to distinguish it from the slope coordinate \(x\).

The test below uses a regular Jacobi field on a finite interval.
No large-order or limiting half-line estimate enters it. It is a
necessary condition for detachment. Its exclusion on all profiles
is open.

## A positive affine weight

Use left shooting variables \((L,h_L,t)\), with \(h_L=-\tfrac12\log P_L\).
Let \(\theta\) be the opposite cap angle and
\(\chi=\partial_{h_L}\) holding \(L,t\) fixed. When \(\theta_\chi=0\),
this defines a regular first variation at both ends. Write
\(A=a_\chi,\ B=b_\chi\) and \(H(z)=\partial_\chi G(z)\) in the
**unit interval** normalization, so the endpoints remain fixed.

**Theorem.** Suppose an ordered signed component is detached from
Kerr. For each smooth function \(\lambda(t)>0\) such that
\(\int_{-\infty}^{t_0}\lambda(t)\,dt=\infty\) at some interior
\(t_0\), the component together with its reflection contains a
non-affine profile satisfying
\[
 D\ge0,\quad \theta_\chi=0,\quad
 (1-\lambda b)A+(1+\lambda a)B=0.                              \tag{1}
\]
Equivalently the last equation is
\[
     \int_0^1 [1-\lambda b+\lambda(a+b)z] H(z)\,dz=0.           \tag{2}
\]
For \(0<\lambda\le1\) this weight is strictly positive everywhere
since \(0<a,b<1\). In particular the single choice \(\lambda=1\)
asks for stationarity of \((1+a)/(1-b)\) along the regular field.
It suffices to exclude (1) for **one** admissible choice of
\(\lambda\), which may depend on \(K\). Reflection at even order
exchanges the two signs.

There are stronger requirements on the profile in (1).

1. If \(d\theta=0\), then \(A=B=0\), and the full matching Hessian
   is semidefinite, allowing either sign or zero.
2. Otherwise \(D>0\), \((t,x)\) are regular local coordinates on the
   matching surface, and the profile obeys
   \[
       D_x=0,\quad D_t=-\tfrac23\lambda(t),\quad s_x=\lambda(t),
       \qquad
       \begin{pmatrix}
         -D_{xx} & \tfrac23 s_{xx}\\
         \tfrac23 s_{xx} & \tfrac23(s_{xt}-\lambda'(t))
       \end{pmatrix}\succeq0.                                  \tag{3}
   \]
   All derivatives here are in these coordinates. In particular,
   for **every** \(0<\alpha<\beta\le1\) we may force
   \[
     \alpha<s_x<\beta,\qquad
     s_{xt}\ge (\beta-\alpha)K/K_*>0
   \]
   by choosing \(\lambda(t)=\alpha+(\beta-\alpha)e^t/K_*\).
   In this case both endpoint values are stationary in \(x\),
   and both increase with \(t\) at fixed \(x\), with
   \(L_t>2/3,\ R_t>1\).

Thus in the absence of the singular alternative the scalar
response \(-(A+B)/(aB-bA)\) at selected profiles must take **every**
positive value. With constant \(\lambda>0\) and without reflection,
maximizing both signs of \(D\) separately gives both responses
\(\pm\lambda\) on the original component, at distinct profiles.
For this last assertion the condition \(D\ge0\) is dropped.

## Proof

The two C ends in the
[boundary exclusion](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant)
give \(L=2t+O(1),\ R=2t+O(1)\) as \(K\to0\) on a detached
component and its reflection. Consequently
\[
       F=D+\tfrac23\int_{t_0}^t\lambda(u)\,du
\]
tends to minus infinity there. A maximum exists by
[fixed-order compactness](../../../COMPACTNESS.md) above positive
cutoffs and closedness of detached components in the completed order.
Choose a maximizer on that union. Reflection implies \(D\ge0\).

At any regular match the
[two-cap differential](../../../ADS_ISOLAS.md#1-the-rank-equations)
in the full three-dimensional shooting chart is
\[
 dR=-\frac ab\,dL+\frac{2(1+a+b)}{3b}\,dt.                       \tag{4}
\]
The right cap constant term defines the extension of \(R\) off the
matches. In particular \(dF\ne0\) since its \(dL\) coefficient is
\(1+a/b\). The local analytic zero set of \(\theta\) lies in the
component after restricting to a sufficiently small neighborhood,
by local connectedness and persistence of order and sign. If
\(d\theta=0\), its Hessian cannot take both signs. Otherwise an open
half-space \(dF>0\) contains directions of both signs of the
quadratic form, by evenness and perturbation. Joining these directions
by a segment inside that half-space and scaling down gives a nearby
zero with larger \(F\). Also \(A=B=0\) by the
[cap rank identity](../../../INTERIOR_SUPPORT.md#endpoint-calculation)
or the calculation below.

For \(d\theta\ne0\) we have \(d\theta\) proportional to \(dF\)
with nonzero factor, so \(\theta_\chi=0,\ \theta_L\ne0\).
The cap immersion and exterior derivative in
[the rank equations](../../../ADS_ISOLAS.md#1-the-rank-equations)
give
\[
 \partial_\chi(a/b)=-\theta_L H^{\rm cap}_\chi,\qquad
 \partial_\chi\left(\frac{2(1+a+b)}{3b}\right)
       =\theta_t H^{\rm cap}_\chi,\qquad H^{\rm cap}_\chi\ne0
\]
whenever \(\theta_\chi=0\). Here
\(H^{\rm cap}=2\sqrt3 h_R+4\theta\) is the cap coordinate.
Vanishing of both derivatives gives \(A=B=0\) in the singular
case. In the smooth case \(x_\chi\ne0\) and \((t,x)\) are local
coordinates by the implicit function theorem. A tie \(D=0\)
would give a simultaneous maximum of \(-D+\tfrac23\int\lambda\)
at the same point by reflection, impossible since their sum
has nonzero \(t\)-derivative.

On this patch the generating function \(Y=(1-x)L+xR\) satisfies
\[
 dY=\tfrac23(1+s)\,dt-D\,dx
\]
by (4). Thus \(D_t=-2s_x/3\). The first and second derivative tests
for \(F\) are precisely (3). Since
\[
      s_x=-\frac{A+B}{aB-bA},
\]
we obtain (1). Finally \(Q''=6G-2\) and both Dirichlet conditions
give \(A=-6\int_0^1(1-z)H\,dz, B=-6\int_0^1 zH\,dz\), proving (2).
The same calculation gives \(a,b<1\) by positivity of \(G\).

For clarity, the derivatives at smooth supports, with
\(r=\log(b/a)\), are
\[
 \begin{aligned}
 a_r&=-\frac{ab(1+\lambda a)}{a+b},&
 b_r&= \frac{ab(1-\lambda b)}{a+b},\\
 L_t&=\tfrac23\left(1+\frac{1-\lambda b}{a+b}\right),&
 R_t&=\tfrac23\left(1+\frac{1+\lambda a}{a+b}\right).
 \end{aligned}
\]
These follow from (3), (4) and \(x_r=x(1-x)\).
For \(\lambda\le1\) we have \(a_r<0<b_r\) and the stated lower
bounds on \(L_t,R_t\). The two signs of the unreflected test follow
from the same calculation on each presentation, with \(x\) replaced
by \(1-x\) on reversing the axes.

## Testing the curvature with first variations only

The apparent second derivatives in (3) can be removed. Use the
[third variation of the action](../../../INTERIOR_SUPPORT.md#5-the-full-cubic-and-an-exclusion-by-its-discriminant)
\(\mathcal C\), evaluated on three regular linearized solutions,
and let \(y=(L-2t/3,R-2t/3),\ k=(a,b)\). At a smooth candidate in
(1) with (3)'s first derivative conditions, define
\[
 \eta=-s\,\partial_x .
\]
Then \(dy(\eta)=0\) and
\(dk(\eta)=(1+\lambda a,-1+\lambda b)\) by the derivative formulas
above. The matrix test in (3) is equivalent to
\[
 \boxed{
   \mathcal C(\eta,v,v)
      +\frac23\left(\lambda'-\lambda\frac{s_t}{s}\right)
                         dt(v)^2\le0\quad\text{for all tangents }v.}   \tag{5}
\]
In particular its two-by-two matrix needs only the linearized
solutions for \(\partial_t,\partial_x\).

Indeed \(k\cdot dy=2dt/3\) by (4). A second derivative of \(F\)
along a matching curve with velocity \(v\) gives
\[
 F''=dk(\eta)\cdot\ddot y
        +\lambda\, dk(v)\cdot dy(v)+\tfrac23\lambda' dt(v)^2 .
\]
The [curvature identity](../../../INTERIOR_SUPPORT.md#5-the-full-cubic-and-an-exclusion-by-its-discriminant)
identifies the first term with \(\mathcal C(\eta,v,v)\). For the
second, \(dy=\tfrac23s(1-\lambda b,1+\lambda a)\,dt\) and
\[
  (1-\lambda b)\,da+(1+\lambda a)\,db
      =-s^{-2}(ds-\lambda\,dx)=-s^{-2}s_t\,dt .
\]
This proves (5).

## A diagnostic at orders zero through five

Run `python3 research/detached/general/structural_degree.py`.
It checks the algebra at 240 rational triples and reads the existing
[census](../../census_roots.csv.gz). For each sampled order and \(K\)
it selects the largest sampled \(D\) with both signs pooled. The
following are adjacent secants in \(t=\log K\) of these sampled
values. The \(L,R\) columns use the same selected samples.

| Order | Levels | Smallest \(\Delta D/\Delta t\) | Largest \(\Delta D/\Delta t\) | Largest \(\Delta L/\Delta t\) | Smallest \(\Delta R/\Delta t\) |
|---|---:|---:|---:|---:|---:|
| 0 | 17 | −15.15160 | −2.00781 | −0.00406 | 2.00374 |
| 1 | 25 | −87.00656 | −2.00510 | −0.00213 | 2.00297 |
| 2 | 29 | −26.94495 | −2.00458 | −0.00166 | 2.00292 |
| 3 | 32 | −120.24885 | −2.00444 | −0.00151 | 2.00292 |
| 4 | 34 | −36.40645 | −2.00440 | −0.00148 | 2.00292 |
| 5 | 37 | −125.41910 | −2.00439 | −0.00147 | 2.00292 |

The observed upper envelope moves faster than the required
\(-2\lambda/3\) for \(0<\lambda\le1\). The calculation does **not**
track local maxima on every component, control derivatives between
samples or bound missed roots. In particular a detached component
could lie entirely below this envelope. The theorem is a written
argument, and this table adds no certified orders.
