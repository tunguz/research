# A length test for the modified comparison at any order

The [modified comparison](hessian_tilt.md) admits a chord test
at every order, including singular matches. The key is a lower
bound on the length which puts every profile inside the domain of
a strictly concave function. At highly unequal slopes a
second test puts the length derivative in a narrow interval.
These are necessary conditions for a local maximum. The order-four
test at the end is a discrete floating-point survey.

Normalize the inward slope sum to one, with slopes \((a,h)=(1-h,h)\)
and length \(\ell\). Reflect if needed so \(h\ge1/2\) at the test
point. Keep that orientation for all derivatives, including at
\(h=1/2\). Put
\[
 x=2h-1,\quad y=\ell+1-3h,\qquad
 t=\log K,\quad \tau=\log[K/(ah)],\quad P=\log K_{\rm aff}.
\]
The [slope domain](../../../ADS_PENCIL.md) has \(0\le x<1,y>0\).
In these variables \(\tfrac32 F_1=\tau-\sqrt2 P\), and
\[
 P=\text{constant}+\sum_{i=1}^6\log(\ell+c_i)-6\log\ell,\quad
 c=(-1/2,1-3h,3h-2,1,1-3h/2,3h/2-1/2).
\]
All six factors are positive. Their shifts sum to zero, so
\(P_\ell>0\) by strict convexity of the reciprocal.

## Every non-affine profile has length greater than 3/5

Use the [reduced equations](../../../UNIFORM_SHOT.md) in the volume
coordinate \(v\) from 0 to \(\ell\), with \(Q_{vv}=6G-2\).
Set \(u=v/\ell\), \(q=Q/\ell\), \(D=G_{vv}\), \(f=u(1-u)\).
Primes in this section denote \(u\) derivatives. Then
\[
 \int_0^1G\,du=\frac{2\ell-1}{6\ell},\quad
 q''=\ell(6G-2),\qquad (q^3D'/G)'=-10\ell q^2D.
\]
The last flux vanishes at both regular endpoints. Integrating
and testing against \(D\) gives
\[
 \int q^2D=0,\qquad E=\int q^3(D')^2/G=10\ell\int q^2D^2>0
\]
by non-affinity. Suppose \(\ell<1\). The Dirichlet Green
kernel \(\min(u,s)(1-\max(u,s))\) is bounded by \(f(u)\).
Subtracting its integral against \(6\ell G\) from \(\ell f\)
therefore gives
\[
 (1-\ell)f\le q\le\ell f .
\]
Put \(I(u)=\int_0^u q^2\) and \(J_0(u)=\int_u^1q^2\).
The weighted variance identity and
\((D(t)-D(s))^2\le E\int_s^t G/q^3\) give
\[
 \int q^2D^2
 =\frac{\int_{s<t}q(s)^2q(t)^2(D(t)-D(s))^2\,ds\,dt}{\int q^2}
 \le E\int_0^1 \frac{G}{q^3}\frac{I J_0}{I+J_0}\,du.
\]
The last fraction increases in each argument. Replacing \(q\) by
\(\ell f\) **inside the fraction** bounds it above by
\[
 \ell^2 f^3\frac{10+15f+36f^2}{30}\le \tfrac8{15}\ell^2 f^3 .
\]
Thus the last integral is finite. Dividing by \(E\), using the
lower bound on \(q\) and integrating \(G\) gives
\[
 1<\frac89\,\frac{\ell^2(2\ell-1)}{(1-\ell)^3} .
\]
The strict inequality uses \(G>0\) and \(f<1/4\) off the midpoint.
On this interval the right side increases from zero at \(\ell=1/2\) and is one at
\(\ell=3/5\). This proves the length bound.

In fact the left side improves to **\(n+1\)** at order \(n\).
By [interlacing](hessian_census.md#3-interval-treatment-of-the-differential-equations),
\(D\) has \(n+1\) interior zeros. Restrict \(D\) to each of its
\(n+2\) nodal intervals, extending by zero elsewhere. The energy
identity holds for every linear combination of these continuous,
piecewise smooth restrictions by integration by parts on each
interval. The zero-mean subspace with weight \(q^2\) has dimension
\(n+1\). Choose an orthonormal basis \(D_i\) there for this weight.
Then \(q^{3/2}D_i'/\sqrt{10\ell G}\) are orthonormal in ordinary
\(L^2\) by polarization. Applying Bessel's inequality to
\(\mathbf 1_{[s,t]}\sqrt{G/q^3}\) for \(0<s<t<1\) gives
\[
 \sum_i (D_i(t)-D_i(s))^2\le10\ell\int_s^t G/q^3 .
\]
Sum the variance identities to obtain the claimed improvement.
At order four this gives \(\ell>137/200\), since the right side
at \(137/200\) is \(11111248/2250423<5\). The
[spectral phase proof](four_length.md) strengthens this at all
\(n\ge4\) to \(\ell>3/2+(a-h)^2/4\).

## A supporting plane even at a singularity

**Theorem.** On the open convex domain
\(0<h<1,\ \ell>\max(3h-1,2-3h,3/5)\), the function
\[
 R(\ell,h)=\big[K_{\rm aff}(\ell,h)(ah)^\beta\big]^{1/2}
\]
has negative definite Hessian for every \(7/10\le\beta\le71/100\).
For the larger domain without the restriction \(\ell>3/5\), the
same holds with exponent \(1/3\) for every \(1/4\le\beta\le2\).
On that larger domain the exponent \(1/3\) cannot be increased, and at this exponent
\(\beta=2\) is the largest possible upper endpoint. The proof by
exact polynomial inequalities is below.

Indeed, for sharpness at \(h=1/2,\ \ell=1/2+\epsilon\), exactly
three factors vanish linearly. Raising the product to a power
greater than \(1/3\) gives a positive function that is \(o(\epsilon)\).
This is incompatible with concavity on a line approaching a boundary
value of zero. Taking \(h=1-\epsilon,\ y=\epsilon\) on another
straight line, exactly one factor vanishes linearly and the power
of \(\epsilon\) in \(R_\beta\) is \((1+\beta)/3\). This gives the
second restriction. No claim of optimality is made for \(1/4\).

Take the square root, \(\beta=1/\sqrt2,\ Z=K^{1/(2\sqrt2)}\). Then
\(F_1=(4\sqrt2/3)\log(Z/R)\). At a local maximum, every nearby
match with a different projected triple obeys
\[
 \boxed{\widehat\ell>
 \ell+\frac{2}{ZP_\ell}(\widehat Z-Z)
 -\frac{P_h-x/(\sqrt2 ah)}{P_\ell}(\widehat h-h).}             \tag{*}
\]
In fact \(\widehat Z/Z\le\widehat R/R\), and the tangent plane
to \(R\) strictly exceeds \(\widehat R\) if \((\ell,h)\) changes.
If those two variables agree, a different triple forces
\(\widehat Z<Z\). This proves the strict lower supporting plane
without any condition on matching rank. A global maximum on a
[detached component](hessian_tilt.md#1-why-this-is-still-a-test-for-detachment)
must pass this test against **every** other projected point on the
component. Thus such a projection has an exposed point on its lower
convex hull, with the two slopes of the plane prescribed by the
point itself.

If \((Z,h)\) are coordinates, differentiating
\(R(\ell(Z,h),h)-(R_*/Z_*)Z\) at its minimum at the starred
point gives
\[
 R_\ell D^2_{Z,h}\ell
 \ \succeq\ -D^2R[d\ell,dh]^2\ \succ\ 0 .
\]
For strict definiteness, \(R_\ell>0\) and
\(\ell_Z=2/(ZP_\ell)>0\) make the change of tangent coordinates
invertible. Failure of strict convexity in these coordinates
therefore excludes a maximum.

## First derivatives

At a local maximum on **any two-sided differentiable matching
curve** the chain rule requires
\[
 \dot\ell=A\dot\tau+B\dot h,\qquad
 A=\frac{1}{\sqrt2 P_\ell}>0,\quad B=-\frac{P_h}{P_\ell}.
 \tag{1}
\]
For each fixed \(0<x<1\), the required **logarithmic** length
response \(B/\ell\) decreases strictly as \(\ell\) increases.
Its range is exactly
\[
 \boxed{\frac{6x}{1+3x^2}<\frac B\ell<\frac{6}{1+3x}.}
 \tag{2}
\]
Thus a prescribed logarithmic response at a given unequal slope
ratio can be stationary for at most one length. The width of (2)
is \(6(1-x)/[(1+3x)(1+3x^2)]\). At \(x=0\), \(B=0\).
The lower bound in (2) implies the lower bound below by
\(\ell=y+(1+3x)/2\). The upper bound below uses a separate check.
\[
 x(3+\tfrac32 y)\ \le B < 3+2y .
\]
The left inequality is strict for \(x>0\). For \(h\ge4/5\),
\[
 \boxed{ A>y/\sqrt2,\qquad
         3+\tfrac32 y < B < 3+\tfrac32 y+(1-x)y.}          \tag{3}
\]
Thus if \((t,h)\) are coordinates, any stationary point needs
\[
 \ell_t=A,\qquad
 (\partial_h\ell)_\tau=(\partial_h\ell)_t-\frac{x}{ah}\ell_t=B .
\]
In particular at \(h\ge4/5\) the stationary value of
\((\partial_h\log y)_\tau\) must lie between \(3/2\) and
\(3/2+2a\). This test has no \(1/y\) angular coefficient in the
unnormalized formulation (3).

On a smooth matching surface, the
[maximizing tangent calculation](structural_slope.md#1-the-two-variables-and-the-maximizing-tangent)
applied with \(\Phi=\tfrac23(\sqrt2 P+\log(ah))\) gives a tangent
with \(d\ell=1,\ dh=0,\ dt=\sqrt2 P_\ell>0\). Thus \(d\tau\ne0\)
at stationarity. Either \((\tau,h)\) are coordinates or \(dh=0\)
on the full tangent plane, since dependence would make \(dh\)
a multiple of \(d\tau\) and that multiple vanishes. In both cases
there is a smooth curve at fixed \(\tau\).

## Curvature

Along any twice differentiable matching curve at fixed \(\tau\)
through a local maximum one needs
\[
 \ddot\ell-B\ddot h\ \ge\ C_0\dot h^2,\quad
 C_0=\frac{1}{P_\ell}\sum_i\frac{(c'_i-c_i B/\ell)^2}{(\ell+c_i)^2}
    > \left(\tfrac23+3(1-x)\right)y .                      \tag{4}
\]
Indeed \(P\) must have a minimum on this curve. Its first derivative
vanishes, so \(\dot\ell=B\dot h\). Differentiating the logarithms
gives the identity
\[
 -D^2P[d\ell,dh]^2=
 \sum_i\frac{(c'_i dh-c_i\,d\ell/\ell)^2}{(\ell+c_i)^2}
 +2\frac{d\ell}{\ell}\,dP .
\]
This proves the first inequality of (4). In a regular chart it
requires \((\partial_h^2\ell)_\tau\ge C_0\). At a slope fold with
\(\dot h=0\), the test still requires \(\ddot\ell\ge B\ddot h\).

For a simultaneous two-direction test use
\(\Psi=P+\log(ah)/\sqrt2\) and \(J=a^{-2}+h^{-2}\).
On the full slope domain there is the strict quadratic form bound
\[
 \boxed{-D^2\Psi \ \succ\ \ell^{-4} d\ell^2 +\tfrac12 J\,dh^2 .} \tag{5}
\]
Since \(\tfrac32F_1=t-\sqrt2\Psi\), a local maximum in a regular
\((t,h)\) chart requires
\[
 P_\ell D^2_{t,h}\ell\ \succ\
       \ell^{-4}(\ell_t\,dt+\ell_h\,dh)^2+\tfrac12 J\,dh^2 .
 \tag{6}
\]
The right side is positive definite by (1). Thus a nonpositive
eigenvalue of the length Hessian excludes a maximum. In a general
curve parameter, (6) takes the form
\[
 P_\ell(\ddot\ell-A\ddot t-(B+xA/(ah))\ddot h)
       \ \ge\ \ell^{-4}\dot\ell^2+\tfrac12 J\dot h^2 ,
\]
strict when \((\dot\ell,\dot h)\ne(0,0)\). This follows directly
from the second derivative of \(t-\sqrt2\Psi\). The curve tests
also apply to any available two-sided smooth curve through a singular
match, without asserting there are enough such curves to test it.

## Exact coefficient checks

The [driver](four_analytic.py) uses rational arithmetic with
\(f_i=\ell+c_i,\ w=\prod_i f_i,\ v_i=w/f_i,\ d_i=c'_i\).
Write \(p=\ell\sum_i v_i-6w=\ell wP_\ell\) and
\(r=\sum_i d_i v_i=wP_h\). For (2) it checks
\(r_y p-rp_y>0\) at \(x>0\), giving strict decrease of
\(-r/p=B/\ell\). At \(y=0\), \(p=\ell\prod_{i\ne2} f_i>0\)
for \(x>0\), and \(6p+(1+3x)r=0\). For \(y\to\infty\),
\(p\) has degree four with leading coefficient \(15(1+3x^2)/8\),
while \(6xp+(1+3x^2)r\) has degree below four. This proves the
two limiting values in (2). At \(x=0\) reflection gives \(B=0\).
The remaining first derivative bounds follow by clearing the positive
denominators in \(B=-\ell r/p\) and \(A=\ell w/(\sqrt2 p)\).
For (4), put
\[
 N=\sum_i((d_i p+c_i r)/f_i)^2,\qquad C_0=\ell w N/p^3 .
\]
The divisions inside the sum are exact since the terms involving
\(v_i\) in the numerator combine to \(d_i f_i v_i\) and every
\(v_j\) for \(j\ne i\) contains \(f_i\). The driver checks positivity
of \(\ell(w/y)N-(2/3+3(1-x))p^3\).

For the concavity theorem and (5) define
\[
 L=\ell^2\sum_i v_i^2-6w^2,\quad C=\sum_i d_i^2 v_i^2,\qquad
 D=\ell^2\sum_{i<j}(d_i-d_j)^2(w/(f_i f_j))^2-6C .
\]
Here \(L=-\ell^2 w^2 P_{\ell\ell}\), \(C=-w^2 P_{hh}\) and
\(D=\ell^2 w^2\det(-D^2P)\) by expansion. Let
\(H=(1-x^2)^2\), so \(JH=8(1+x^2)\).
For \(R=e^{\alpha\Psi_\beta}\) put \(\Psi_\beta=P+\beta\log(ah)\). Then
\[
 -D^2R/(\alpha R)=-D^2\Psi_\beta-\alpha d\Psi_\beta^2 .
\]
This matrix is concave in \(\beta\) in the quadratic form order,
so checking the two endpoints suffices. For \(\alpha=1/3\), the
\(\ell\ell\) entry is strictly positive. Indeed, with \(s=1/\ell\),
\(P_s=\sum_i c_i/(1+s c_i)<0\), and at most three terms
are negative. The sum of their absolute values exceeds \(-P_s\).
Cauchy–Schwarz gives \(-P_{ss}>P_s^2/3\). The change of variable
contributes the additional positive term \(-2s^3 P_s\) to
\(-P_{\ell\ell}\).

To check the determinant, apply the matrix to the basis scaled by
\(\ell,1-x^2\) and multiply by \(w^2\). The result is
\[
 \begin{pmatrix}
 L & \ell(1-x^2)\sum_i d_i v_i^2\\
 \ell(1-x^2)\sum_i d_i v_i^2 & C H+\beta JH w^2
 \end{pmatrix}
 -\alpha\binom{p}{u_\beta}(p,\ u_\beta),
 \qquad u_\beta=(1-x^2)r-4\beta x w .
\]
The driver divides this determinant by \(w^2\) exactly and checks
strict positivity of the quotient. For \(\alpha=1/3\) it tests
\(\beta=1/4,2\). For \(\alpha=1/2\) it tests both the leading
entry and the quotient at \(\beta=7/10,71/100\), on each of
\(0\le x<3/50,\ 3/50\le x<3/10,\ 3/10\le x<1\).
Only the central interval \(0\le x<3/50\) uses the length bound,
substituting \(y=Y+1/10-3x/2\) with \(Y=\ell-3/5>0\).

Finally for (5), the determinant of
\[
 -D^2P-\ell^{-4}d\ell^2+\tfrac18 J\,dh^2
\]
multiplied by \(\ell^4 w^2 H\) equals the checked polynomial
\[
 \ell^2(DH+JH L/8)-CH-JH w^2/8>0 .
\]
The \(hh\) entry is positive, so this matrix is positive definite.
Now \(1/\sqrt2-1/8>1/2\) gives (5).

Each polynomial test on \([b,c)\) uses \(x=(b+cu)/(1+u)\),
\(\ell=y+(1+3x)/2\).
Multiplying by \((1+u)^{\deg_x}\) gives nonnegative coefficients
in \(u,y\) (or \(u,Y\)), with a positive coefficient independent of \(u\)
when the left endpoint is included. This proves strict positivity
for \(u\ge0,y>0\), with \(u>0\) for the strict lower bound in (2).
The checks are outside Lean.

## Discrete order-four diagnostic

Using the [stored census](../../census_roots.csv.gz) and
[two-ended shooting differential](hessian_census.py), the driver
fits \(d\ell=A_{\rm obs}\,d\tau+B_{\rm obs}\,dh\) on the approximate
tangent plane. It uses two right singular vectors and cross-checks
by selecting four matching rows with pivoted QR. On all 6,708
order-four rows, both methods give the same counts.

| Test | Rows |
|---|---:|
| \(B_{\rm obs}<3x\) | 6,673 |
| \(B_{\rm obs}>3+2y\) | 34 |
| Inside the closed interval | 1 |
| Inside and \(A_{\rm obs}>0\) | 0 |

The minimum of \(\max(-A_{\rm obs},3x-B_{\rm obs},B_{\rm obs}-3-2y)\)
was \(0.08590\). The largest matching residual was about
\(4.1\cdot10^{-12}\), the largest coordinate condition number
about \(9.1\cdot10^5\), and the two fits differed by at most
\(8.0\cdot10^{-8}\) and \(2.1\cdot10^{-5}\), respectively.
Both fits use the same numerical integration. These are floating-point
observations at separated samples. They give no continuous coverage,
exclude no unsampled critical point and do not resolve order four.

Run the exact checks with SymPy. The optional survey also uses
NumPy, SciPy and a C++17 compiler.

~~~sh
python3 -B research/detached/general/four_analytic.py
python3 -B research/detached/general/four_analytic.py --survey
~~~
