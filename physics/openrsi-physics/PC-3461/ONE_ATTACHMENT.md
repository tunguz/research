# Order one · Attachment from the variance of the warp

Take regular non-affine profiles on \([-1,1]\), ordered axes,
\(\Lambda=-1,c=1\). Write \(\langle\cdot\rangle\) for the mean in
\(dx/2\), \(b=5/26,\ m=7/26,\ q=3m\). Define
\[
 E=(G/m-1)/b=h+N,\qquad h=\langle E\rangle,\qquad
 n_*=\|N\|_2=\operatorname{sd}(G)/(bm).
\]
Here \(h\) is a volume mean, unrelated to the proper-length parameter.

**Theorem.** If \(n_*\le.085\), the profile has a path of its own
sign to Kerr, with only the limiting point affine. This holds at
**all** angular levels. Thus every profile of a detached component
of order one must satisfy
\[
 \operatorname{sd}(G)>.085bm>.0044,\qquad
 \max G-\min G>.0088 .
\]
For \(K\ge L_1=K_1(1-.002b^2)\), §4 proves the stronger
threshold \(n_*\le.175\) for membership in the [upper disk](ONE_DISK.md),
including affine resonances. The [global comparison](ONE_COMPARISON.md)
now removes this upper-level restriction on the variance. The first
threshold still applies below \(L_1\).

## 1. A mean estimate without an angular bound

The first step is to rule out profiles close to a *different*
constant in mean square. Suppose \(n_*\le.085\). Write
\[
 A=1-x^2,\quad Q=b A H,\qquad H=1-qh+\nu,\quad (A\nu)''=2qN.
\]
The [Dirichlet estimates](ONE_DISK.md#2-operator-bounds) give
\(\|\nu\|_\infty\le qn_*/\sqrt3<.04\) and
\(\|\sqrt A H'\|_\infty<.08\). The regularity of both axes gives
\(H>0\) on the closed interval, with no prescribed lower bound.

The [mode index](WARP_CROSSING.md#1-an-exact-spectral-comparison)
says that the form for the divided mode has one negative direction
and one zero mode. Equivalently it is nonnegative on the subspace
vanishing at the interior mode zero, and nonpositive on the span
of the two nodal pieces. Substitute \(W=H^{-3/2}p\) in
\(\langle (AH)^4 W'^2-(8+28m E)(AH)^3 W^2\rangle\).
Normalize \(\langle A^3p^2\rangle=1\), put
\(D=\langle A^4p'^2\rangle\), and expand. The result is
\[
 (1-qh)D-8-28mh+
 \left\langle A^3\left[A\nu p'^2-3AH'pp'
       +\tfrac94 A(H')^2p^2/H-28m Np^2\right]\right\rangle .       \tag{1}
\]

For any such real \(p\), writing \(B=\langle A^2p^2\rangle\) gives
\[
 \langle A^4(p'-3xp/A)^2\rangle=D+12-9B,\quad
 \sup A^3p^2\le2\sqrt{B(D+12-9B)}\le (D+12)/3 .
\]
Indeed integrate by parts in the first identity. For the second,
twice the maximum is bounded by the total variation since both
endpoint values vanish. Use Cauchy–Schwarz on the derivative.
This applies also to the continuous piecewise smooth nodal tests.
The error in (1) excluding the nonnegative square is bounded by
\[
 C(D)=.04D+.24\sqrt D+.642\sqrt{(D+12)/3}.
\]
In particular \(C(8)<2.67\).

If \(h\le-.2\), choose a nonzero linear combination of the nodal
pieces with \(\langle A^3p\rangle=0\). The first nonconstant
Jacobi eigenvalue is 8, so \(D\ge8\). Since \(C(D)/D\) decreases
and \(8q+28m=14\), (1) is bounded below by
\(2.8-C(8)+(1-C(8)/8)(D-8)>0\), a contradiction.

If \(h\ge.2\), use \(p\) linear, vanishing at the interior mode
zero. Now \(D\le8\), and \(1-qh>0\) by integrating \(Q''\) and
using the inward slopes. The main part of (1) is at most \(-14h\).
For \(h\le.7\), \(H>.39\), so the entire form is at most
\(-2.8+C(8)+(9/4)(.08)^2/.39<0\). We treat the remaining case
separately since an axis slope might be very small.

## 2. Uniform estimate when the radial function is small

Let \(M(x)\) be the larger of the two one-sided maximal averages
of \(|N|\) over intervals with endpoint \(x\) in the volume interval.
Then \(\|M\|_2\le\sqrt8\,n_*\). For completeness, for the right
maximal function \(M_+\), the set \(M_+>t\) consists of intervals
on which a primitive of \(|N|-t\) lies below its future maximum.
That running maximum is constant on each such interval, with
equality to the primitive at the right endpoint and at least
the primitive at the left. Hence \(t|\{M_+>t\}|\le
\int_{\{M_+>t\}}|N|\). Integration in \(t\) and Cauchy–Schwarz give
\(\|M_+\|_2\le2n_*\). Reverse the interval and add squares.

At any interior \(x\), take the direction in which \(H'\) gives
decrease. At distance \(s\) in that direction write the new point
as \(y\). Apply Taylor's formula to \(A(y)(H(y)-H(x))\), whose
second derivative is \(2qN(y)+2\nu(x)\). This gives
\[
 0\le A(y)H(y)\le H(x)A(y)-s A(x)|H'(x)|+
                   s^2(qM(x)+|\nu(x)|).
\]
For the integral term use the bound \(M(x)\) on all initial
averages and integrate once more. At the endpoint \(A(y)=0\), so
the minimizing \(s=A(x)|H'(x)|/[2(qM(x)+|\nu(x)|)]\) is available.
If the denominator vanishes the derivative is zero. Since \(A(y)\le1\),
\[
                   A^2(H')^2/H\le4(qM+|\nu|).
\]
For the normalized linear test, \(\sup A^2p^2\le
\sup (35/16) A^2(1+9x^2)<4.01\) by the two orthonormal polynomials,
and \(\langle A^2p^2\rangle\le1.5\) by integration. Thus
\(\|A^2p^2\|_2<2.46\) and the square in (1) costs at most
\(9(q\sqrt8\,n_*+.04)2.46\). With \(C(8)\) this is below \(14(.7)\).
The form is strictly negative for \(h\ge.7\), again impossible.
We have proved \(|h|<.2\) uniformly.

## 3. Capture and a path to the affine resonance

Use the [order-one bilinear system](ONE_DISK.md#1-a-bilinear-system-directly-in-the-volume-coordinate)
and its operator table, with \(s,z\) the tilt and mode parameters.
The complementary operator on modes perpendicular to \(p_{43}\)
has norm at most \(3.05n_*+2.21|h|<1\), so the resonant coefficient
cannot vanish. Normalize it to 1. Write \(a,c,v\) for bounds on
\(|h|,\|X\|,\|w-p_{43}\|_3\). Start with
\[
 a=.2,\quad c=1,\qquad v=1.3 n_* /(1-3.05 n_*-2.21a).
\]
For the first pass, the radius bound below gives \(n_*+r<1\)
so that \(\|X\|\le\|N\|+\|L\|<1\) before the first update of \(c\).

Use the following upper estimates, retaining a previous bound when
smaller. The radius \(r\) bounds \((s^2+z^2)^{1/2}\) since
\(E_1=s,\ E_4=z(1+bR_4)\) and
\(|bR_4|\le b\sqrt{9/2}\sqrt{(a^2+n_*^2)(1+v^2)}\).
\[
 \begin{aligned}
 a&\gets .54n_*+1.4n_* v,\\
 r&=n_*/(1-.41\sqrt{(a^2+n_*^2)(1+v^2)}),\\
 c&\gets r[\min(1.3 n_*,.56r+1.3c)+.193a+
                  (\min(4n_*,1.8r+4c)+2.3a)v],\\
 a&\gets .1308r+.54c+1.4n_* v,\\
 v&\gets .754r+1.3c+(\min(3.05n_*,1.8r+3.05c)+2.21a)v .
 \end{aligned}
\]
These follow by applying the table to either \(N\) or \(L+X\)
in each bilinear term. Twelve passes give \(a<.063,\ v<.195,\
c<.022,\ r<.089\). This places the original solution in the unique
chart of radius .11. With \(n_*\le.072\) the radius is below .075.

At every real radius up to .089 the order-one degree-50 polynomial
for \(\Phi=(K/K_1-1)/b^2\) is bounded by 1 and its remainder by
\(1000001(.089/.11)^{51}\), by the [jet estimate](ONE_DISK.md).
Multiplying the sum by \(b^2\) gives less than 1. Thus \(K>0\)
on the radial segment to the seed. The chart proves admissibility,
and scaling both coordinates toward zero preserves the sign of
\(z\) until the seed. This proves attachment. At radius below .075
and \(K\ge L_1\) the annulus exclusion puts the profile in the upper
disk. The oscillation claims follow by bounding standard deviation
by half the range. Run the [rational checks](one_attachment.py)
with Python 3 and assertions enabled. The chart and its estimates
are inputs, and this argument is outside Lean.

## 4. A stronger variance bound for upper levels

**Theorem.** On the entire superlevel \(K\ge L_1\), including
affine resonances, \(n_*\le.175\) suffices for membership in
the attached disk. Every outside competitor therefore satisfies
\[
 \operatorname{sd}(G)>.175bm>.00906,\qquad
 \max G-\min G>.01812 .
\]

Write \(n=.175\) for the norm budget in this section only.
We first show that \(n_*\le n\) implies \(h<.107\), regardless
of \(K\). As in §1 take the linear test vanishing at the mode
zero in (1). Use the orthonormal basis \(p_{33},p_{43}\) in
weight 3, with real coefficients \(a_3,a_4\) satisfying
\(a_3^2+a_4^2=1\). Then \(D=8a_4^2\).
The part in brackets in (1) linear in \(N\) has matrix entries
\[
 T_{ij}=\left\langle A^3\left(A\nu p_{i3}'p_{j3}'
       -\tfrac32 A\nu'(p_{i3}p_{j3})'
       -28m N p_{i3}p_{j3}\right)\right\rangle .
\]
Their absolute values are bounded by \(n\) times \(6,5.19,7.52\)
for \(ij=33,34,44\), respectively. To verify this apply each
functional to the orthonormal Legendre inputs of degrees 1 through
\(i+j\) and sum the squares. The exact sums are
\(2602684/72501,\ 649544/24167,\ 23198756/410839\), respectively.
Higher inputs vanish. Indeed for degree
\(k\ge2\) the response to \(\phi_k\) is \(2qA\phi_k''/k_{k2}^2\)
as in [the disk proof](ONE_DISK.md#2-operator-bounds). After
integrating the \(\nu'\) term by parts, the tests against
\(A^2\phi_k''\) have degree at most \(i+j-2\). The remaining
term tests \(\phi_k\) against a polynomial of degree at most \(i+j\).
The estimates extend by the Dirichlet bounds and density.

Suppose \(h\le t\), starting with \(t=1/q\). Let \(a=.467n\),
so \(\|\nu\|_\infty<a,\ \|\sqrt A H'\|_\infty<2a\).
The sum of the main part of (1) and the linear error is at most
\(-14h+\lambda_{\max}(M_t)\) by testing on \((|a_3|,|a_4|)\),
where
\[
 M_t=\begin{pmatrix}
 6n-8(1-qt)&5.19n\\5.19n&7.52n
 \end{pmatrix}.
\]
On the first pass bound the square term by
\(C=9(q\cdot2.83n+a)2.46\) from §2. On each subsequent pass
\(1-qt>a\), so use \(C=9a^2/(1-qt-a)\). By nonnegativity of
the test, update \(t\) to an upper bound on
\((\lambda_{\max}(M_t)+C)/14\). Four passes give \(h<.107\).

It remains to exclude \(.0196<h<.107\), since the [upper disk
confinement theorem](ONE_CAPTURE.md) handles all \(h\le.0196\).
This step uses the mean Taylor polynomial alone. Set \(H_0=.107\),
\[
 v_*=\frac{1.08n}{1-3.05n-2.21 H_0},\qquad
 u_* = .408\sqrt{(n^2+H_0^2)(1+v_*^2)} .
\]
By the [sharper columns](ONE_CAPTURE.md#2-sharper-columns-of-the-volume-operators)
the complementary mode has norm at most \(v_*\) and
\(|b R_4|\le u_*\). Here we keep the mean out of the centered norm
in the first estimate and include it in the second. Thus
\(\rho\le n/(1-u_*)<.20\).

Apply the [residual comparison](ONE_CAPTURE.md#4-comparing-to-any-real-solution)
with centered bound \(n\), mean bound \(H_0\), mode bound \(v_*\),
fourth coefficient correction \(u_*\), and radius .20. The
degree-34 residuals there are valid up to .25. In particular, the
initial budget for \(\|X\|\) uses only the centered coefficients,
and the three rows for differences use the mean separately.
The new check takes 53 leaves to prove the multiplier bounds.
It makes no assumption that a candidate is inside the small chart.
We obtain \(|h-\bar h|\le2\cdot10^{-18}\).

The degree-34 Taylor polynomial \(\bar h\) has linear term
\(\ell z,\ 0<\ell<.1308\), and quadratic part at most
\(-.284z^2\). The sum of absolute normalized coefficients of
degrees 3 through 34, weighted by \(.20\) to the respective
degree, is less than .002. Completing the square gives
\[
 h\le .1308^2/(4\cdot.284)+.002+2\cdot10^{-18}<.0196 ,
\]
a contradiction. Run [the additional check](one_variance.py) with
python-flint and assertions enabled, together with [the residual
checks](one_capture.py). See the [replay](one_variance_replay.txt).
The [Lean proof](LEAN_PROJECTION.md#7-order-one-and-two-rational-certificates)
checks the scalar variance argument and an independent subdivision
for this residual comparison under explicit hypotheses.
