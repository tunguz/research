# A wider global transition interval at order two

The [phase moment proof](TWO_MOMENT.md) now extends both counting
tables through \(K_2(1-b^2/80)\).

Use ordered axes on \([-1,1]\), with \(\Lambda=-1,\ c=1\). Define
\[
 b=5/41,\quad m=12/41,\quad q=3m=1-b,\quad
 \alpha=2-2m,\quad\beta=2-4m,\quad K_2=m^3\alpha^2\beta,\quad
 L=K_2(1-b^2/200)=\frac{332211039552}{7984925229121}.
\]

**Theorem.** Over \(K\ge L\), the entire order-two space, completed
by affine resonances, is a closed disk. Its only angular critical point
is the homogeneous maximum at \(K_2\). Each \(L\le K<K_2\) gives a
circle with two affine marks. Removing the marks gives two open arcs,
one per sign of \(G'''(-1)\), exchanged by reflection. There are no
non-affine profiles of this order at \(K\ge K_2\). Every detached
order-two component is confined to \(K<L\).

At each of these lower levels on the disk, put
\(J=\log(k_R/k_L)\) for the log ratio of the inward slopes of \(Q\),
\(r_a>0\) for its positive affine value and \(r_*\) for its maximum
on the circle. Then \(r_*>r_a\), and the non-affine counts are

| Prescribed \(\lvert J\rvert\) | Count | First-axis signs |
|---|---:|---|
| Below \(r_a\) | 2 | One each |
| Equal to \(r_a\) | 1 | \(-\operatorname{sgn} J\) |
| Between \(r_a\) and \(r_*\) | 2 | Both \(-\operatorname{sgn} J\) |
| Equal to \(r_*\) | 1 | \(-\operatorname{sgn} J\) |
| Above \(r_*\) | 0 | |

The width \(K_2-L\) exceeds 500,000 times the [previous order-two
width](LOW_EVEN.md), since \(1-\exp(-10^{-8}b^2)<10^{-8}b^2\).
It is still only about \(3.094\cdot10^{-6}\) in absolute \(K\).
The proof below gives no classification at \(K<L\).

## 1. Three successive retained entropy bounds

Use the mean \(\langle\cdot\rangle\) in \(dx/2\), and let
\[
 E=(G/m-1)/b,\quad h=\langle E\rangle,\quad
 \delta=b^2/200,\quad \eta=1-K/K_2,\quad
 c_b=(5+4b)/((2+b)(1+2b)).
\]
By [order-two rigidity](ORDER_TWO.md), \(0\le\eta\le\delta\).
For the variables
\[
 f=\log(1+bE),\quad v=\log(P/(G\alpha)),\quad
 u=3f+v,\quad \zeta=-3f-2v,\quad T=e^\zeta,\quad
 S_0=3R(f)+2R(v)+R(\zeta),\quad R(y)=e^y-1-y,
\]
the [mean identities](LOW_EVEN.md#1-stronger-entropy-certificates) give
\[
 (1-\eta)\langle T\rangle=1-4mbh/\beta,\qquad
 \langle S_0\rangle=3c_b b^2h+\eta\langle T\rangle .
\]
Replacing \(\zeta\) by \(\zeta+\log(1-\eta)\) gives mean
\(3c_b b^2h-\log(1-\eta)\ge0\). Thus
\(h\ge-\delta/((1-\delta)3c_b b^2)>-.001\) and
\(\langle T\rangle<1.001\).

Use the phase coordinate of [ORDER_TWO §1](ORDER_TWO.md#1-a-common-phase-coordinate)
and denote its squared inverse length by \(H_p=(\pi/\ell)^2\).
Here \(L>26/625\) suffices for the [lower phase bound](ORDER_PHASE.md#3-verification-of-the-phase-inequality)
and [product bound](ORDER_LENGTH.md). In particular \(H_p\ge .4b\).
For the upper bound put \(a=1-bc_b\). Since
\((1-\delta)^{-1/3}<1+\delta/2\) and \(bh>-1\),
\(m\langle G^{-1}\rangle\le1-abh+\delta\).
The [averaging proof](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
therefore gives
\[
 H_p/b\le1+\frac qb\left[
 \frac{(1-a)(32/(3\pi^2)-1)}{(1+\sqrt a)^2}
 +\frac{\delta}{1-a}\right]<1.05 .
\]
Consequently the same initial box applies, including \(|w|<7\),
\(-1<bE<29/12\) and \(u<16/25\). Here
\(X=-\cos(\sqrt{H_p}\int_{-1}^x Q^{-1/2})\),
\(t=dx/dX\) and \(w=(1-X^2)(\log t)'_X\).

The [retained matrix argument](DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound)
gives the following estimate on each indicated box, with successively
larger weights \(d\).
\[
 d\langle S_0\rangle\le\eta\langle j(X)T\rangle,\qquad
 j=-\beta B_{\rm adj},
\]
where \(B_{\rm adj}\) is polynomial B in [the original algebra](verify_order_two.py).
Indeed the trial polynomial through both nodes gives a nonpositive
direction for the integrated negative energy. The change from the
provisional to actual angular term in that direction is exactly
\(-\eta jT\) times its positive diagonal weight. Subtract
\((3d,2d,d)\) from the three remainder coefficients before the interval
tests and divide by the sum of the weighted squared coefficients as
in [LOW_EVEN §1](LOW_EVEN.md#1-stronger-entropy-certificates).
The [verifier](two_disk.py) reruns the original algebra, tests
\(j<60\) and proves the reduced matrix inequalities. Only the last
phase block is needed for the last two rows, both lying in
\(.70b\le H_p\le1.05b\).

| \(d\) | Phase range in addition to the initial box | \(\lvert w\rvert\) at most | Interval visits |
|---:|---|---:|---:|
| .75 | All | 7 | 6,682,610 |
| 5 | \(H_p-b\ge-.032\) | 1.125 | 215,012 |
| 12 | \(H_p-b\ge-.013\) | .39 | 240,804 |

### Converting entropy back into a phase box

For \(C\ge\langle jT\rangle\) put \(s_0=C\delta/d\), so
\(\langle S_0\rangle\le s_0,\ h\le s_0/(3c_b b^2)\).
We use the [pointwise entropy estimates](ONE_WIDE.md#2-two-bounds-from-entropy),
whose proof works here since \(u<1\). Specifically
\(S_0\ge11u^2/32\) and
\(\langle u\rangle\le(3-m/(1-m))bh\). Concavity of \(u\) in \(x\)
therefore gives
\[
 \max u\le 3b h_*+\sqrt{96s_0/11}=U
\]
for each indicated \(|h|\le h_*\).
The verifier checks \((1-U/128)^{-128}<A_*<B_*^2\) and
\[
 B_*(Y^2-A_*)^2-3A_*^2(Y-1)^2(Y-B_*)>0\qquad(Y\ge B_*)
\]
by rational root counting. Thus with \(Y=1+bE,\ Z=e^u/Y^2\),
\[
 S_0=\frac{3b^2E^2+(2Z+1)(1-Z)^2/Z^2}{Y}
       \ge 3b^2 E^2/B_*,\qquad
 \|E\|^2\le B_*s_0/(3b^2)<n_*^2 .
\]

Set \(A=1-x^2,\ Q=bA(1+\nu)\). Then
\((A\nu)''=2qE\) with zero Dirichlet data.
The [centered Green kernel estimates](ONE_DISK.md#2-operator-bounds)
give
\[
 \|\nu\|_\infty\le q(h_*+n_*/\sqrt3)<D,\qquad
 \|\sqrt A\,\nu'\|_\infty\le2q n_*/\sqrt3 .
\]
In particular \(|H_p/b-1|\le D\).
Write \(x=-\cos\theta,\ X=-\cos\phi\), and let
\(a_1=d\theta/d\phi=\sqrt{b(1+\nu)/H_p}\).
If \(\xi^2>(1+D)/(1-D)\), both \(a_1\) and its reciprocal are
in \([1/\xi,\xi]\). Comparing distances to both endpoints gives
\(\sin\phi/\sin\theta\le\xi\) by concavity of sine, and
\(\lvert\phi-\theta\rvert/\sin\theta\le(\xi-1)\pi/2\).
Since \(t=a_1\sin\theta/\sin\phi\),
\[
 \begin{aligned}
 w&=\sin\phi\,\partial_\theta a_1+
   (a_1-1)\cos\theta\,\frac{\sin\phi}{\sin\theta}
    +\frac{\sin(\phi-\theta)}{\sin\theta},\\
 |w|&\le\frac{q n_*}{\sqrt3(1-D)}
                +(\xi-1)(\xi+\pi/2).
 \end{aligned}
\]
The first two rows below put every candidate strictly inside the
next phase box. The comparisons use the actual binary64 bounds
in the two modified C++ windows.

| \(d\) | \(C\) | \(h_*\) | \(A_*\) | \(B_*\) | \(n_*\) | \(D\) | \(\xi\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| .75 | 60.06 | .0642 | 1.287 | 1.14 | .391 | .2547 | 1.298 |
| 5 | 60.06 | .0097 | 1.097 | 1.06 | .146 | .083 | 1.09 |
| 12 | 60.06 | .0041 | 1.061 | 1.04 | .094 | .052 | 1.054 |
| 12 | 38 | .003 | 1.048 | 1.03 | .075 | .042 | 1.044 |

For the last improvement use \(20<j<60\) and
\(\int_0^1 j(X)dX=63104/1925\). By symmetry and \(t\le\xi^2\),
\(\langle j\rangle\le\xi^2(63104/1925)\).
The [scalar inequality](ONE_WIDE.md#3-using-the-phase-moment-to-improve-1)
\(R(\log T)\ge3(T-1)^2/(4T+2)\) and Cauchy–Schwarz yield
\[
 \langle jT\rangle\le
 \frac{63104}{1925}\xi^2+40(.001)+20\sqrt{(4\cdot1.001+2)s_0/3}
 <38
\]
using the third row, after splitting \(j(T-1)\) at \(j=40\).
This proves the fourth row for every order-two candidate.

## 2. An order-two chart in the actual warp coefficients

We now use the volume coordinate exclusively. Write
\[
 \|u\|_j^2=\langle A^j|u|^2\rangle,\quad
 \lambda_i=i(i+1),\quad c_i=\lambda_i-6,\quad
 k_{ij}=\sqrt{(i+j)!/(i-j)!},\quad
 p_{ij}=\sqrt{2i+1}\,P_i^{(j)}/k_{ij},
\]
with Legendre polynomials \(P_i(1)=1\). Drop index zero on norms
and on \(p_i=p_{i0}\). Set \(p=p_{53},\ k=k_{53}=\sqrt{20160}\).
In the [actual warp chart construction](ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients)
use \(p_5\) in place of \(p_3\).
Write \(E=h+N,\ N=s p_1+z p_5+X\), \(X\perp1,p_1,p_5\).
The normalized mode is \(w=p+v\), where \(v\perp p\) in weight 3.
These \(X,v,w\) are independent of the earlier phase notation.
For \(G'''/G=bka w\) the [jet equations](BIFURCATION.md#2-exact-integral-formulation)
become
\[
 E'''=ka(1+bE)w,\qquad
 24E''=-ka\big[(A(1+\nu))w'+3(A(1+\nu))'w\big].
\]
As in the cited construction, projecting in weights 3 and 2
with one integration by parts gives the following bilinear maps of
\((E,w)\), also valid for the divided mode at affine resonances by
continuation.
\[
 \begin{aligned}
 R_i&=\langle A^3p_{i3}Ew\rangle,\qquad
 B_i=c_i\langle A^3p_{i3}\nu w\rangle
       -2\sqrt{c_i}\langle A^3p_{i2}\nu'w\rangle-24bR_i,\\
 F_i&=B_i/(30-\lambda_i),\qquad
 T_i=k(F_i+bR_i)/k_{i3}\qquad (i\ge3,\ i\ne5),\\
 T_2&=-2\sqrt{840}\langle A^3p_{22}\nu'w\rangle/24,\qquad
 D=-B_5/24 .
 \end{aligned}
\]
All other rows of \(F,T\) are zero. Indeed
\((30-\lambda_i)w_i=B_i\) for \(i\ge3\) before normalization,
and \(z=a(1+bR_5)\). Since \(D(1,w)=w_5\), the system is
\[
 h=-D(N,p+v),\quad d=1+b(h+R_5(N,p+v)),\quad a=z/d,\qquad
 (v,X)^+=\big(F(E,p+v),\ (z/d)T(E,p+v)\big).
 \tag{1}
\]

### Bilinear estimates

These bounds use the product of the input norms. The outputs use
weights 3 and 0 for \(F,T\) respectively. Bounds on \(N\) work on
the entire mean-zero space.

| Inputs | \(F\) | \(T\) | \(D\) |
|---|---:|---:|---:|
| \(1,p\) | 0 | 0 | 1 |
| \(1,v\) | 2.88 | 2.81 | 0 |
| \(N,v\) | 3.58 | 4.67 | 1.21 |
| \(N,p\) | 1.26 | .95 | .435 |
| \(X,p\) | .729 | .797 | .435 |
| \(p_1,p\) | 1.013 | .669 | 0 |
| \(p_5,p\) | .306 | .588 | 0 |
| \(p_1,v\) | 1.002 | 1.391 | .378 |
| \(p_5,v\) | .618 | .591 | .117 |

For the first three rows use the [Bessel bounds](ONE_DISK.md#2-operator-bounds)
with \(g_i=|30-\lambda_i|\) for \(i\ge3,\ i\ne5\).
The constant-input diagonal multipliers have magnitudes
\((c_iq+24b)/g_i\) and \(k c_i/(k_{i3}g_i)\). For centered inputs
use \((\gamma_i,a_i)=(1,24)\) or \((k/k_{i3},c_i)\), so a bound is
\[
 \frac q{\sqrt3}\sup_i\frac{\gamma_i c_i}{g_i}
 +\frac{2q}{\sqrt3}\sup_i\frac{2\gamma_i\sqrt{c_i}}{g_i}
 +\sqrt{\sum_i b^2(\gamma_i a_i/g_i)^2(2i+1)/2}.
\]
For \(T\) add the row \(2\sqrt{840}(2q/\sqrt3)/24\) in quadrature.
Above 150 use \(g_i\ge i^2,\ c_i/g_i<1.002,\ k/k_{i3}<150/i^3\)
and bound the summand by \(20/i^3\). For \(D\) use row 5 alone.
The addition formula also gives
\(|R_5(N,w)|\le\sqrt{11/2}\|N\|\|w\|_3\).

For the remaining rows use the exact entries on \((p_j,p_{l3})\)
through output 22. Polynomial degree, parity and integration by parts
as in [the order-zero bounds](ZERO_ATTACHMENT.md#bounds-for-the-bilinear-maps)
require \(|j-l|\le i\le j+l\) and even \(i+j+l\). Thus \(j,l\le27\)
in the columns tested. For each finite matrix \(M\) use the norm
bound \(\operatorname{tr}((MM^t)^{64})^{1/128}\) with Arb enclosures.
For output \(i\ge23\) the tail bound, added in quadrature, is
\[
 \frac{\gamma_{23}}{g_{23}}
 \left(c_{23}C_0+4q\sqrt{c_{23}/3}+b a_{23} C_2\right).
\]
Here \(C_0,C_2\) bound \(\|\nu w\|_3,\|Ew\|_3\) for unit inputs.
For \(l=5\) only \(j\ge18\) contributes, so take
\(C_2=\sqrt{11/2},\ C_0=2q C_2/k_{18,2}\) by orthogonality of
\(A p_{j2}\). For fixed \(j=1,5\) take \(C_2=\sqrt{2j+1}\),
with \(C_0=q/\sqrt3\) for 1 and \(C_0=2q\sqrt{11/2}/\sqrt{840}\)
for 5 from \(\nu_{p_5}=2q A p_5''/840\).
The rows for \(D\) and fixed pairs need no tails.

### Holomorphic chart and capture

For \(\rho^2=|s|^2+|z|^2<R^2\) use
\[
 R=.135,\quad \|v\|_3<V=.29,\quad \|X\|<B=.035,\quad
 N_*=.14,\quad H=.044 .
\]
Orthogonality gives \(\|N\|<N_*\). By parity,
\(D(p_j,p)=R_5(p_j,p)=0\) for \(j=1,5\). Thus
\[
 |h|\le .435B+(.396R+1.21 B)V<H,\quad
 |d|\ge 1-b(H+2.35(B+N_*V))>.971 .
\]
In (1) the verifier bounds the first output by
\[
 R\sqrt{(1.013+1.002V)^2+(.306+.618V)^2}
   +(.729+3.58V)B+2.88HV<V .
\]
For the second it checks
\[
 |z|\big[(.669+1.391V)|s|+(.588+.591V)|z|
       +(.797+4.67V)B+2.81HV\big]<.971 B
\]
on 200 equal intervals in \(|z|/R\), using the lower endpoint
for the upper bound on \(|s|\). Hence the holomorphic map sends
the product strictly inside itself. The [fixed point and regularity
argument](ZERO_ATTACHMENT.md#2-a-disk-in-the-first-and-third-coefficients)
gives a unique holomorphic chart. Specifically Earle–Hamilton gives
the fixed point, which agrees with the bifurcating germ because the
first and fifth warp coordinates have independent tilt and mode
derivatives there. The jet equations and
\[
 ((A(1+\nu))^4 w')'+(18+28mE)(A(1+\nu))^3 w=0
\]
extend by holomorphic continuation on interior tests.
The bound \(\|\nu\|_\infty<.12\) preserves simple axes,
the warp coefficients are \(O(i^{-5/2})\) by the first jet equation,
and the inverse-cubic singular mode is excluded by its weight-3 norm.
Consequently the endpoint regularity proof applies unchanged.
For real parameters the two simple interior zeros persist, with
\(w(-1)>0\). Positivity of \(G\) follows from the estimates below.
The [exclusion of zero angular constant](ZERO_ATTACHMENT.md#3-positivity-by-excluding-a-zero-angular-constant)
then gives \(K>0\) and positivity of \(P\).

Conversely §1 gives \(\|N\|<n=.075\) and \(|h|<.003\). Since
\(3.58n+2.88(.003)<1\), a nonzero regular mode cannot have zero
fifth coefficient by its complementary equation. Normalize it. Then
\[
 \|v\|_3\le v_*=\frac{1.26n}{1-3.58n-2.88(.003)}<V,\qquad
 d\ge d_*=1-b(.003+2.35n\sqrt{1+v_*^2})>0,
\]
\[
 \|X\|\le \frac n{d_*}
 \big[.95n+(4.67n+2.81(.003))v_*\big]<B.
\]
This includes affine resonances, where \(z=0\) and \(X=0\).
All candidates therefore belong to the chart, with \(\rho<.075\).

## 3. Jet and curvature verification

Set \(\Phi=(K/K_2-1)/b^2\). On the complex ball use
\(|\Phi|<10^8,\ |J|<.5\). The second estimate follows by the
two log series for \(1+\nu(\pm1)\). For the first use the
[pointwise conservation law estimates](ONE_DISK.md#3-the-complex-chart-and-its-majorants).
With \(M=\|E\|_\infty\),
\[
 M\le H+\sqrt8 N_*+\|E'''\|_3/\sqrt{80},\qquad
 \|E'''\|_3\le kR(1+bM)\sqrt{1+V^2}/.971.
\]
The affine upper bound is below 4.5 at 4.5, so \(M<4.5\)
and \(.13<|G|<.46\). Let \(D_3\) be the last upper bound at
4.5. Then \(\|E'\|_1^2\le6N_*^2+D_3^2/60,\)
\(\|E''\|_2^2\le24N_*^2+D_3^2/6\). At a common point of
\(|x|\le1/2\) bound derivatives of order \(j=1,2,3\) by
\(3(.75)^{-j/2}\) times their weighted norms, since \(3/9<1/2\).
The verifier substitutes these and the Dirichlet bounds on
\(Q,Q',Q''\) in the conserved expression to obtain the stated bound.

Use rays \(s=t\lambda/\sqrt3,\ z=\lambda/\sqrt{11}\) and set
\(G'''/G=b\lambda W,\ D=A\nu,\ W_0=P_5'''\). The equations are
\[
 E'''=\lambda(1+bE)W,\quad
 24E''=-\lambda((A+D)W'+3(A+D)'W),\quad
 (A+D)W''+4(A+D)'W'+(18+28mE)W=0.
\]
Use the [actual-coordinate recursion](ZERO_DISK.md#3-exact-taylor-coefficients-in-the-actual-warp-parameters).
At every positive degree integrate the first equation, fixing
\(E''(0)\) from the second and \(3\langle xE\rangle=t\lambda\).
Start with zero mean and solve \(D''=2qE\) with zero boundary values.
In the last equation invert \(A\partial_x^2-8x\partial_x+18\)
on the weight-3 complement of \(W_0\). A mean increment \(a\)
adds \((18q+28m)aW_0=24aW_0\) to the forcing, fixing the kernel
obstruction. The remaining component of \(W\) is fixed by
\(\langle A^3 W_0(1+bE)W\rangle=\langle A^3W_0^2\rangle\).
The verifier checks both jet identities, the fifth warp coefficient
and agreement of the axis evaluations of \(K\) through degree 44.
At the left axis it uses \(g=G(-1),\ a=Q'(-1)\),
\(p=aG'(-1)+2g(1-g)\) and
\[
 K=2gp[-3a^3 b\lambda W(-1)/10+2(1-g)(p-g)] .
\]
At the right axis the orientation is reversed.
Interpolation on \(t=0,\ldots,44\) gives the homogeneous coefficients,
multiplying each \(t^j\) at degree \(i\) by
\(3^{j/2}11^{(i-j)/2}\). Reflection makes \(\Phi\) even and \(J\) odd.

The exact quadratic determinant tests and linear coefficient give
\[
 4\rho^2<-\Phi_2<17\rho^2\quad(\rho>0),\qquad J_1=-2qs/\sqrt3.
\]
Let \(a_i\) denote the rounded-up sum of absolute coefficients at
degree \(i\) for each function. The verifier checks
\(\sum a_i R^i<1,.5\) respectively. By Schwarz on each ray, the
two remainders at radius \(r\) are bounded by \(C(r/R)^{45}\),
with \(C=10^8+1,1\). At \(r=.075\) it checks for \(\Phi\)
\[
 \sum_{i\ge4}a_i r^{i-2}+C(r/R)^{45}/r^2<.2 .
\]
This bound applies at all smaller positive radii by monotonicity.
Since \(3.8(.037)^2>1/200\), every candidate has \(\rho<.037\).
At \(r=.037,\ e=.002\) both Hessian variations are bounded by
\[
 \sum_{i\ge3}i(i-1)a_i r^{i-2}
   +2C((r+e)/R)^{45}/e^2<.25
\]
by Cauchy on unit directions. Thus \(7I<-D^2\Phi<35I\),
\(\|D^2J\|<.25\) and \(|\nabla J|>.99\).

As in the [order-zero curvature proof](ZERO_DISK.md#4-exclusion-and-curvature),
strict concavity and the outer exclusion give a closed disk and
strictly convex ovals meeting \(z=0\) twice. The actual warp
coordinates identify these sets homeomorphically with the profiles.
The sign of \(z\) gives the first-axis sign. The level normal turns
once with speed at least \(7/(35r)>.25/.99\), while the direction
of \(\nabla J\) has winding zero and speed at most \(.25/.99\).
Thus \(J\) has exactly two simple extrema. The [affine sign
argument](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
gives the stated counts on each oval.

## Replay

Run **python3 -B two_disk.py** with python-flint, SymPy, assertions
enabled and a C++17 compiler with IEEE binary64. See the
[full replay](two_disk_replay.txt). The optional flag
**--skip-matrices** omits all three interval runs. This is a
computer-assisted proof outside Lean.
