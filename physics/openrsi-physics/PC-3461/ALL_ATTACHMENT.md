# Attachment at every order from the variance of the warp

Use ordered axes on \([-1,1]\) with \(\Lambda=-1,\ c=1\).
Write \(\langle\cdot\rangle=\int_{-1}^1(\cdot)\,dx/2\),
\(\sigma=\sqrt{\langle(G-\langle G\rangle)^2\rangle}\), and
\[
 \ell=n+3,\qquad \lambda_i=i(i+1),\qquad
 b=\frac{10}{3\lambda_\ell-8},\quad q=1-b,\quad m=q/3.
\]

**Theorem.** Suppose a regular non-affine order-\(n\) profile
satisfies the following upper bound, including equality. Then
it has a path to a Kerr resonance with the difference of the two
inward slopes fixed.
All points before the affine endpoint have the original sign
and order. The angular constant stays positive and can vary.
For \(n\ge1\) these bounds also put every affine resonance
satisfying them into the same charts.

| Order \(n\) | Sufficient bound on \(\sigma/(bm)\) |
|---|---:|
| 0 | \(.196\) by [the order-zero proof](ZERO_ATTACHMENT.md) |
| 1 | \(.185\) |
| 2 | \(.44/\ell\) |
| 3 | \(.48/\ell\) |
| 4 | \(.52/\ell\) |
| 5–6 | \(.54/\ell\) |
| 7–16 | \(.60/\ell\) |
| 17 and above | \(.72/\ell\) |

**Angular consequence.** At orders four and six respectively,
every profile, including any affine resonance, with
\[
 K\ge(1-.001 b^2)K_4,\qquad K\ge(1-.0004 b^2)K_6
\]
is in the attached chart, where \(K_n=8m^3(1-m)^2(1-2m)\) and \(b,m\)
are evaluated at the corresponding order. These widen the
[previous upper intervals](LOW_EVEN.md) for attachment by
factors exceeding 100,000 and 40,000 in log width. Section 6
proves this consequence using stronger entropy bounds. The
[degree-28 argument](EVEN_DISK.md) gives the angular and slope
counts on these same intervals.

In particular every point on any detached component violates the
corresponding bound. Twice the threshold for \(\sigma\) gives a
strict lower bound on \(\max G-\min G\), by comparing variance to
the second moment about the midrange. For instance, at order one the
range must exceed .01915. For large \(n\) the new range bound is
asymptotic to \(8/(5\ell^3)\). There is no assumption on \(K\), a
lower bound on the slopes or compactness of the component. The
question of components lying entirely beyond these bounds remains
open.

The proof uses the two actual Legendre coefficients of the warp
as coordinates, as at order zero. Two features keep the constants
effective at arbitrary order. A central trigonometric test space
prevents collapse of the radial coefficient even if neither
axis slope has an a priori lower bound. Cancellation before division
by the third derivative multipliers limits the norm of the
complementary warp operator to linear growth in \(\ell\).

## 1. Bounding the unknown mean

Until §5 assume \(\ell\ge5\). In the calculations \(c\) denotes
a spectral parameter, distinct from the geometric normalization
constant fixed at the outset. Set
\[
 A=1-x^2,\qquad E=(G/m-1)/b=h+N,\quad h=\langle E\rangle,
 \quad Q=bAH,\quad H=1-qh+\nu_N,\quad
 (A\nu_N)''=2qN,\quad (A\nu_N)(\pm1)=0.
\]
Use \(\|f\|_j^2=\langle A^j |f|^2\rangle\) and omit the index at
\(j=0\). Write \(a=r/\ell\) for the tabulated threshold,
so \(\|N\|=\sigma/(bm)\le a\). Put
\(\mu=\lambda_\ell-12=n(n+7)\), \(c_i=\lambda_i-6,\ c=c_\ell\).
We have \(28m=q(28/3)\), \(q\mu+28m=c=10m/b\).
The [Dirichlet bounds](ONE_DISK.md#2-operator-bounds) give
\[
 \|\nu_N\|_\infty\le qa/\sqrt3,\qquad
 \|\sqrt A\,\nu_N'\|_\infty\le2qa/\sqrt3 .
\]
Moreover \(H>0\) on the closed interval, and \(1-qh>0\)
by integrating \(Q''=-2b+2bqE\).

In the [mode form](WARP_CROSSING.md#1-an-exact-spectral-comparison)
use \(H^{-3/2}p\), \(\|p\|_3=1\), and \(D=\|p'\|_4^2\).
After dividing the form by \(b^4\), [the same integration as at
order one](ONE_ATTACHMENT.md#1-a-mean-estimate-without-an-angular-bound)
gives
\[
 (1-qh)D-\mu-28mh+\mathcal E+
             \tfrac94\langle A^4(H')^2p^2/H\rangle,\qquad
 |\mathcal E|\le a C(D),\quad
 C(D)=q\left(\frac{D+6\sqrt D}{\sqrt3}+
             \frac{28}3\sqrt{\frac{D+12}3}\right).
                                                               \tag{1}
\]
Indeed \(\mathcal E\) consists of the terms
\(A^4\nu_N p'^2,-3A^4\nu_N'pp',-28mA^3Np^2\) integrated
against \(dx/2\). Use \(\sup A^3p^2\le(D+12)/3\) as in that
proof. Continuous piecewise smooth tests are allowed.

On the \(n+1\) nodal pieces of the true mode choose a combination
so that its transformed \(p\) is orthogonal in weight 3 to
polynomials of degree \(<n\). Then \(D\ge\mu\) by the Jacobi
spectrum and the form is zero. Since \(C(D)/D\) decreases and
\(aC(\mu)<\mu\), (1) implies \(h\ge-a C(\mu)/c\) when \(h<0\).
For the other side of the comparison, any test vanishing at all
\(n\) interior nodes has nonnegative form by the ground-state
identity on each nodal piece.

### Central test for a lower bound on \(H\)

Let \(\phi=4/5,\ y=\arcsin x\). Take \(p=(\cos y)^{-7/2}u(y)\)
on \(|y|\le\phi\), zero elsewhere, where \(u\) is a combination of
the first \(n+1=\ell-2\) Dirichlet sines on \([-\phi,\phi]\).
A nonzero such test vanishes at the required nodes by dimension.
Normalize \(\int |u|^2\,dy/2=1\). Then
\[
 \begin{aligned}
 D&=\int_{-\phi}^{\phi}\!\!
    (|u'|^2+(35\sec^2 y-49)u^2/4)\,dy/2\\
 &\le D_*=\left(\frac{11(\ell-2)}{7\phi}\right)^2+
          \frac{35}{4(.696)^2}-\frac{49}4,\\
 \|A^2p^2\|^2&=\int_{-\phi}^{\phi}(\cos y)^{-5} u^4\,dy/2
     \le 2(\ell-2)/(\phi(.696)^5).
 \end{aligned}
\]
Use \(\cos\phi>.696,\ \pi<22/7\), and the sum of squares of
the normalized sines for the sup bound on \(u\).
The [maximal-average inequality](ONE_ATTACHMENT.md#2-uniform-estimate-when-the-radial-function-is-small)
gives \(A^2(H')^2/H\le4(q M+|\nu_N|)\), where \(\|M\|\le\sqrt8 a\).
Thus the last term of (1) is bounded above by \(aP_*\) with
\[
 P_*=9q\left(\sqrt8+1/\sqrt3\right)
                        \sqrt{2(\ell-2)/(\phi(.696)^5)}.
\]
Putting this into (1) gives
\[
 H\ge H_*:=1-
 \frac{D_*-\mu+a(C(D_*)+P_*)}{D_*+28/3}-qa/\sqrt3>.04 .
                                                               \tag{2}
\]
For \(\ell\ge50\), use \(D_*<4\ell^2,\ C(D_*)<3\ell^2,\
P_*<125\sqrt\ell,\ \mu\ge\ell^2\). These bounds give
\(qh<.9\) and also make the right side of (2) exceed .09.

Now choose \(p\) polynomial of degree at most \(n\) vanishing
at all the nodes. Since \(D\le\mu\), the square term in (1)
is bounded by \(3q^2a^2/H_*\) and
\[
 h\le a\big(C(\mu)+3q^2a/H_*\big)/c,\qquad |h|\le h_0 a.         \tag{3}
\]
The values of \(h_0\) are in §2. For \(\ell\ge50\) take
\(H_*\ge.09,\ c\ge\ell^2\) and
\(C(\mu)/\ell^2\le (1.02+(6+28/3)\sqrt{1.02}/50)/\sqrt3\).
[The verifier](all_attachment.py) checks the scalar margins here
and below at each \(5\le\ell<50\) and the displayed bounds for
the entire tail.

## 2. Volume-coordinate operators with linear growth

Use \(p_{ij}=\sqrt{2i+1}\,P_i^{(j)}/k_{ij}\) for
\(k_{ij}=\sqrt{(i+j)!/(i-j)!}\), with \(P_i(1)=1\).
Write \(p_i=p_{i0},\ p=p_{\ell3},\ k_i=k_{i3}\),
so \(k_i^2=\lambda_i(\lambda_i-2)c_i\).
Decompose in the respective orthonormal bases
\[
 N=L+X,\qquad L=s p_1+z p_\ell,\quad X\perp 1,p_1,p_\ell,\qquad
 w=p+v,\qquad v\perp_3 p .
\]
Let \(\nu_E=-qh+\nu_N\). For any first and second inputs \(E,w\)
define
\[
 L_i=\langle A^3 p_{i3}\nu_E w\rangle,\quad
 M_i=\langle A^3 p_{i2}\nu_E' w\rangle,\quad
 R_i=\langle A^3 p_{i3} E w\rangle .
\]
Here \(M_i\) starts at \(i=2\), the others at 3.
Define the maps \(F,T,\mathcal D\) as follows, with unlisted
coefficients zero:
\[
 \begin{aligned}
 B_i&=c_i L_i-2\sqrt{c_i}M_i-c b R_i,\quad
 \mathcal D=-B_\ell/c,\qquad
 T_2=-2k_\ell M_2/(c\sqrt{24}),\\
 F_i&=\frac{B_i}{\lambda_\ell-\lambda_i},\qquad
 T_i=\frac{k_\ell}{k_i}(F_i+bR_i)
   =\frac{k_\ell c_i}{k_i(\lambda_\ell-\lambda_i)}
       (L_i-2M_i/\sqrt{c_i}-b R_i),\qquad i\ge3,\ i\ne\ell.
 \end{aligned}                                                  \tag{4}
\]
Output \(F\) uses \(p_{i3}\), output \(T\) uses \(p_i\).
In particular \(T_\ell=0\). The cancellation of \(c\) in the last
numerator is important for low \(i\).

For a non-affine profile, project the [jet equations](ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients)
in weights 3 and 2. Writing \(G'''/G=b k_\ell\alpha w\), the equations are
\[
 E'''=k_\ell\alpha(1+bE)w,\qquad
 k_\ell\alpha\big[AHw'+3(AH)'w\big]=-cE''.
\]
Thus \(k_i E_i=k_\ell\alpha(w_i+b R_i)\) for \(i\ge3\), while
\(c k_{i2}E_i=k_\ell\alpha(\sqrt{c_i}(w_i+L_i)-2M_i)\)
for \(i\ge2\), dropping the first term at 2.
Elimination gives \(v=F(E,w)\), \(\mathcal D(E,w)=0\).
For clarity, the equations for the mode hold also for a regular
mode of an affine resonance. Indeed the mode equation itself is
\[
 \big(AH w'+3(AH)'w\big)'=-c(1+bE)w
\]
by \((AH)''=-2+2qE\) and \(28m-6q=cb\). Integrating against
\(A^3p_{i3}\), use \((A^3p_{i3})'=-\sqrt{c_i}\,A^2p_{i2}\)
to obtain
\[
 -c(w_i+bR_i)=-c_i(w_i+L_i)+2\sqrt{c_i}M_i .
\]
This gives the same \((\lambda_\ell-\lambda_i)w_i=B_i\)
without dividing by the amplitude. The affine warp itself has
\(\alpha=0,\ z=0,\ X=0\) and satisfies the jet equations above.
These homogeneous mode equations apply even before fixing the
coefficient \(w_\ell=1\). Since \(\mathcal D(1,w)=w_\ell\)
and \(R_\ell(1,w)=w_\ell\), after normalization we have
\[
 \begin{aligned}
 h&=-\mathcal D(N,w),\qquad
 \delta=1+b(R_\ell-\mathcal D)(N,w),\\
 z&=\alpha\delta,\qquad
 v^+=F(E,w),\qquad X^+=\frac z\delta T(E,w).
 \end{aligned}                                                   \tag{5}
\]
We show below that the normalization and division are valid.

The table gives bounds for unit inputs in the indicated norms.
The \(F,T\) operator bounds all carry the additional factor \(\ell\).
For \(N\perp1\) and arbitrary \(w\), the bounds for
\(F(N,w),T(N,w),\mathcal D(N,w),b(R_\ell-\mathcal D)(N,w)\)
are \(f\ell,t\ell,d,e\). On \(1,v\) the bounds for \(F,T\) are
\(g\ell,u\ell\), and both vanish on \(1,p\).

| \(\ell\) | \(r\) | \(f\) | \(g\) | \(t\) | \(u\) | \(d\) | \(e\) | \(h_0\) | \(V\) | \(B\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | .44 | .58 | .59 | .70 | .57 | .95 | .34 | 2.18 | .477 | .252 |
| 6 | .48 | .54 | .59 | .67 | .58 | .86 | .26 | 1.90 | .495 | .288 |
| 7 | .52 | .50 | .59 | .64 | .59 | .80 | .20 | 1.72 | .517 | .330 |
| 8–9 | .54 | .47 | .58 | .62 | .58 | .76 | .17 | 1.57 | .471 | .319 |
| 10–19 | .60 | .43 | .57 | .59 | .58 | .71 | .12 | 1.39 | .525 | .402 |
| 20–49 | .72 | .35 | .55 | .52 | .55 | .62 | .05 | 1.01 | .528 | .506 |
| ≥50 | .72 | .32 | .53 | .62 | .53 | .59 | .011 | .80 | .471 | .558 |

### A simultaneous estimate of the two Dirichlet terms

For each \(x\) the centered Dirichlet kernels evaluating
\(\nu_N,\sqrt A\,\nu_N'/2\) are orthogonal, both of norm \(q/\sqrt3\).
Use the [explicit kernels](ONE_DISK.md#2-operator-bounds) and
differentiate the constant squared norm of the first kernel.
Consequently for centered input and unit norms,
\[
 |\nu_N|^2+A|\nu_N'|^2/4\le q^2/3,\qquad
 \sum_{i\ge3}|L_i|^2+\tfrac14\sum_{i\ge2}|M_i|^2\le q^2/3.
\]
The second estimate follows by Bessel's inequality in the two
output weights and integration of the first against \(A^3|w|^2\).
This joint bound saves the cost of maximizing both terms
independently. It also holds with complex inputs.

The [associated Legendre bound](ONE_DISK.md#2-operator-bounds)
gives \(|R_i|\le\sqrt{i+1/2}\). In the resonant row,
Cauchy–Schwarz and the simultaneous estimate give
\[
 |L_\ell-2M_\ell/\sqrt c|\le D_0:=q\sqrt{(1+16/c)/3}.
\]
Thus we can take upper bounds of \(D_0+b\sqrt{\ell+1/2}\)
and \(b(D_0+q\sqrt{\ell+1/2})\) for \(d,e\) respectively.

For \(i\ge3,\ i\ne\ell\), put \(d_i=|\lambda_\ell-\lambda_i|\)
and \(\gamma_i=k_\ell/k_i\). For \(F,T\) take the pairs
\((\Gamma_i,a_i)=(1,c),(\gamma_i,c_i)\), respectively. Bounds
for \(f\ell,t\ell\) are given by
\[
 \frac q{\sqrt3}\max\left(J,\sup_i
          \frac{\Gamma_i\sqrt{c_i(c_i+16)}}{d_i}\right)
 +\sqrt{\sum_i b^2(\Gamma_i a_i/d_i)^2(i+1/2)} .              \tag{6}
\]
Here \(J=0\) for \(F\), and \(J=4k_\ell/(c\sqrt{24})\) for
\(T\) by the \(M_2\) row. This follows by Cauchy–Schwarz on
\(L_i,M_i/2\) in (4). For \(g\ell,u\ell\) use the suprema
of \((q c_i+bc)/d_i,\ \gamma_i c_i/d_i\) respectively, directly
from \(\nu_1=-q\).

For \(4\le\ell<50\) enumerate through \(i=150\).
At higher indices, \(d_i>.89i^2,\ c_i+16<1.01i^2\)
and \(\gamma_i<1\), so all the suprema there are bounded
by 1.14. We have \(bc<10/3,\ b k_\ell<4\ell\), and
\(c_i/k_i\le1/\sqrt{\lambda_i}\). Thus \(b\Gamma_i a_i<10/3\)
and the summands are below \(15/i^3\), costing less than
.0005 in the squared bound.

### Uniform treatment of the tail

For \(\ell\ge50\) put \(w_*=(1+1/100)^3\). Use
\(k_\ell<w_*\ell^3,\ b\le10/(3\ell^2),\ c\ge\ell^2\).
For the scalar rows replace \(q\) by 1 and use monotonicity of
\(1/c\) and \(\sqrt{\ell+1/2}/\ell^2\). Write
\([a_i]=\sup_i|a_i|/d_i\), with the same index restrictions.
In (6) use
\[
 \sum_i\frac{i+1/2}{d_i^2}
 \le\frac1{4(\ell+1/2)}\sum_{j\in\mathbb Z\setminus\{0\}}j^{-2}
 <S^2:=\frac{.825}{\ell+1/2},
\]
since \(4(i+1/2)(\ell+1/2)\le(i+\ell+1)^2\).
The square root terms of (6) are thus at most \(bc S\)
and \(b k_\ell S/\sqrt{12}\).
The first supremum in (6) for \(F\) is at most
\(\sqrt{[c_i]^2+16[\sqrt{c_i}]^2}\) with
\([c_i]\le\ell/2+1,\ [\sqrt{c_i}]\le.55\) by monotonicity
on each side of the omitted index. Also
\([qc_i+bc]\le[c_i]+b\).

For \(T\), put
\[
 U=[k_\ell/\sqrt{\lambda_i}],\qquad
 V_0=[2k_\ell/\sqrt{\lambda_i(\lambda_i-2)}].
\]
Then \([\gamma_i c_i]\le U\), and the first supremum in (6)
is at most \(\sqrt{U^2+4V_0^2}\). To bound \(U,V_0\) it
suffices to check \(3,\ell-1,\ell+1\). The denominators
increase to the right, while on \([3,\ell-1]\) they are
log concave since each is a product of positive powers of
positive affine functions. These three endpoint tests give
\[
 U/\ell\le w_*\max(1/\sqrt{12},1/(2\sqrt{.98})),\quad
 V_0/\ell\le w_*\max(2/\sqrt{120},1/(50\cdot.96^2)).
\]
This proves the tail bounds with the indicated rational checks.

## 3. A holomorphic chart at each order

Take \(j\) to be the **first** index in the applicable row of the
table of §2. Set \(R=r+.001\). For complex
\(\rho^2=|s|^2+|z|^2<(R/\ell)^2\), work in the product of balls
\[
 \ell\|X\|<B,\qquad \|v\|_3<V.
\]
With
\[
 N_0=\sqrt{R^2+B^2},\quad A_*=N_0\sqrt{1+V^2},
 \quad H_0=d A_*,\quad \delta_*=1-e A_*/j
\]
we have \(\ell\|N\|\le N_0,\ \ell|h|\le H_0,\ |\delta|\ge\delta_*>0\)
by orthogonality and the scalar rows. The rational checks give
\[
 f A_*+g H_0 V<V,\qquad
 R(t A_*+u H_0 V)<B\delta_*.
\]
All the bilinear maps are continuous by the bounds of §2 and
polynomial density. Hence (5) is holomorphic and maps the product
strictly inside itself. The Earle–Hamilton theorem gives a unique
fixed point, holomorphic in \(s,z\). For holomorphic dependence
apply the theorem also on the product of balls of bounded
holomorphic functions of the parameters, with supremum norms.

Near the origin this chart agrees with the
[local bifurcating sheet](BIFURCATION.md). Indeed \(s\) has a
nonzero derivative in the affine tilt direction, and \(z\) has
a nonzero transverse derivative by \(z=\alpha\delta\), with
\(\delta=1\) at the seed. Thus both jet equations of §2 and
the mode equation
\[
       ((AH)^4 w')'+(\mu+28m E)(AH)^3 w=0
\]
hold on the whole chart by analytic continuation. One may use
interior test functions, since \(AH\) depends continuously into
the Sobolev space \(H^2\), and \(Ew\) is locally integrable.

As in the [order-zero chart](ZERO_ATTACHMENT.md#2-a-disk-in-the-first-and-third-coefficients),
the axes are simple because
\(\|H-1\|_\infty\le(H_0+N_0/\sqrt3)/j<1\). By (4)–(5) and
the individual \(R_i\) bounds we have \(E_i=O(i^{-5/2})\), hence
\(E\) is continuous by uniform convergence of its Legendre series.
At either axis, integration of the mode equation twice from
zero flux gives a contraction on a short interval for a solution
tending to 1. The other solution given by reduction of order
has a nonzero inverse-cubic leading term and is excluded by
finite weight-3 norm. The regular solution has nonzero axis value,
since \(w_\ell=1\). Its factored flux integral and the jet
equations bootstrap to smoothness up to the axes. Dependence
is locally continuous in every smooth norm by the same argument,
using a local integral against a fixed test function to recover
the regular coefficient at the axis, and ordinary continuous
dependence in the interior. For real parameters the number of
interior zeros stays \(n\), since each is simple and neither
endpoint can be a zero.

To verify positivity write \(M=\|E\|_\infty\). The first three
Legendre terms and Cauchy–Schwarz on the rest give
\[
 \begin{aligned}
 bM &\le b(j)(H_0+\sqrt8 N_0)/j+b\|E'''\|_3/\sqrt{80}\\
 &\le b(j)(H_0+\sqrt8 N_0)/j+
       \frac{4R\sqrt{1+V^2}}{\sqrt{80}\delta_*}(1+bM).
 \end{aligned}
\]
Here \(b(j)=10/(3\lambda_j-8)\). Use
\(\sum_{i\ge3}(2i+1)/k_i^2=1/80\) by telescoping,
the jet equation for \(E'''\) and \(b k_\ell/\ell<4\).
The right side is strictly below 1 at \(bM=1\), so \(G>0\)
for real parameters. The [all-order exclusion of zero angular
constant](ZERO_ATTACHMENT.md#3-positivity-by-excluding-a-zero-angular-constant)
now gives \(K>0\) by continuity from the seed and ensures positivity
of the reconstructed \(P\).

For \(z=0\) both \(E''\) and \(E'''\) vanish by the jet equations,
and the regular mode gives an affine resonance. Otherwise, the sign
of \(G'''/G\) at the left axis is the sign of \(z p(-1)\), since
\(\delta>0\) and \(w(-1)\) has the sign of \(p(-1)\). Decreasing
\(|z|\) linearly to zero while holding \(s\) fixed proves attachment
for every non-affine real point in the chart. This preserves
the slope difference because
\[
 Q'(-1)+Q'(1)=\int_{-1}^1 x Q''\,dx=6\int_{-1}^1 xG\,dx .
\]

## 4. Capturing all profiles in the variance bound

Now take any real profile with a regular mode of order \(n\) satisfying
\(\|N\|\le r/\ell\). By (3) we can start with
\(\ell |h|\le H_b=h_0 r\). The norm of \(F(E,\cdot)\)
restricted to the complementary modes is at most
\(fr+g H_b<1\). Thus the coefficient of \(p\) cannot vanish,
since otherwise the homogeneous mode equation would force
the whole mode to vanish. Normalize to \(w=p+v\).
As \(F(1,p)=0\),
\((1-gH_b)\|v\|_3\le fr\sqrt{1+\|v\|_3^2}\), whence
\[
 \|v\|_3\le v_b=\mathcal V(H_b),\qquad
 \mathcal V(t)=fr/\sqrt{(1-gt)^2-(fr)^2}.
\]
Use five passes of
\[
 H_b\gets\min(H_b,dr\sqrt{1+v_b^2}),\qquad
 v_b\gets\min(v_b,\mathcal V(H_b)).
\]
These follow from the scalar equation for \(h\) in (5) and
the same mode estimate. Set \(A_b=r\sqrt{1+v_b^2}\), bound
\(H_b\) once more by \(d A_b\) if smaller, and use (5) to get
\[
 \delta\ge1-eA_b/j>0,\qquad v_b<V,\qquad
 \ell\|X\|\le\frac{r(t A_b+u H_b v_b)}{1-eA_b/j}<B.
\]
Also \(\rho\le r/\ell\). This is a fixed point in the chart,
so §3 applies.

## 5. Order one

Here \(\ell=4,\ b=5/26,\ q=21/26,\ c=14,\ \mu=8\).
We use (5) again, with **unscaled** bounds and a subdivision in
the two coordinates. Take \(r=.185,\ R=r+10^{-6}\).
For upper bounds \(S,Z\) on \(|s|,|z|\) the complex parameter
domain for each test is the convex open set
\[
             \rho<R,\qquad |s|<S,\qquad |z|<Z .
\]
Use the [order-one operator estimates](ONE_DISK.md#2-operator-bounds)
and [sharper columns](ONE_CAPTURE.md#2-sharper-columns-of-the-volume-operators).
Our \(T\) projects the operator there off index 4, so all its
upper bounds apply and \(T(1,p)=0\). For arbitrary centered
first input we improve the \(F,T\) operator bounds by (6) to
\(2.46,2.88\), respectively. On constant first input \(F\)
is diagonal on complementary modes, with multiplier
\(-(6q+14b)/8>-.943\) at 3 and positive multipliers at most
2.21 from index 5 on.

Given upper bounds \(x,\eta,v_*\) on
\(\|X\|,\|N\|,\|v\|_3\), respectively, set
\[
 \begin{aligned}
 h_*&=.1308Z+.54x+\min(1.4\eta,.34S+.18Z+1.4x)v_*,\\
 d_*&=1-.193(h_*+\sqrt{9/2}\,\eta\sqrt{1+v_*^2}),\\
 f_0&=\min(1.08\eta,\sqrt{(.754S)^2+(.266Z)^2}+.76x),\\
 f_1&=\min(2.46\eta,.81S+.68Z+2.46x),\\
 t_0&=\min(\eta,\sqrt{(.451S)^2+(.56Z)^2}+.83x),\\
 t_1&=\min(2.88\eta,.91S+.66Z+2.88x).
 \end{aligned}
\]
Thus \(|h|\le h_*,\ |\delta|\ge d_*\) by the bounds on
\(\mathcal D\), (5) and \(|R_4(N,w)|\le\sqrt{9/2}\,\eta\sqrt{1+v_*^2}\).
The \(f_0,t_0\) terms bound \(F,T\) on \(N,p\), and \(f_1,t_1\)
bound them on \(N\) with unit complementary second input.
For \(L,p\), parity separates the outputs for \(p_1,p_4\).
Provided \(d_*>0\), it follows that
\[
 \|v^+\|_3\le f_0+(f_1+2.21 h_*)v_*,
 \qquad \|X^+\|\le x^+=Z(t_0+(t_1+2.3 h_*)v_*)/d_* .
\]
Try radii \(B=.015,.020,\ldots,.060\) and \(V=.20,.25\).
With \(x=B,\ \eta=\sqrt{R^2+B^2},\ v_*=V\), require the
two update bounds to be strictly below \(V,B\), respectively.
Also require \(d_*>0,\ q(h_*+\eta/\sqrt3)<1\) and
\[
 b\left(h_*+\sqrt8\,\eta+
           2 k_4 R\sqrt{1+V^2}/(\sqrt{80}\,d_*)\right)<1 .
\]
Each successful pair gives the holomorphic chart, positivity
and attachment of §3 on the corresponding domain.

For capture take \(\eta=r\). Apply the two-mode test at the start
of [the variance estimate](ONE_ATTACHMENT.md#4-a-stronger-variance-bound-for-upper-levels)
with this larger input. Specifically take \(a=.467r,\ t=1/q\)
and apply five passes of
\[
 t\gets\left(\lambda_{\max}
 \begin{pmatrix}6r-8(1-qt)&5.19r\\5.19r&7.52r\end{pmatrix}
        +C\right)/14
\]
using \(C=9(q\sqrt8r+a)2.46\) on the first pass, then
\(C=9a^2/(1-qt-a)\). This gives \(h<.12\) at every angular
level. The nodal piece estimate of §1 gives \(h\ge-2.23r\),
since \(C(8)<14\cdot2.23,\ r C(8)<8\) in the notation of (1).
Given \(|h|\le H_b\), put
\[
 I(H_b,f)=1-f-\max(.943H_b,2.21\min(H_b,.12)).
\]
For real \(h\), \(I(H_b,0)\) is a lower bound on the spectrum
of \(1-h F(1,\cdot)\) on the complement. Thus whenever
\(I(H_b,f_1)>0\), a mode with zero fourth coefficient is impossible
and the normalized mode satisfies \(\|v\|_3\le f_0/I(H_b,f_1)\).

Start with the square \([0,r]^2\). For each closed rectangle
\([s_0,s_1]\times[z_0,z_1]\) discard it if
\(s_0^2+z_0^2>r^2\). Otherwise set \(S=s_1+10^{-6},\ Z=z_1+10^{-6}\)
for the chart and capture tests, so even the points on the
boundary lie in the open parameter domain if \(\rho\le r\).
Start with
\[
 x=\sqrt{r^2-s_0^2-z_0^2},\quad H_b=2.23r,\quad
 v_*=\frac{1.08r}{I(H_b,2.46r)} .
\]
On each of up to 60 passes compute \(h_*,d_*,f_0,f_1,t_0,t_1,x^+\)
from the current bounds, then apply
\[
 H_b\gets\min(H_b,h_*),\qquad
 v_*\gets\min(v_*,f_0/I(H_b,f_1)),\qquad x\gets\min(x,x^+).
\]
Accept the rectangle if \(x<B,\ v_*<V\) for any successful
chart pair. Otherwise bisect the longer side and test both
children. The algorithm finishes with 124 terminal rectangles
and every denominator used is positive. This proves the order-one
assertion, since the entire fixed-\(s\) path decreasing \(|z|\)
lies in the chosen chart.

## 6. Wider angular intervals at orders four and six

In this section \(r\) denotes an angular deficit divided by
\(b^2\). Take any regular profile of order \(n=4,6\) with
\[
 K\ge K_n(1-\epsilon),\qquad
 \epsilon=b^2 r,\qquad
 0\le\eta=1-K/K_n\le\epsilon .
\]
The lower bound on \(\eta\) follows from
[even-order rigidity](FINITE_EVEN.md). We keep the volume
coordinate \(x\) and write \(B_{\rm ph}\) for the squared ratio
of \(\pi\) to the proper length, called \(H\) in
[the original phase calculation](ORDER_TWO.md). Use
\[
 T_0=\langle G/m\rangle-1=bh,\quad
 \alpha=2-2m,\quad \beta=2-4m,\quad
 c_b=\frac{4b+5}{(2+b)(1+2b)},\quad a_0=1-bc_b .
\]
The following are the constants used in the proof. The last two
columns restrict the domain for the second entropy calculation.

| \(n\) | \(r\) | \(C\) | \(d_0\) | \(d_1\) | Lower bound on \(B_{\rm ph}-b\) | Upper bound on \(\lvert w_{\rm ph}\rvert\) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | .001 | 220 | 2 | 24 | \(-11/1024\) | \(5/8\) |
| 6 | .0004 | 573 | 8 | 32 | \(-1/256\) | \(3/8\) |

### Starting entropy estimate

First we justify using the unchanged [low even-order entropy
certificates](LOW_EVEN.md#1-stronger-entropy-certificates) for
\(d_0\) at these wider levels. In the
[inverse mean and phase bounds](DETACH_FINITE.md#1-uniform-boxes-just-below-the-maxima)
we have
\[
 m\langle G^{-1}\rangle
 \le(1-\eta)^{-1/3}(1-a_0 T_0)
 \le\frac{1-a_0 T_0}{1-\epsilon/2}
 \le1-a_0 T_0+\epsilon
\]
since \(T_0>-1\), \((1-\epsilon/2)^3<1-\epsilon\)
and \(1+a_0<2-\epsilon\). The [averaging argument](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
gives
\[
 B_{\rm ph}/b\le1+\frac{3m}{b}
 \left(\frac{(1-a_0)(32/(3\pi^2)-1)}{(1+\sqrt{a_0})^2}
                +\frac{\epsilon}{1-a_0}\right)<1.06 .
\]
For the lower bound use \(K>26/625\) as in the cited proofs.
The [additional polynomial tests](ORDER_HIGHER.md#2-uniform-construction-of-the-boxes)
are rechecked at \(K_n(1-\epsilon)\) by the
[new verifier](even_attachment.py). Thus every profile satisfies
the original box bounds, including
\(\log(G^2P/(m^3\alpha))\le5.1 b\). The remaining matrix
computations for \(d_0\) do not depend on the angular deficit.

Put
\[
 f=\log(G/m),\quad l=\log(P/(G\alpha)),\quad \zeta=-3f-2l,
 \quad k=\log(1-\eta),\quad J=K/(GP^2)=\beta e^{\zeta+k}.
\]
Write \(R(y)=e^y-1-y\),
\(S_0=3R(f)+2R(l)+R(\zeta)\), and \(S\) for the same expression
with \(\zeta+k\) in the last term. The
[retained remainders](DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound)
and mean identities give, initially with \(d=d_0\),
\[
 \begin{aligned}
 d\langle S_0\rangle
    &\le C\frac{\eta}{1-\eta}\frac{\langle J\rangle}{\beta},
 &\frac{\langle J\rangle}{\beta}&=1-4m b h/\beta,\\
 \langle S\rangle+k&=3b^2 c_b h,
 &\langle S_0\rangle&=3b^2 c_b h+
       \frac{\eta}{1-\eta}\frac{\langle J\rangle}{\beta}.
 \end{aligned}                                                     \tag{7}
\]
Here \(C\) bounds the **unreduced** polynomial \(j_*\)
multiplying the angular deficit, evaluated at the phase coordinate.
The verifier tests \(C-j_*>0\) by exact polynomial root counting
on \([-1,1]\) and the value at zero. This improves the constants
400 and 900 in the earlier estimate without changing the boxes.

By nonnegativity of \(S\),
\(h\ge-r/(3c_b(1-\epsilon))\), whence
\(\langle J\rangle/((1-\eta)\beta)<1.001\).
Moreover \(G^2P/(m^3\alpha)\le e^{5.1b}
\le(1-5.1b/8)^{-8}<3/2\), so the
[pointwise inequality](ONE_CAPTURE.md#1-a-real-starting-bound)
yields \(S_0\ge3(G/m-1)^2/(5/4)\). It follows from (7) that
\[
 |h|\le h_b=\frac{1.001 C r}{3c_b d_0},\qquad
 \|N\|\le\|E\|\le Y_d:=\sqrt{\frac{1.001\cdot5 C r}{12 d}} .
                                                                  \tag{8}
\]

### Sharpening the phase bounds

Set \(D=q(h_b+Y_{d_0}/\sqrt3)\). The volume-coordinate
Dirichlet estimate gives \(|Q/(bA)-1|\le D<1\).
With \(x=-\cos y\), write \(X=-\cos\theta\) for the phase
coordinate, so \(d\theta/dx=\sqrt{B_{\rm ph}/Q}\).
The definition by proper length gives
\[
 1-D\le B_{\rm ph}/b\le1+D,\qquad
 \xi^{-1}\le \theta_y,\ y_\theta\le\xi,\quad
 \xi=\sqrt{(1+D)/(1-D)} .
\]
In particular \(|\theta-y|\le(\xi-1)\min(y,\pi-y)\)
and \(\sin\theta/\sin y\le\xi\). For the latter bound use
\(\sin t/t\) decreasing, measured from the nearer endpoint
of \(y\), or directly \(\sin\theta\le\sin y\) when applicable.

To distinguish the phase drift from the regular mode, write
\(w_{\rm ph}=(1-X^2)(\log(dx/dX))_X\). With \(H=Q/(bA)\),
differentiating \(dx/dX=(\sin y/\sin\theta)\sqrt{bH/B_{\rm ph}}\)
gives
\[
 w_{\rm ph}=\sin\theta\cot y\,(y_\theta-1)
             +\frac{\sin(\theta-y)}{\sin y}
             +\frac{\sin\theta\, H_y y_\theta}{2H}.
\]
Since \(|H_y|\le 2qY_{d_0}/\sqrt3\) and
\(y_\theta/H=\sqrt{b/(H B_{\rm ph})}\le1/(1-D)\), we obtain
\[
 |w_{\rm ph}|\le
 (\xi-1)(\xi+\pi/2)+\frac{qY_{d_0}}{\sqrt3(1-D)} .
\]
Together with \(B_{\rm ph}-b\ge-bD\), this proves the last
two columns of the table.

### The second entropy estimate

At these phases the original last matrix block suffices. Repeat
the [positive-order remainder check](DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound)
subtracting \(3d_1,2d_1,d_1\) from \(g_*,l_*,j_*\) in place
of \(3d_0,2d_0,d_0\). Restrict \(B_{\rm ph}-b\) to the new
lower bound and its previous upper bound \(.06b\), and restrict
\(|w_{\rm ph}|\) as in the table. Both signs of the drift are
retained. The range of \(G/m-1\), all phase-coordinate slabs
and all matrix tests on this block are unchanged. Thus (7) holds
also with \(d=d_1\). Applying (8) once more gives
\[
 \begin{array}{ll}
 n=4:&\|N\|\le .061833 < .52/7,\\
 n=6:&\|N\|\le .054657 < .54/9 .
 \end{array}
\]
This proves the stated angular consequences by §4.

## Replay and scope

Run the new [rational verifier](all_attachment.py) with
assertions enabled. The [saved transcript](all_attachment_replay.txt)
covers §§1–5, conditional on the cited earlier estimates. The
square roots use integer square roots at precision \(10^{-12}\)
with outward rounding. The iterative upper bounds on \(v_b,v_*,x\)
are rounded up to the same grid. To include the earlier order-one
operator and two-mode tests, use the repository's Python dependencies.

~~~sh
python3 -B all_attachment.py
python3 -B -c 'import one_disk as d, one_capture as c, one_variance as v; d.constants(); c.operators(); v.matrix(); v.estimate()'
~~~

For §6 run the initial and restricted [matrix checks](even_attachment.py)
with SymPy and a C++17 compiler. The [new transcript](even_attachment_replay.txt)
records 429,864 and 1,321,774 visits to the restricted blocks.
The [original transcript](low_even_replay.txt) covers the initial
matrices.

~~~sh
python3 -B -c 'import low_even as l; l.replay(4,1); l.replay(6,2)'
python3 -B even_attachment.py
~~~

The functional-analytic and geometric arguments, rational margins
and interval certificates in this note remain outside Lean.
