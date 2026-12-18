# Attachment at order zero from the variance of the warp

**Extension.** The [order-zero derivative proof](research/detached/zero_band.md) gives the full
angular and prescribed-slope counts down to \(99K_0/100\).
[Lean deductions](LEAN_PROJECTION.md#9-order-zero) cover selected
steps of the earlier argument below.

The [larger warp disk](ZERO_BLOCKS.md) now proves attachment at
standard deviation up to \(3/98\), allowing \(K\) to vary along
the path.

Use the ordered interval \([-1,1]\), \(\Lambda=-1,c=1\), and let
\(\langle\cdot\rangle\) denote averaging in \(dx/2\).

**Theorem.** Every regular non-affine order-zero profile with
\[
        \operatorname{sd}(G)=\sqrt{\langle(G-\langle G\rangle)^2\rangle}\le 3/200
\]
has a path to a regular Kerr resonance, preserving the difference
of the two inward slopes of \(Q\). Along the path the angular constant
stays positive and can vary. The sign of \(G'''\) is preserved up to
the affine endpoint. Thus at **every point** of any detached
order-zero component,
\[
           \operatorname{sd}(G)>.015,\qquad
           \max G-\min G>.03 .
\]
The second bound follows by estimating the variance about the
midrange. The [earlier window](ORDER_ZERO_WINDOW.md) forced a
compact component to have some point outside a specified pointwise
box. Here even a single point in the variance range implies
attachment, independently of its mean and angular level.

**Angular consequence.** Every non-affine order-zero profile over
\[
             K\ge(1-1/18000)K_0,\qquad K_0=3267/117649
\]
is attached. This increases the width of the known order-zero
attachment interval by more than a factor of 43,000 relative to
[the earlier disk](LOW_EVEN.md). The [degree-46 disk proof](ZERO_DISK.md)
uses this result to obtain the complete angular and slope counts in
the enlarged interval.

The proof uses a chart with the first and third Legendre coefficients
of the actual warp as coordinates. The orthogonality of the remaining
terms is useful both for capturing profiles and for controlling the
size of the chart. Section 3 gives a positivity argument valid at
arbitrary order. The argument here leaves room for components lying entirely
above the variance threshold at lower angular levels. The [Lean proof](LEAN_PROJECTION.md#9-order-zero) covers parts of §§3 and 5. Run
`python3 -B zero_attachment.py` with the repository's Python
dependencies for the rational checks. Section 5 also uses the
interval calculation `python3 -B low_even.py --order 0`.

## 1. A chart using two warp coefficients

Use the [volume-coordinate basis](ONE_DISK.md#1-a-bilinear-system-directly-in-the-volume-coordinate)
with
\[
 b=5/14,\quad m=3/14,\quad q=3m=1-b,\quad A=1-x^2,
 \qquad G=m(1+bE),\quad Q=bA(1+\nu),\quad (A\nu)''=2qE .
\]
Take zero Dirichlet data for \(A\nu\). Denote this linear
map by \(\nu_E\), so \(\nu_1=-q\). Use norms
\(\|u\|_j^2=\langle A^j|u|^2\rangle\), dropping index zero.
For ordinary Legendre polynomials \(P_i(1)=1\), set
\[
 \lambda_i=i(i+1),\quad c_i=\lambda_i-6,\quad
 k_{ij}=\sqrt{(i+j)!/(i-j)!},\qquad
 p_{ij}=\sqrt{2i+1}\,P_i^{(j)}/k_{ij}.
\]
These are orthonormal bases in the indicated weights. Write
\(p_i=p_{i0},\ p=p_{33}=\sqrt{35}/4\), and decompose
\[
 E=h+N,\quad N=L+X,\quad L=s p_1+z p_3,\quad X\perp 1,p_1,p_3,
 \qquad w=p+v,\quad v\perp p
\]
where the last orthogonality uses weight 3. For a non-affine
profile normalize \(W=G'''/G=b\sqrt{720}\,a w\). This is possible
at order zero because \(W\) has constant strict sign.

Use bilinear maps on inputs \(E,w\) with entries
\[
 R_i=\langle A^3 p_{i3} E w\rangle,\qquad
 B_i=c_i\langle A^3 p_{i3}\nu_E w\rangle
       -2\sqrt{c_i}\langle A^3 p_{i2}\nu_E'w\rangle-6bR_i
       \qquad(i\ge3).
\]
Set
\[
 \begin{aligned}
 D&=-B_3/6,\qquad
 F_i=B_i/(12-\lambda_i),\qquad
 T_i=\sqrt{720}(F_i+bR_i)/k_{i3} \quad(i\ge4),\\
 T_2&=-2\sqrt{30}\langle A^3 p_{22}\nu_E'w\rangle/6.
 \end{aligned}
\]
All omitted coefficients of \(F,T\) are zero. Use output bases
\(p_{i3},p_i\), respectively. To check the equations, project
\[
 E'''=\sqrt{720}\,a(1+bE)w,\qquad
 \sqrt{720}\,a\big[A(1+\nu)w'+3(A(1+\nu))'w\big]=-6E''
\]
in weights 3 and 2. These follow from
[the jet equations](ADS_COMPONENTS.md#1-the-interior-and-simple-ends)
since \(10m/b=6\). At \(i\ge3\) the resulting equations are
\[
 \begin{aligned}
 k_{i3}E_i&=\sqrt{720}\,a(w_i+bR_i),\\
 6k_{i2} E_i&=\sqrt{720}\,a\left[
 \sqrt{c_i}\langle A^3p_{i3}(1+\nu)w\rangle
 -2\langle A^3p_{i2}\nu' w\rangle\right].
 \end{aligned}
\]
The second row at 2 omits the first term in brackets.
Eliminating \(E_i\) and dividing by the amplitude gives
\((12-\lambda_i)w_i=B_i\). In particular
\(D(E,w)=0,\ z=a(1+bR_3)\).

There is a useful cancellation in the amplitude denominator. Indeed
\[
 D(N,w)=\langle A^3p(bN-\nu_N+2x\nu_N')w\rangle,
 \qquad D(N,p)=R_3(N,p).
\]
The second equality follows by using \(qN=(A\nu_N)''/2\)
and integrating by parts. Also \(D(1,p)=R_3(1,p)=1\), and
both maps vanish on \((1,v)\). Thus, setting
\[
 h=-D(N,p+v),\qquad
 d=1+b(R_3-D)(N,v),
\]
gives \(1+bR_3(E,w)=d\) exactly. The update for \((v,X)\) is
\[
     v^+=F(E,p+v),\qquad X^+=\frac z d T(E,p+v).                 \tag{1}
\]

### Bounds for the bilinear maps

The following operator bounds use the product of the two input
norms. Scalar output bounds follow the table.

| Inputs | \(F\) | \(T\) |
|---|---:|---:|
| \(1,p\) | 0 | 0 |
| \(1,v\) | 1.4 | .67 |
| \(N,p\) | .86 | .91 |
| \(N,v\) | 2.05 | 1.74 |
| \(L,v\) | .98 | .43 |

\[
 |D(N,p)|\le.8\|X\|,\qquad
 |D(N,v)|\le1.24\|N\|\|v\|_3,\qquad
 |d-1|\le.6\|N\|\|v\|_3.                                    \tag{2}
\]
For the first bound use parity and
\(\|A^3p^2-1\|<.8\). The centered Dirichlet kernel for \(\nu_N\)
has norm \(q/\sqrt3\) independent of \(x\), with derivative
kernel of norm \(2q/\sqrt{3A}\), by the
[Dirichlet formula](ONE_DISK.md#2-operator-bounds).
These two kernels are orthogonal by differentiating the squared norm.
Hence the operator \(N\mapsto p(-\nu_N+2x\nu_N')\) into weight 3
has norm at most
\[
 \frac q{\sqrt3}\sqrt{\langle A^3p^2(1+16x^2/A)\rangle}
       =q\sqrt{11}/3.
\]
Adding \(bp\) or \(qp\) proves the last two claims, with the
additional factor \(b\) for \(d-1\).

Here are details of the finite checks of the table in
[the verifier](zero_attachment.py). On a constant first input the
operators are diagonal. For \(i\ge4\) put \(g_i=\lambda_i-12\).
The multipliers are \((c_i q+6b)/g_i>0\) and
\(\sqrt{720}\,c_i/(k_{i3}g_i)\), maximal at 4.
For general centered inputs take \((\gamma_i,a_i)=(1,6)\)
or \((\sqrt{720}/k_{i3},c_i)\), respectively, using cancellation in
\(F_i+bR_i\). A bound on rows \(i\ge4\) is
\[
 \frac q{\sqrt3}\sup_i\frac{\gamma_i c_i}{g_i}
 +\frac{2q}{\sqrt3}\sup_i\frac{2\gamma_i\sqrt{c_i}}{g_i}
 +\sqrt{\sum_i b^2(\gamma_i a_i/g_i)^2(2i+1)/2}.
\]
This follows by Bessel's inequality for the two Dirichlet terms
and \(\|A^{3/2}p_{i3}\|_\infty\le\sqrt{(2i+1)/2}\)
for \(R_i\), as in the cited basis estimates. Add the row
\(2\sqrt{30}(2q/\sqrt3)/6\) in quadrature for \(T\).
Above 150, \(g_i\ge i^2,\ c_i/g_i<1.001,\ \sqrt{720}/k_{i3}<28/i^3\).
The summand is bounded by \(10/i^3\), costing \(5/150^2\).

For the sharper rows, use polynomial integration on inputs
\((p_j,p_{k3})\) through output 16. For \(j\ge2\),
\(\nu_{p_j}=2q A p_j''/[\lambda_j(\lambda_j-2)]\),
and \(\nu_{p_1}=-q p_1/3\). Polynomial degree at weight 3
requires \(k\le i+j\). For \(k=3\) one needs \(j\le i+3\)
by moving the derivative of \(\nu\) onto its test function and
using orthogonality at weight 2 for \(p_j''\), or weight zero
for \(R_i\). Thus input indices through 20 suffice. For \(k=3\)
use the squared Frobenius norm of these rows as a squared bound.
For \(j=1,3\) separately with \(k\ge4\) use maximum absolute
row sum times maximum absolute column sum.

For the missing output rows \(i\ge17\) use Bessel's inequality
again. Their norm is bounded by
\[
       \gamma(1.021 C_0+.118 C_1+b a_* C_2)
\]
where \((\gamma,a_*)=(1,6/294)\) or \((.006,1.021)\).
Here \(C_0,C_1,C_2\) bound the weight-3 norms of
\(\nu_N w,\sqrt A\nu_N' w,Nw\) for unit inputs.
For \(j=1,3\) take \((q/\sqrt3,2q/\sqrt3,\sqrt7)\).
For \(k=3\) only \(j\ge14\) contributes, so take
\((2qp/\sqrt{210\cdot208},2q/\sqrt3,p)\) using the orthogonality
of \(A p_j''\) in weight zero. Add the tail and low bounds in
quadrature, then combine the two \(j\) bounds in quadrature
for \(L\). These estimates also establish continuous extension
of all operators from polynomials to the indicated spaces.

## 2. A disk in the first and third coefficients

For \(\rho^2=|s|^2+|z|^2<R^2\) use complex balls with
\[
 R=.197,\quad \|X\|<B=.068,\quad \|v\|_3<V=.423,
 \qquad \|N\|<N_*=.209,\quad |h|<H=.165 .
\]
The last two inequalities follow from orthogonality and (2).
The verifier checks
\[
 \begin{aligned}
 .86 N_*+(.98R+2.05 B+1.4H)V&<V,\\
 R\big(.91 N_*+(.43 R+1.74 B+.67H)V\big)&<(1-.6N_* V)B.
 \end{aligned}
\]
Since \(.6N_*V<1\), (1) is holomorphic and maps the product
strictly inside itself. As in the
[order-one chart](ONE_DISK.md#3-the-complex-chart-and-its-majorants),
the Earle–Hamilton fixed point theorem gives a unique fixed
point depending holomorphically on \((s,z)\). One can apply
the theorem also to bounded holomorphic functions of the parameters
with the weighted supremum norm, since the estimates are uniform.

Near the origin this agrees with the
[local bifurcating sheet](BIFURCATION.md). The first Legendre
coordinate has nonzero derivative in the tilt direction, and the
third has nonzero transverse derivative by \(z=ad\) with \(d=1\)
at the origin. Hence the two jet equations of §1 and
\[
       ((A(1+\nu))^4 w')'+6E(A(1+\nu))^3 w=0
\]
hold on the whole ball by analytic continuation. First test
against smooth functions supported in the interior. Derivatives
of \(w\) can be moved onto the test and the coefficients, since
\(A\nu\) depends continuously into \(H^2\). The product \(Ew\)
is locally integrable.

For clarity, the Dirichlet bounds give
\(\|\nu\|_\infty\le q(H+N_*/\sqrt3)<.19\), so the axes
remain simple. Also \(E_i=O(i^{-5/2})\) by its coefficient
equation and the individual bound on \(R_i\). Thus \(E\) is continuous
up to the axes by uniform convergence of its Legendre series.
The regularity argument of the cited chart applies. In detail,
at each axis the mode equation has a solution tending to 1 by
integrating twice with zero initial flux, a contraction on a
short interval because the first integral vanishes to order four.
A second independent solution has a nonzero inverse-cubic leading
term by reduction of order and is excluded by \(\|w\|_3<\infty\).
Thus \(w\) is regular and nonvanishing there. The factored integral
for \(w'\) and the jet equations bootstrap to smoothness including
the axes, with locally continuous parameter dependence in each
smooth norm. For the latter, recover the axis multiplier by a
local integral against the solution normalized to 1 and use ordinary
interior continuous dependence. Along real parameters \(w\) remains
positive by simplicity of all its interior zeros and its nonzero
endpoint values.

Write \(M=\|E\|_\infty\). The expansion through degree two and
Cauchy–Schwarz for the tail give
\[
 M\le H+\sqrt8 N_*+\|E'''\|_3/\sqrt{80}
   \le H+\sqrt8 N_*+
       \frac{3R\sqrt{1+V^2}}{1-.6N_*V}(1+bM).
\]
Indeed \(\sum_{i\ge3}(2i+1)/k_{i3}^2=1/80\) by telescoping.
The right side is strictly below 2 at \(M=2\), so \(M<2\).
Consequently \(G>0\) on the closed interval for real parameters.

## 3. Positivity by excluding a zero angular constant

The following observation applies at all orders. A smooth real
solution of the jet equations with positive \(G\) on the closed
interval, \(Q>0\) inside and two simple axes **cannot have
\(K=0\)**. Use the reconstructed
\[
 P=Q'G'+QG''-Q(G')^2/G+2G(1-G).
\]
The integral of \(P/G\) is strictly positive, since this function
is \((QG'/G)'+2-2G\) and \(Q''=6G-2\) gives \(\langle G\rangle<1/3\).

Suppose \(K=0\). By the [jet identities (15)](ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles),
\(Z=P\sqrt{G/Q}\) solves a homogeneous linear second-order equation
in the interior and any zero is a double zero at least. Thus
\(P>0\) throughout the interior. Put \(R_Q=Q',\ F=QG'/G,\ T=Q(\log GP)'\).
The [log equations and energy](ADS_COMPONENTS.md#1-the-interior-and-simple-ends)
give
\[
 T'=4G-2,\qquad R_Q(F+T)-F^2+FT-T^2=Q(6G+P/G-4).
\]
In particular \(T\) has finite limits at the axes. There \(F=0\),
so each limit is zero or the corresponding value of \(R_Q\).
Consequently \(T(1)-T(-1)\ge Q'(1)-Q'(-1)\), impossible since
\(T'=Q''-2G<Q''\).

This proves the observation. On the real chart the conserved
\(K\) varies continuously by the jet formula, and is positive at
the seed. Hence it is positive throughout. The same jet identities
exclude interior zeros of \(P\), and an endpoint zero would force
\(K=0\) by the smooth expression
\[
       K=G\{P(QP')'-Q(P')^2\}-2G^2P^2+P^3 .
\]
The positive integral therefore ensures \(P>0\) everywhere.
Thus all real points in the disk are admissible. For \(z=0\)
both \(E'''\) and \(E''\) vanish, giving an affine resonance
with its regular mode. For \(z\ne0\), \(a=z/d\) has the sign
of \(z\), giving that sign of \(W\) everywhere. Keeping \(s\)
fixed and decreasing \(z\) linearly to zero reaches Kerr.
This preserves the difference of the inward slopes since
\(\int_{-1}^1 xQ''\,dx=Q'(1)+Q'(-1)=6\int_{-1}^1 xG\,dx\).

## 4. Capturing every order-zero profile of small variance

Let \(n_*=.196\), so \(bm n_*=3/200\). For a given order-zero
profile with \(\|N\|\le n_*\) we have \(\rho\le n_*\).
First we need only an **upper** bound on the unknown mean \(h\).
Write \(H_0=1-qh+\nu_N=Q/(bA)>0\). The mode form is nonnegative
by [the ground mode](WARP_CROSSING.md#1-an-exact-spectral-comparison).
Test it with \(H_0^{-3/2}p\), where \(p\) is constant. This gives
\[
       h\le .8 n_* +\tfrac38
             \left\langle A^4p^2 (H_0')^2/H_0\right\rangle .
\]
To bound the last term independently of the smallest slope, apply
[the maximal-average estimate](ONE_ATTACHMENT.md#2-uniform-estimate-when-the-radial-function-is-small)
with the present \(q\) and \(\nu_N\). Specifically, let \(M_0\)
be the larger one-sided maximal average of \(|N|\). Then
\(\|M_0\|\le\sqrt8 n_*\) and
\[
 A^2(H_0')^2/H_0\le4(qM_0+|\nu_N|).
\]
The proof uses only positivity of \(H_0\) and Taylor integration
of \(A(y)(H_0(y)-H_0(x))\), whose second derivative in \(y\)
is \(2qN(y)+2\nu_N(x)\). Thus with \(\|A^2p^2\|<1.4\),
\[
 h\le .8 n_*+1.5(q\sqrt8+.372)n_*\cdot1.4 <1.06 .
\]
Now \(H_0>1-1.06q-.372 n_*>0\), so the ordinary derivative bound
\(\|\sqrt A\,\nu_N'\|_\infty<.743 n_*\) gives
\[
 h\le .8 n_*+\frac{3(.743 n_*)^2}{8(1-1.06q-.372n_*)}<.19 .
\]

Since \(F(1,\cdot)\) on the complement is diagonal with positive
entries bounded by 1.4, the inverse estimate for \(I-hF(1,\cdot)\)
costs at most \(1/(1-1.4\cdot .19)\), even for arbitrarily
negative \(h\). Thus the mode equation implies
\[
   \|v\|_3\le V_0=\frac{.86 n_*}{1-2.05 n_*-1.4\cdot .19}.
\]
In particular \(d>0\) by (2), so (1) applies to the given solution.

Start with bounds \(C=n_*, V'=V_0, H'=.8 C+1.24 n_* V'\) on
\(\|X\|,\|v\|_3,|h|\). Apply the following updates in order,
retaining the previous upper bound whenever smaller:
\[
 \begin{aligned}
 C&\gets \frac{n_*}{1-.6 n_*V'}
   \left[.91 n_*+(\min(1.74n_*,.43n_*+1.74 C)+.67H')V'\right],\\
 H'&\gets .8 C+1.24 n_* V',\\
 V'&\gets\frac{.86 n_*}{
  1-\min(2.05n_*,.98n_*+2.05 C)-1.4\min(.19,H')}.
 \end{aligned}
\]
These follow from (1)–(2), splitting \(N=L+X\) when advantageous.
The exact check gives positive denominators and after three passes
\(C<.066, V'<.366\). This puts the given solution strictly inside
the chart's uniqueness bounds, completing the proof.

## 5. Consequence for the angular interval

Take \(K\ge(1-\epsilon)K_0,\ \epsilon=1/18000\), and set
\(\eta=1-K/K_0\in[0,\epsilon]\) by [order-zero rigidity](ORDER_ZERO.md).
Let \(T_0=\langle G/m\rangle-1\). The inverse mean estimate in
[the finite-order proof](DETACH_FINITE.md#1-uniform-boxes-just-below-the-maxima)
gives, with \(a_0=19/44\),
\[
  1-T_0\le m\langle G^{-1}\rangle
   \le (1-\eta)^{-1/3}(1-a_0 T_0)
   \le \frac{1-a_0 T_0}{1-\epsilon/2}.
\]
Thus \(T_0\ge-\tau=-\epsilon/[2(1-a_0)-\epsilon]\). By the
[Green kernel bound](ORDER_ZERO.md#1-normalization-and-a-global-bound-on-q),
\[
  \frac{Q}{bA}\le
  \frac{1-8m(1-\epsilon/2)/(3(1+a_0\tau))}{b}<1.2001 .
\]
This places every candidate in the boxes of
[the retained entropy test](LOW_EVEN.md#1-stronger-entropy-certificates)
at order zero. Indeed \(0<G<1\) and the other log variable there
is unrestricted. The interval computation uses the bound on
\(Q/(bA)\) but does not use the angular width otherwise.

Write \(f=\log(G/m),\ l=\log((P/G)/(2-2m)),\ \zeta=-3f-2l\),
\(t=e^\zeta\), and \(R(u)=e^u-1-u\). Put
\[
  S=3R(f)+2R(l)+R(\zeta),\qquad d_0=1/32,\qquad
  j_*(x)=\frac{8\cdot77}{7\cdot1250}(5+45x^2+15x^4-x^6).
\]
The integrated test before taking the supremum of \(j_*\) is
\[
                  d_0\langle S\rangle\le\eta\langle j_*t\rangle .
                                                               \tag{3}
\]
For precision, the order-zero certificate retains the three
remainders at weights \((3,2,1)d_0\). Its provisional value of
\(J=K/(GP^2)\) is \((2-4m)t\), and the change to the actual
integrand is \(-\eta j_*t\) by the
[adjoint formula](ORDER_ZERO.md#3-pointwise-certificate) and
[remainder calculation](DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound).
No new interval cells are required. The replay reports 3,387,412
visits, and the rational verifier checks the generated C++ source digest.

To improve the right side, center \(j_*\). Its mean is
\(j_0=1408/875\), its variance is below 1.45 and
\(|j_*-j_0|<3\) by monotonicity on \([0,1]\) and evenness.
Integrating the flux of \(\log GP\) gives
\[
          \langle t\rangle=\frac{1-3T_0/4}{1-\eta}<1.0001.
\]
Take \(\theta=1/25\) and
\(u=\eta(j_*-j_0)/(d_0\theta)\), so
\(|u|\le r=3\epsilon/(d_0\theta)<1\).
Maximizing over \(t>0\) gives the elementary inequality
\[
 u(t-1)\le R(\log t)-u-\log(1-u)
         \le R(\log t)+\frac{u^2}{2(1-r)} .
\]
Since \(R(\log t)\le S\), (3) yields
\[
 d_0\langle S\rangle\le\frac{\eta}{1-\theta}
  \left(1.0001j_0+\frac{1.45\epsilon}{2d_0\theta(1-r)}\right)
       <1.72\eta
\]
for \(\eta>0\). At \(\eta=0\), (3) gives zero variance directly.
Finally \(2e^l+e^\zeta\ge3e^{-f}\) by arithmetic-geometric mean.
The linear terms in \(S\) cancel, hence
\[
  S\ge 3(e^f+e^{-f}-2)=3(G-m)^2/(mG).
\]
Using \(G<1\), we get
\(\operatorname{sd}(G)^2\le \langle(G-m)^2\rangle
   \le m\langle S\rangle/3<(3/200)^2\).
Section 4 now applies to every non-affine order-zero profile
at these angular levels.
