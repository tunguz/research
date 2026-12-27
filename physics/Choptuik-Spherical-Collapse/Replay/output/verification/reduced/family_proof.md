# From the rising family to all 47 physical launches

[Checker](family_proof.py) · [Record](family_proof.json) ·
[Terminal data](family_proof.gz) · [Tests](../../../tests/test_reduced_family_proof.py)

Use the rising positive family of [the physical section](section_proof.md),
with the same initial generator of radius \(R_0\). Write
\(s=\log(R_0/R_b)\), \(R_j=e^{-jT}R_0\), \(W_j=(-1)^jw(jT,\cdot)\).
Let \(f=w_*(0,\cdot)\) and use the growing multiplier \(\mu>100\)
and the normalization \(t_j=\eta p\mu^j\) below. The conclusion for
all sufficiently small positive \(p\) is as follows.

* Choose any \(n\) with \(u=t_{n-1}\in[u_*/\mu,u_*]\), where
  \(d_p=.0000151,\ u_*=22d_p\). The solution exists through the
  regular section \(R_n\). For **every** closed group containing
  \(x=u/d_p\), the weighted sup error of \(W_n\) from the group's
  signed template is at most its `q_error`. Even adding \(41\,10^{-14}\)
  uses less than .901 of the corresponding prefix budget. The largest
  fraction, .900294 rounded up, is on group 46. These are the inputs
  to [the 240 prefix slabs](wave_proof.md).
* Throughout \(0\le s\le(n-4)T\), restore the scalar sign on each
  return. Relative to RT at **equal radius clock** the edge errors in
  \(Q,q,k\) are below \(1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6}\),
  respectively. This supplies [the earlier exterior launch](exterior_proof.md).
  Through \((n-i)T\) for \(4\le i\le10\), divide these caps by
  \(100^{i-4}\).

The [actual small trajectory](operator_transfer.md#7-one-real-family-up-to-the-first-quantitative-reset),
the [linear source and matched slope](source_proof.md), the
[ray comparisons](signed_transfer.md) and their [arithmetic checks](kernels.md)
are inputs. The computation here reconstructs the reset response and
the nine-node physical section from terminal data. It uses the
[small graph series and gains](graph_residual.md) directly, with
positive rational recurrences on each group. It gives no numerical
onset in \(p\) or independent conclusion about late trapping.

## 1. Initial direction and the small trajectory

Write \(\mathcal J W=J^2 W(Y)\), \(D=\mathcal J W_1\) for the
refined rational profile, \(Av=\mu v\) for the signed fixed-clock
eigenvector and \(V=\mathcal J^{-1}v\). With
\(m=100.15346556405219474910905\) use
\[
 |\mu-m|\le\delta=5.50\,10^{-14},\quad
 \|v-D\|_H\le\epsilon=2.62\,10^{-17},\quad
 |\eta-1|<2.32\,10^{-15}.
\]
Here \(\eta=\Lambda\mathcal J Z=\Lambda D\) from the two gauge
identities, with \(Z\) the actual initial direction and \(\Lambda v=1\).
Set \(\mu_\pm=m\pm\delta\). Denote the polygonal weight by \(q_w\),
with \(\|a\|_{q_w}=\sup |a|/q_w\). The
[embedding at the true turn](trial_source.md) costs less than 105
from \(H\) to this weighted norm. Also \(1/q_w<41\).

The conditional column of the [dual comparison](dual_kernel.md)
permits deviations \(10^{-13},.002\) in the physical initial value
and slope of the trial direction. To apply it without presuming
the slope estimate, put \(D_*=\|(V-W_1)'\|_\infty\) and
\(\theta=\min(10,.002/D_*)\), interpreted as 10 at zero. Smoothness
of \(V\) follows from the smoothing part of \(A\) and the convergent
dilation resolvent at \(\mu\). Apply the column to
\(W_1+\theta(V-W_1)\). The value error is bounded by
\(10\sqrt2\,\epsilon/\min J^2<10^{-13}\).
Subtract the pure trial variation, paying the first column times
\(2^{14}\) and the second column in its unscaled units. By linearity
and the [trial slope check](trial_source.py), including detuning,
\[
 \theta\mu D_*
 \le .019229+10(3.608\,10^{-12})<.002\mu .
\]
Consequently \(\theta=10\) and \(D_*<.00002\). The second column
is now available for \(V\) itself. For the base polynomial \(P\),
the independent physical launch bounds give
\(\|f-P\|_\infty<2\,10^{-39},\ \|f'-P'\|_\infty<10^{-34}\).
In particular this supplies the initial \(10^{-22}\) slope allowance
of the dual calculation without its older third-derivative input.

Let \(Q_2\) be the rational quadratic coefficient. Put
\[
 E_j=t_j^{-2}\|W_j-f-t_jV-t_j^2 Q_2\|_{q_w},\qquad b_0=6\,10^{-6}.
\]
The one-real-trajectory estimate gives constants independent of \(n\)
such that while \(t_j\) is sufficiently small,
\[
 E_j\le C_1+C_2(80/\mu)^j/t_j .
\]
On each such slab the edge errors at equal \(s\) are uniformly
\(O(t_j)\). For later slabs the quantitative step proved below is
\[
  K_0\ge1,\quad K_0t_j\le b_0,\quad E_j\le .02K_0
  \quad\Longrightarrow\quad E_{j+1}<.015K_0 .                 \tag{1}
\]

Choose \(K_0\) with \(.02K_0>C_1+1\). After a finite number \(m_0\)
of replacements \(K\gets\max(1,.8K)\) it equals one. Choose and fix
\(k>m_0+11\) large enough for the qualitative smallness, for the
strictest earlier edge bounds through \(i=n-k\), and for
\(K_0\mu^{m_0-k}\mu u_*<b_0\). Only now let \(n\) grow. Since
\(t_i\ge u_*\mu^{-k}>0\), the transient in \(E_i\) is eventually less
than one uniformly on the entire parameter interval. This starts
(1) with the actual member. Once \(K=1\) the amplitude bound through
\(n-2\) follows from \(u_*/\mu_-<b_0\). In particular
\(E_{n-5},E_{n-4}<.015\). The intervals
\([u_*/(\eta\mu^n),u_*/(\eta\mu^{n-1})]\) meet at their endpoints
and cover a punctured right neighborhood of zero.

## 2. Proof of the moving-section estimate

Use the [incoming-ray variables](wave_proof.md) with ray time \(\tau\),
label \(y\), \(Z=\log L,\ K=A_0L,\ E=K(1)\), and
\(A_i h(y)=\int_0^1 t^ih(ty)\,dt\). Then
\[
 X=yK/E,\quad w=EM/L^2,\quad S=s-jT=\tau-\log E.
\]
The generator is always \(y=1\). On each slab \(S_\tau>0\) and
\(X_y=L/E>0\). The regularity argument for the two transported
variables in [the subsequent wave comparison](wave_proof.md)
applies unchanged here. On a bounded \(Z,M\) tube the radial
constraints are smooth locally Lipschitz maps. Their differentiated
equations are linear in highest derivatives with bounded coefficients
once lower orders are bounded. Characteristic integration and induction
give continuation and uniqueness up to every comparison endpoint.
At a section, relabel with the current physical radius in units of
\(R_{j+1}\), preserving the outer ray. Scalar reversal changes neither
the density nor the time. This proves the compatibility of the slabs
even when two different polynomial paths are used for one member.

For \(t=t_j\) take the degree-four proposals of the
[129-slab residual calculation](shape_residual.md) and replace the
constant and linear terms in all seven fields by the exact base \(B\)
and the variation \(A_1^*\) in direction \(V\), at fixed \((\tau,y)\).
This variation exists by differentiating the regular integral equation
in the ray variables. The first two coefficients of the residual and
of each interior jump vanish. The [quadratic forcing check](range_kernel.md#quadratic-forcing-at-the-earlier-small-return)
bounds the remaining terms using the product differences after this
replacement. All powers of order at least two use \(t^2\) times
the bound on the quotient on \([0,b_0]\). At launch the correction
leaves the exact term \(t^2Q_2\) up to the charged polynomial face error.

Write \(F,A_h\) for the forced and homogeneous nonnegative tables.
The errors in \(Z,M\) divided by \(K_0t^2\) are bounded by
\(F/K_0+.02A_h\). The matrices and origins agree, and all forcing,
jump, maximum and transport inequalities are subadditive. The
[common center](shape_residual.md#a-direct-check-of-the-rt-center)
is the exact RT solution. Three run guards are useful here.

* The [weight run](../../../plan/centre_cone/bondi_stage4_shape_weight.py)
  checks **running** maxima below 38 on all 1,032 steps.
* The [forced run](../../../plan/centre_cone/bondi_stage4_shape_transport.py)
  checks \(\mathrm{shift}+(\max F+100)b_0^2<10^{-4}\).
  The displacement pays for the linear and higher terms of the
  surrogate from the base, with log-density conversion at a positive
  floor. Since \(K_0 t^2\le b_0^2\), the segment is strictly inside
  the Jacobian domain. A first contact would contradict this bound.
* For the later [scaled cut](../../../plan/centre_cone/bondi_stage4_scaled_cut_transport.py)
  the running maxima satisfy \(\max C+\max B_s+10^{-11}\max A_s<10^{-9}\).

These are inequalities tested inside the [guarded runs](transport_kernel.py).
The terminal arrays alone would not imply swept bounds.

At the terminal slab write the corrected pair and its primitives as
\(\widehat U=B+tA_1^*+t^2H\), where \(H=U_2+tU_3+t^2U_4\).
The [root enclosure](phase_reset.py) gives the unique true crossing
\(\tau=\tau_*+\lambda t\) in \([.513135,.513141]\). Indeed, if
\(\widehat E=B_E+t E_1\) at the common evaluation time, then
\[
 \lambda\in
 \frac{E_1/(B_E+[0,t]E_1)+[-K_0t,K_0t]\max(F+.02 A_h)_Z}
      {1-B_{E,\tau}/B_E}.
\]
The denominator is evaluated independently along the whole window.
This also brackets the crossing at the two endpoints. The calculation
uses \(b_0\) in both upper bounds \(t\le b_0,\ K_0t\le b_0\).

For the four fields \(L,M,K,E\) the checker encloses
\[
 U_1=A_1^*+\lambda B_\tau,\quad
 U_{[2]}=H+\lambda(A_1^*)_\tau+\tfrac12\lambda^2 B_{\tau\tau},\quad
 \widehat U=B_*+tU_1+t^2 U_{[2]} .
\]
The first coefficient is at the base crossing and the remainders may
use different intermediate points. `variations` evaluates the time
derivatives from the differential equations, avoiding differentiation
of a value error. To specify the computation put
\(c=L(0),\,N=A_1(KM/L)/K^2,\ g=\exp(2y^2A_1(KN^2L))\),
\(d=y d_0,\ d_0=2 A_2(K^2gN^2L)/K^2\). The fixed-label derivative
of the pair is
\[
 (1-y)(L_y,M_y)+\mathcal R,\qquad
 \mathcal R=(-cLd,-M+cL^2N(2yKgN^2-3d)).
\]
Apply \(D\mathcal R\) to \(B_\tau\) and \(A_1^*\) for the two
time derivatives. For the spatial derivative use
\(yN_y=(M/L-2LN)/K,\ d_y=2L(gN^2-d_0/K),\ g_y=2yKLgN^2\).
These identities extend through \(y=0\).

### Differentiating only with a remainder

The dual table provides first radial derivatives. For a second
derivative use a one-sided step \(h\le1/2\) in the available direction.
If the first derivative error is \(e\) and the sum of the two absolute
third derivative bounds is \(D_3\), the second derivative error is at
most \(2e/h+hD_3/2\). This pays for \(f''-P''\) and for the two
base ray fields.

For the latter, the terminal lower bound on \(E\) at \(\tau=.516\)
gives \(S<2,\ E>1/8\) on the whole RT return by monotonicity of \(S\).
Use physical \(b=A_0G,\ G=g/\bar g(1),\ n=A_1w\) as in
[the radius equation](operator_transfer.md#1-two-clocks-and-the-radial-gain).
Write \(B_i=\|\partial_X^i b\|_\infty\). From
\(b_{XX}=2n^2G-4A_2(n^2G)\),
\[
 B_2\le2\|n^2G\|+2\|b_X/X\|,\quad
 B_{2+j}\le(2+4/(3+j))\|\partial_X^j(n^2G)\|,\quad j=1,2 .
\]
Use \(G_X=2Xn^2G\) and \(\|\partial_X^j n\|\le\|\partial_X^j w\|/(2+j)\).
Along the ray \(d\log L/dS=-b_X\) with \(L(0)=1\).
The backward map between the two shrinking labels is affine with
slope at most one. Since \(X_y=L/E\le8\), successive bounds \(z_j\)
on the first three radial derivatives of \(\log L\) are obtained with
\[
 x_1=8,\quad z_1=2B_2 x_1,\quad x_2=x_1 z_1,\quad
 z_2=2(B_3x_1^2+B_2x_2),\quad x_3=x_1(z_1^2+z_2),\quad
 z_3=2(B_4x_1^3+3B_3x_1x_2+B_2x_3).
\]
Differentiate \(L=\exp Z,\ M=L^2 w(X)/E\) three times with these
bounds. The function `third_bounds` uses precisely this product rule.
Section 4 below supplies the needed all-phase RT estimates directly.

### Cancellation and the signed physical row

At each fixed label freeze
\(f_0=(w_\tau+f'(X)X_\tau)/S_\tau\) at the base crossing and set
\[
 \mathcal H=w+P_t(X)-f_0(S-T),\qquad
 P_t=f+\mu t V+\mu^2t^2 Q_2 .
\]
The base identity and definition of \(f_0\) give
\(\mathcal H=\mathcal H_\tau=0\) at \(t=0,\tau=\tau_*\).
Differentiating along the fixed-clock crossing now gives
\(\mathcal H_t=0\) by the eigenvector equation. Indeed the radial
motion differentiates the identically zero base sum, and the clock
motion multiplies \(\mathcal H_\tau=0\). Hence even a bounded,
amplitude-dependent \(\lambda\) leaves exact first-order cancellation.

For any quantity write \(DU=U_1+tU_{[2]}\). The exact second-order
quotients follow by multiplication of the denominators. For example,
\[
 X_1=(yK_1-X E_1)/E,\quad
 X_{[2]}=(yK_{[2]}-X E_{[2]}-X_1 DE)/\widehat E,
\]
\[
 w_1=(E M_1+M E_1-2wLL_1)/L^2,\quad R=2L L_{[2]}+(DL)^2,
\]
\[
 w_{[2]}=
 \frac{E M_{[2]}+M E_{[2]}+DE\,DM-wR-w_1(2LL_1+tR)}
      {\widehat L^2}.
\]
Unadorned fields in these formulas are base values. The signed
nominal quotient is
\[
 w_{[2]}+f'(X)X_{[2]}+\tfrac12 f''(\widetilde X)(DX)^2
 +\mu V'(\widetilde X)DX+\mu^2Q_2(\widehat X)
 +f_0\big(E_{[2]}/E-\tfrac12(DE/\widetilde E)^2\big).
\]
Tildes range independently on the corresponding segments. Interval
evaluation includes \(t=0\) and all intermediate amplitudes. In units
of \(K_0t^2\) this costs at most the same absolute bound.

For the change from the surrogate to the solution at the same time,
hold \(f_0\) fixed and put \(z=\delta Z\). The differential is
\[
 \frac E{L^2}\delta M-2wz+
 \frac{w+f_0+(1-X)P_t'}{E}\int_0^y Lz+
 \frac{w+f_0-XP_t'}{E}\int_y^1 Lz .                         \tag{2}
\]
Signs are retained up to the two separate integrals. Integrate this
differential along the straight segment in \(Z,M\), using
\((F+.02A_h)K_0t^2\) and \(K_0t^2\le b_0^2\) for widths. The
unit log envelope is below one, so \(8\,10^{-11}\) bounds the relative
change of each of \(L,E\). The weight is evaluated on the whole image.
Both outward integral sums include the entire cell containing \(y\).
For common time and label, the same intervals enclose every required
instance of the fields on the segment.

At the true crossing \(S=T\), (2) and the nominal quotient on
32,768 radial cells give \(\|\mathcal H\|_{q_w}<92.167 K_0t^2\).
Since \(X\) maps onto the entire unit interval, reversal at the
crossing and \(92.167/\mu_-^2<.015\) prove (1).

## 3. From the small packets to the finite wave

For a group with endpoint \(x_+\), use \(u_{\max}=x_+d_p\).
For each \(k=3,4\) start at \(j=n-1-k\). The nominal ray input is
\(G(r)=P+rW_1+r^2 Q_2\), with the actual polynomial parameter starting
at \(u/\mu^k\) and then multiplied by \(m\). Use \(r\) below for its
upper bound, initially \(u_{\max}/\mu_-^k\). With \(B=41(2\,10^{-39})\),
(1) gives the initial weighted price
\[
 h=B+105\epsilon r+.015r^2 .
\]
At each predecessor replace the constant and linear terms by the
true base and the variation in \(W_1\). The launch now costs \(h+B\).
The first dual column, multiplied by \(2^{14}\), is dominated by the
second on all seven fields and all slabs as checked by
[the graph reader](graph_residual.py). Thus the quadratic forcing and
the segment guard apply. For the terminal conversion back to the
rational graph use the *joint* first column without division since
\(r\le2^{-14}\). Its two errors are below \(2\,10^{-29},10^{-28}\),
and \(L>.21\) for the polynomial. This gives \(10^{-28}\) in both
log density and momentum.

Denote by \(P_w(r),P_c(r)\) the nonnegative degree-nine series of
[the graph record](graph_residual.json). Let
\[
 H(r)=\frac{(r/.00075)^{10}}{1-r/.00075},\quad
 J_w=P_w+41D_wH,\quad J_c=4(P_c+D_cH),
\]
where \(D_w,D_c\) are the unweighted disk bounds. The factor 4
converts the exponential defect to the radius clock. With \(A,F,D\)
the physical weighted-input, forcing and unit gains, and \(J\) the
separately computed clock gain, repeat \(k\) times
\[
 h\gets A(h+B)+F r^2+D\,10^{-28}+J_w(r)+J J_c(r),
 \qquad r\gets mr .
\]
Before each step the checker requires \(r<3.63\,10^{-6}\),
\(38(h+B)<100b_0^2\), and
\[
 38(h+B)+.000208r^2+10^{-28}<10^{-10},\qquad J_c(r)<10^{-10}.
\]
The first two checks place the entire sweep inside the signed domain.
The latter two bound the terminal segment and bracket the clock
strictly inside the \(10^{-7}\) margin of the proposed crossing
using \(S_\tau>1\). The .000208 uses only the terminal forced array.
The recurrence uses (2) with the clock secant explained below.

After these steps add
\[
 B+\max\{(m/\mu_-)^k-1,\ 1-(m/\mu_+)^k\}
 u_{\max}\big(\|W_1\|_{q_w}+(u_{\max}+r)\|Q_2\|_{q_w}\big).
\]
This pays for the change to the actual label \(u\) and allows another
base discrepancy. Both paths reach \(R_{n-1}\) with \(h<10^{-11}\).

### The nine-node graph

Now \(U=24d_p\), \(\theta=2u/U-1\), nodes \(\theta_i=(i-4)/4\)
for \(0\le i\le8\). The [scaled comparison](ray_residual.md#4-face-changes-and-the-scaled-launch)
uses the **refined** direction, with the constant price and the
divided difference extending to \(\theta=-1\). At launch \(L=1\)
and \(M\) is the physical wave. The three positive channels from
this comparison give the field error \(C+(u/U)B_s+h A_s\). Its
running guard in §2 covers every group.

The [compressed input](family_proof.gz) contains 25 proposed cuts,
nine terminal ray packets, the 128 earlier slab digests for each
node, the cut inventory and the terminal transport array. The checker
reconstructs the cut commitment in the same order as
[the ray audit](ray_residual.py) and checks the group-template and
array digests. Exact rational interpolation gives rays \(L,M\),
primitives \(K,E\), clock \(a\) and wave \(P_\theta\) of degree
at most eight in \(\theta\). On \(.51284\le\tau\le.51315\)
the direct range check gives \(L>.218,\ E>.29,\ S_\tau>3.31\).
The proposal is over \(9\,10^{-6}\) inside this window.

At each of the nine nodes evaluate the **signed** quantities
\[
 a-\log E(a)-T,\qquad E(a)M(a)+L(a)^2 P_\theta(X(a)).
\]
The second uses [integer Laurent arithmetic](../audit/signed/section_laurent.py)
with every truncation charged. To pass to the continuum apply
degree-eight interpolation to each displayed residual at each fixed
label. Direct rational bounds on 2,048 closed intervals give
Lebesgue constant below 12 and nodal product below \(1/50\) in
absolute value.

For the remainder, `ninth` uses absolute Taylor coefficients through
order nine at **any** \(\theta\) in the interval. For a scalar series
\(\sum p_i\theta^i\), coefficient \(j\) costs at most
\(\sum_{i\ge j}\binom ij|p_i|\). Apply positive polynomial arithmetic
also to \(500a-257\) in the time powers. For the reciprocal of \(E\)
start with \(1/.29\) and compare successive coefficients using
\(E(1/E)=1\). For the first coefficient of \(X\), bound
\(K'E-KE'\) by its exact value in radial coefficient norm at zero
plus \(2(K_2 E_0+K_0 E_2)\). Indeed its derivative is \(K''E-KE''\)
and the distance from zero is at most one. Subscripts here denote
jet bounds. Divide by \(.29^2\) and use \(y\le1\).
Taylor-expand the radial argument of the wave at its actual value
in \([0,1]\), paying radial derivative norms times the powers of
the change jet divided by factorials. Finally use
\((E'/E)_8/9\) for the absolute ninth coefficient of \(\log E\).
The clock polynomial itself has zero ninth derivative.
Multiplication by \(1/50\) pays the interpolation remainder with
the factorial already included. Divide the wave numerator bound
by the density floor squared. This gives errors below
\(1.71\,10^{-19}\) and \(7.98\,10^{-18}\) for clock and wave.

The true time lies within \(3.02\,10^{-10}\) of \(a\) by the clock
residual, field tolerance \(10^{-9}\) and derivative floor. For fixed
label choose \(f_0\) to be the secant of \(w+P_\theta(X)\) with
respect to \(S\) on the polynomial between the proposed and actual
times. It lies in the interval for
\((w_\tau+P_\theta' X_\tau)/S_\tau\), including the limiting choice
at coincident times. Thus \(w+P_\theta(X)-f_0(S-T)\) has equal
polynomial values at the two times. Charge the proposed wave and
clock errors there, then (2) at the true time. The perturbation
uses the entire \(10^{-9}\) tube, including possible motion in the
weight and target derivative. With 8,192 radial cells the resulting
three costs, before changing the template, are bounded by
\[
 4.349758\,10^{-16},\qquad 1.923118\,10^{-11},\qquad 1688.068 .
\]

The launch templates for the next stage are fitted on each third.
At its nine nodes subtract the corresponding stored wave from the
global fit by rational arithmetic. Both fits have degree at most
eight, so the largest radial coefficient norm times \(12\cdot41\)
bounds the entire discrepancy in the weighted norm. The three
corrections are all below \(2.20\,10^{-22}\). The checker takes the
smaller of the two prices for the **same** member, using the full
rational recurrences evaluated at \(u_{\max}\), including the tail
and clock terms. Every varying upper expression is nondecreasing.
It checks all 47 pairs of endpoints in order, including both sides
of every seam and the corresponding subgroup on each side.
The union \([7/32,22]\) contains \([22/\mu,22]\). In `launches`,
the `steps` columns are the bounds on \(r\), terminal segment,
clock error and next \(h\). The final `normalized_input` is the
price at \(R_{n-1}\) after the label correction. The `with_extra`
price at \(R_n\) includes \(41\,10^{-14}\).

## 4. Matched radius throughout the earlier history

Here is a way to move the earlier cone from \(n-10\) up to \(n-4\).
The [all-phase RT reconstruction](high_source.md) supplies the
physical fields on \(1024\cdot384\) closed cells. The checker
recomputes them from the compressed reference, including the RT
coefficient error. In the increasing parameter \(t\) of that
reconstruction write \(X=tE_o,\ dX=J\,dt\), with \(E_o\) the optical
radial factor. The two additional running means use
\[
 b=\frac{A_0(JG)}{E_o},\qquad
 \frac{b_X}{X}=\frac{2A_2(E_o^2J n^2G)}{E_o^3},
\]
with averages in \(t\). These are continuous at zero. Substitute
them into
\(w_s=(b-X)w_X+(2b_X-1)w+2Xn^3G-3b_Xn\). Half-period parity
extends the absolute estimates over the full history. The bounds are

| Quantity | Uniform upper bound |
|---|---:|
| \(\lvert w\rvert,\lvert w_X\rvert,\lvert w_{XX}\rvert,\lvert w_{XXX}\rvert\) | \(13,445,18000,1210000\) |
| \(\lvert n\rvert,G,b_X,b_X/X\) | \(3.84,1.65,1.60,5.19\) |
| \(\lvert w_s\rvert,\ 2X(1-X)\lvert w_X\rvert\) | \(168,134\) |

From the reset inputs and the computed template norms,
\(\|W_j-f\|_{q_w}\le3.09\,t_j\). Up to the cut \(n-i\), on the
remaining slabs \(j\le n-i-1\), compare the two **exact** solutions
at equal ray time. Their difference has no forcing or polynomial
jumps. The common signed domain contains the exact RT solution.
The homogeneous guard and first contact give
\[
 |\Delta\log L|,\ |\Delta M|\le e=
 38(3.09)\,u_*/\mu_-^i<4\,10^{-10}.
\]
This is internal to the signed domain. Positive averaging gives
\(|\Delta\log E|\le e,\ |\Delta S|\le e\). For the RT solution
\(L\ge\exp(-1.60 S)\) and \(E=\exp(\tau-S)\), so on the required
history \(E/L^2\le\exp(.516+2.2(1.723+e))\).

Two cancellations help when putting both solutions at a common
radius clock. First, on the log-linear density segment,
\[
 |\dot X|\le 2X(1-X)e
\]
because \(X\) is a normalized partial integral of \(L\) and each
of the two normalized means of \(\dot Z\) has size at most \(e\).
Thus the RT spatial shift costs only \(134e\). At a common ray
time the absolute multiplier of \(\Delta M\) is
\(E_{\rm true}/L_{\rm true}^2\). Its ratio to the RT multiplier
costs at most \(\exp(3e)\). Use the spare clock margin in the
[duration interval](source_proof.json), \(T<1.72273\). Indeed
\[
 .516+2.2(T+e)+3e < .516+2.2(1.723+e)+2e
 \qquad (e<4\,10^{-10}).
\]
The relative multiplier of the RT wave changes by at most
\(e^{3e}-1\). After spatial conversion pay \(168e\) at fixed
physical radius for the time shift. This gives
\[
 d_w=\exp(.516+2.2(1.723+e)+2e)e+
       13(\exp(3e)-1)+(134+168)e .
\]
Therefore \(|\Delta Q|\le d_w,\ |\Delta q|\le d_w/2\) at the edge.
Second, write the normalized lapse there using
\[
 (1+k)^{-1}=\int_0^1
 \exp\left(-2\int_y^1 X n(X)^2\,dX\right)dy .
\]
The exponent changes by at most \((3.84+d_w/4)d_w\), since
\(|\Delta n|\le d_w/2\). This pays for **one** normalized integral,
so \(|\Delta k|\le1.65(\exp((3.84+d_w/4)d_w)-1)\).
The bounds in the first section now follow for each \(i\).

## Reproduction

~~~sh
.venv/bin/python -B output/verification/reduced/family_proof.py --workers 4
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_family_proof.py
~~~

`verify` rebuilds the two physical graphs used here and the RT
bounds. It uses the signed terminal arrays, the verified predecessor
coefficients and the records indexed by `inputs`. It does not
repeat their full propagation. `inspect` authenticates the record
and inputs and repeats the scalar edge and group inequalities.
`--pack` regenerates the bundle from `tmp/stage4-late`,
`tmp/stage4-wide-cut` and `tmp/stage4-precise`. Ordinary replay
does not require those directories. The node and graph calculations
use rational arithmetic, Arb, [outward interval operations](machine_kernel.md)
and the [pointwise Chebyshev bounds](graph_residual.md). The
positive prefix sums are rescaled by \(2^{70}\) before applying
the existing absolute error bound, then scaled back to the original
units. Tests include a nonzero constant wave with an analytic
variation of the lapse, a ninth-order example, changed seams and
a live rebuild with the historical scalar comparisons disabled.

