# A complete escaping exterior and its final Bondi mass

For the [fixed compact taper](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone),
let \(R_j=R_0e^{-jT}\) be the actual radius of the selected incoming ray
at radius clock \(jT\). Take \(i=n-4,\ C=3000,\ R=C R_i\). With the inputs
below, for sufficiently small \(p>0\) the regular characteristic development
has a future-complete null infinity and
\[
 .0014R_n\le M_f\le 33.16R_i <32606R_n,\qquad
 M_f=\lim_{u\uparrow u_H}\lim_{v\to\infty}m(u,v).
\]
In particular the two factors in units \(R_{n-4}\) are
\(.0014 e^{-4T}>1.42379\,10^{-6}\) and \(33.16\). The lower bound can
be strengthened by using the full [trapping result](trapping_proof.md).
Here \(u\) is half central proper time, \(v\) labels incoming rays and \(u_H\)
is the upper end of the escaping cones. No limiting horizon mass identity,
settling to a stationary solution or uniform scattering theorem is needed.

The [calculation](exterior_proof.py) and [record](exterior_proof.json)
use this interface.

* Use the [RT existence proof](rt_proof.md), [geometry](rt_geometry.md),
  [rising turn](phase_source.md) and [section](section_proof.md) with
  \(R_0=1,\ c=10^{-50}\). Work in the scalar orientation of the initial
  rising turn throughout, restoring the sign at each half-period.
* Use a smooth regular inner evolution on this same member through the
  launch \(iT\), \(n\ge96\). At **equal radius clock** on the selected
  generator starting at radius 1, the [family bounds](family_proof.py#L371)
  through launch must give
  \[
     (|\Delta Q|,|\Delta q|,|\Delta k|)
         \le(1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6})
  \]
  relative to RT. Here \(h=(r\psi)_r,\ Q=rh_r,\ q=r\psi_r,\ b=\bar g,\)
  \(d=b/g=1-2m/r,\ k=d^{-1}-1\).
* The regular inner solution and incoming trace continue through the
  [first marginal](trapping_proof.md) on this ray at \(u_A\) with
  \(r_A\ge .0028R_n\), followed locally by strict trapping.

These interfaces are mathematical premises of the exterior implication.
The first four numerical records are pinned. The other two comparisons
are joined separately. There is no premise about exterior existence or
late decay. Run from the repository root.

~~~sh
.venv/bin/python -B output/verification/reduced/exterior_proof.py --write
.venv/bin/python -B -m pytest -q tests/test_reduced_exterior_proof.py
~~~

The full run reconstructs the clock and collar from the authenticated RT
coefficients, with the [compressed source](../inputs/rt/RefAplusB.dat.xz)
as fallback. It reuses the integer Bernstein calculation and individual RT
clock routines, redoes the spectral check directly in Arb, and uses
[the earlier far-label inequalities](exterior.py) with freshly computed
inputs. SymPy checks 18 differential identities. The fast inspection
checks the record digest and recomputes the scalar join. These are
computer-assisted estimates with the following analytic proof.

## 1. Finite characteristic evolution

Write \(\nu=r_u,\ \lambda=r_v,\ \zeta=r\psi_u,\ \vartheta=r\psi_v\) in
null coordinates, and \(\kappa=-\Omega^2/(4\nu)>0\) for the metric
\(-\Omega^2 du\,dv+r^2d\omega^2\). At a regular untrapped point
\(\nu=-b,\ \lambda=\kappa d\). Use the
[regular null equations](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md#domain-and-equations)
on each finite label strip to the exterior of a smooth inner generator.
They give an explicit continuation argument even at \(d=0\).
At each \(u\), integrate
\[
 (\log(-\nu))_v=2\kappa m/r^2,\qquad \zeta_v=-\nu\vartheta/r
\]
from the prescribed inner trace. Evolve the four continuous functions
\[
 r_u=\nu,\qquad m_u=d\zeta^2/\nu,\qquad
 \kappa_u=2\kappa\zeta^2/(r\nu),\qquad \vartheta_u=-\kappa d\zeta/r .
\]
This is a locally Lipschitz ODE in the uniform norm for \(r,\kappa>0\)
with \(\nu<0\). Its trace agrees by uniqueness at the inner edge.
In the differentiable solution \(L=r_v-\kappa d,\ E=m_v-\vartheta^2/\kappa\)
obey \(L_u=0,\ E_u=2\zeta^2(mL/r-E)/(r\nu)\).
Their initial zero values persist. The closed scalar differential
\((\zeta\,du+\vartheta\,dv)/r\) therefore reconstructs the scalar with
the original shift. In particular
\[
 \lambda_u=2\kappa\nu m/r^2,\qquad
 (\lambda/\Omega^2)_v=\vartheta^2/(2\kappa\nu r)\le0 .
\]
The equations agree with the physical Bondi solution where the latter
chart exists. Transverse derivatives match at the inner generator by
differentiating these time equations, starting with the same smooth
initial data.

Through a possible first zero of \(\lambda\), radius is bounded below
by the minimum on the inner edge. The mass lies between zero and the
finite initial mass by \(m_v\ge0,\ m_u\le0\), and \(\kappa\) is bounded
above by its initial value. Hence \(-\nu\) is bounded above and away from
zero on each finite rectangle. Integration in \(v\) bounds
\(\|\zeta\|_\infty\le C_*(1+\|\vartheta\|_\infty)\) on a slice, then
integration in \(u\) and Grönwall bound \(\vartheta\). The equation
for \(\log\kappa\) gives a positive lower bound. These bounds extend the
solution through the limiting slice. Successive \(v\) derivatives enter
linearly at top order, since the radial integrals for \(\nu,\zeta\)
use only lower derivatives. This also justifies smoothness throughout
the continuation. None of these arguments divides by \(\lambda\).

## 2. Initial taper and all outgoing cones through launch

The [optical formulas](rt_geometry.md#transfer-to-the-reduced-sources)
at the true turn give \(w_*(1)=-.1830934286\ldots\) and
\(7w_*(1)/2+w_*'(1)=.0182084423\ldots\). For clarity, if \(z=v/u\)
is the **optical** ratio in those formulas, pull back \(\omega_j^-\)
at \((\tau_*-\log(1+z)/\mu,(z-1)/(z+1))\). Set
\(h_o=\widehat\omega_2/(\mu(1+z)),\ E'=-h_oE,\ E(0)=1,\)
\(Y=(1-z)E,\ J=-Y'\), \(n=-\widehat\omega_4/(\sqrt2\mu(1+z)J)\).
Then \(w=2n+Y n_Y\). The calculation uses the first three Taylor
coefficients at zero, including \(T_j''(-1)=(-1)^j j^2(j^2-1)/3\).

On \(|z|\le10^{-6}\) the image lies within the time strip and the
\(5/4\) ellipse. Each reference field plus correction has modulus below
6 there, and the unknown field correction contributes at most
\(2^{-277}10^{6j}\) to coefficient \(j\). Thus \(|h_o|<40,\ |J|<50\).
On \(|z|\le10^{-9}\) the geometric series bound gives
\(|J-J(0)|<.051\), with \(J(0)>3\). Comparing \(Y-1\) with its linear
part on the boundary by Rouché gives a single analytic inverse on
\(|Y-1|<10^{-9}\). Here \(|n|<40\), so Cauchy at half this radius gives
\(|w_*''|<10^{34}\) throughout the collar \(1\le r\le1+2c\).

Shrink the parameter interval so both \(|pZ|,|pZ'|\le c^2\) on this
fixed collar, possible for the fixed smooth direction. Put
\(F=r^{7/2}(w_*+pZ)\). Then \(|rF'|<.03,\ |F-w_*(1)|<.061c\).
For the cutoff \(\theta\), \(|\theta'|\le8\). On \(0<t\le1/2\) use
\(\theta(1-\theta)\le e^{2-1/t}\) and \(t^{-2}e^{2-1/t}\le4\)
for the first term and \((1-t)^{-2}\le4\) for the second, then reflect.
With \(x=\log r,\ f=e^{-5x/2}\), the actual joined data therefore have
\[
 |Q_x|<2,\qquad |Q-fQ(0)|<.02(1-f)\quad (x>0).
\]
Indeed before the far cutoff the interpolated coefficient differs from
\(F(1)\) by at most \(.03x\), since the constant target is used only
after \(x\ge\log(1+c)\) and \(c^2<.03\log(1+c)\). The far cutoff adds
at most \(.184/(e^{10}-1)\) after division by \(1-f\). Differentiating
the inner join costs at most \(8(1+2c)\,.061\), the outer one at most
\(8(.184)e^{-10}\). In this scalar normalization \(h=0\) beyond \(e^5\)
on the original cone. There \(q=O(1/r)\), so \(m_r=dq^2\) gives finite
initial mass.

Use \(s=\log(R_0/R_b)\) on the selected ray of radius \(R_b\) and now
\(x=\log(r/R_b)\). At the edge the RT clock rate is
\(\mu-b_o\) with \(b_o=\omega_2^-(\tau,1)\). Put
\(a_o=\omega_1(\tau,1),\ c_o=\omega_2^-(\tau,-1)\).
The same optical formulas give \(q=n,\ Q=w\) there and
\[
 1+k=\frac{[\mu+(a_o-b_o+c_o)/2]^2}{(\mu-b_o)(\mu+c_o)} .
\]
This follows from \(d=-4r_u r_v/L^2\) in the RT null metric.
The [clock routines](../../../plan/centre_cone/bondi_stage4_rt_clock.py)
bracket each inverse point for \(s=jT/1024\) by opposite interval
signs. The floating estimates merely choose candidate brackets.
Taylor jets through order nine use \(d/ds=(\mu-b_o)^{-1}d/d\tau\).
The code encloses the optical jets over each whole interval by translation
with tenth derivative remainder. Omitted Fourier terms are summed in
absolute value and correction derivatives are bounded by the weighted
mode supremum. The resulting order-nine coefficient divided according
to Taylor's formula is below 48. Degree eight thus costs
\(48(T/1024)^9<5.2\,10^{-24}\), plus nine dyadic errors \(2^{-99}\).
The reflected fields change sign in \(q,Q\) after \(T\), while \(k\)
is periodic. The checker includes the three physical errors at every
cell before checking every intersected strip.

The [exact Bernstein proof](../../../plan/centre_cone/bondi_stage4_exterior_bernstein.md)
therefore applies with \(M=.35\). The calculation replays all four
corner polynomials, including the divided limit at the characteristic
edge. First contact of \(|Q-fQ(s,0)|/(1-f)\) with \(M\) is impossible
on each finite incoming truncation. In particular \(|Q|,|q|\le.35\).
The radial constraint gives \(0\le k\le.51\) from its edge bound.
Use this argument first while \(\lambda>0\). Before launch take
the initial radius as incoming label \(\sigma\). Then
\[
 \partial_u\log\lambda=-bk/r,\qquad
 \lambda\ge(r/\sigma)^{.51}\ge (R_i/\sigma)^{.51}.
\]
Section 1 excludes a finite obstruction, including a first zero.
The last lower bound integrates to infinity in \(\sigma\). Thus the
whole launch exists, and its radius can be used to relabel the rays.

## 3. A radial comparison up to the useful cone

With \(a=e^{-x}b(r)/b(R_b)\) and \(\mathcal T=\partial_s+(1-a)\partial_x\)
the equations are
\[
 q_x=Q-q,\quad k_x=(1+k)(2q^2-k),\quad a_x=(k-1)a,\quad
 \mathcal TQ=aF,\quad F=(2k-1)Q+2(1+k)q^3-3kq .
\]
In particular \(e^{-x}\le a\le\min(e^{-.49x},1.23e^{-.75x})\). For
the second upper bound integrate \((\log g)_x\le1/4\) in the radial
average for \(b\), using \((1+.51)/1.25<1.23\).

**Spectral trial.** Only the rational coefficients of the
[trial](../../../plan/centre_cone/bondi_stage4_periodic_residual.md)
are input. Tildes denote its \(Q,q,k,a\) fields. Use
\(T_j(1-x/4)\), \(0\le j\le60\), and temporal cosines and sines through
degree 34 in \(\pi s/T\). Differentiate \(\widetilde Q\) itself.
An Arb grid of 512 half-period phases and 1025 radial angles in
\([0,\pi]\) evaluates all four equations. Parity gives the other
half-period and radial reflection gives the other semicircle.
For a real trigonometric polynomial of degree \(d_*\), Bernstein's
second derivative bound and Taylor at an absolute maximum give the
grid multiplier \((1-(d_*\pi/(2N))^2/2)^{-1}\) for angular spacing
\(\pi/N\). Apply in each variable, with degrees at most five times
the field degrees for the four residuals. At the face use 1024 phases
and exact endpoint sums. The global bounds are
\[
 |\widetilde Q|<.19,\quad|\widetilde q|<.35,\quad
 |\widetilde k|<.51,\quad|\widetilde Q_x|<.52.
\]
Writing \(\epsilon=3\,10^{-11}\), the three radial residuals are
below \(.34\epsilon\), and the transport residual below \(.17\epsilon\).
For a local field envelope on each radial angle interval use the larger
of its two endpoint maxima with phase multiplier, plus
\((60\pi/1024)^2/8\) times the global bound. This is linear interpolation
with the same second derivative bound. Take the minimum with the global
bound. Every interval intersecting a subsequent radial cell is included.

At \(x=0\) compare normalized Taylor coefficients in each true clock cell,
bounding the trial remainder by the sum of the absolute differentiated
mode coefficients at order nine divided by \(9!\). This gives errors below
\(2\,10^{-14}\) against RT for all four fields. The independent constant
term margin for the RT \(k\) polynomial leaves \(\widetilde k(s,0)>.25\).
Until a first zero,
\(\widetilde k_x\ge-1.51\widetilde k-.34\epsilon\), whence
\(\widetilde k\ge.25e^{-1.51\cdot8}-8(.34\epsilon)>0\).
Likewise \(\widetilde a\ge(1-3\,10^{-14})e^{-8}-8(.34\epsilon)>0\).
Thus dividing the metric residual by \(1+\widetilde k\) is harmless.

**The characteristic edge.** On \(0<x\le.05\) the difference quotient
\(J_Q=(Q(s,x)-Q(s,0))/x\) has damping
\((1-a)/x-a(2k-1)>.46\) along \(\mathcal T\).
The rest of its equation is bounded in absolute value by 5. Indeed
\(|q_x|\le.7,\ |k_x|<.8,\ 1-a\le x\). Extract the diagonal \(Q\)
term and use \(|F_q|\le\max(6(1+k)q^2,3k)\) with the global bounds,
and \(|F_k|\le5(.35)\) at fixed edge \(Q\). The initial quotient is
below 2 by §2. Every backward characteristic stays in this interval,
so \(|J_Q|\le12\). Set \(x_0=3\,10^{-7}\) and on \(x\ge x_0\) restrict to
\[
 s\ge\int_{x_0}^x\frac{du}{1-e^{-.49u}},\qquad s\le iT .
\]
Each backward characteristic reaches \(x_0\) within this set by the
speed bound. All earlier radial points on the same outgoing cone also
belong, taking all clocks below \(x_0\).

**Comparison.** Use errors in physical units
\[
 w=|\Delta Q|,\quad z=|\Delta q|,\quad
 P=|\Delta\log(1+k)|+\frac{|\Delta a|}{1.1a}.
\]
Here differences are against the trial. At the edge \(w,z\) cost
their respective physical errors from the interface plus
\(\tau=2\,10^{-14}\), and \(P\le1.1\,10^{-6}+2\tau\) since \(a=1\).
Bootstrap \(z,P\le.001\). Then \(\widetilde a/a\le1.1\) and
\(|\Delta k|\le1.51P<.002\). Let \(q_*,K_*\) bound both solutions
in absolute value on a cell, using the local trial envelopes enlarged
by .001 and .002 respectively and capped at .35 and .51.
Let \(Q_*,D_*\) bound \(|\widetilde Q|,|\widetilde Q_x|\).
Set
\[
 \begin{split}
 A_*&=\max(0,2K_*-1),\qquad B_*=\max(6(1+K_*)q_*^2,3K_*),\\
 G_*&=\max\{(1+K_*)(2Q_*+3q_*),
  1.1(Q_*+D_*+2(1+K_*)q_*^3+3K_*q_*)\}.
 \end{split}
\]
The one-sided derivative inequalities are
\[
 z_x\le w+.34\epsilon-z,\qquad
 P_x\le4q_*z+.34\epsilon(1+e^x),\qquad
 a^{-1}\mathcal T w\le A_*w+B_*z+G_*P+.17\epsilon e^x .
\]
In \(P_x\) the negative term \(-|\Delta k|\) from the logarithm
pays for the ratio derivative, which costs at most
\((\widetilde a/a)|\Delta k|/1.1\) plus residual. For transport,
extract the true diagonal first. At trial \(Q\),
\(|F_k|\le2Q_*+3q_*\) since \(2q_*^2<3\). The change of transport
speed pairs with the change in multiplier to give
\(\Delta a(\widetilde F+\widetilde Q_x)\), covered by the other
coefficient in \(G_*\). Use a maximum because \(P\) sums both errors.

Through \(x_0\), \(w\le1.7\,10^{-7}+\tau+12.52x_0\).
Integrate the two radial inequalities with their global coefficients
and omit damping to initialize the comparison. Split \([x_0,8]\)
geometrically into 4096 cells. Given bounds \(W_l,Z_l,P_l\) at a
left endpoint, put \(h=r-l\) for the cell width and
\[
 c_l=\frac{h}{\max(e^{.49l},e^{.75l}/1.23)-1}.
\]
For any prefix of the cell with supremum \(W\) of \(w\), use
\[
 \begin{aligned}
 Z_* &=Z_l+h(W+.34\epsilon),\\
 P_* &=P_l+h(4q_*Z_*+.34\epsilon(1+e^r)),\\
 W &\le W_l+c_l(A_*W+B_*Z_*+G_*P_*+.17\epsilon e^r).
 \end{aligned}
\]
The last inequality integrates along the incoming ray and uses
\(a/(1-a)\). The coefficient remaining on the left after substitution
exceeds .9998 in every cell. With the resulting upper \(W\), pass
\(W,P_*\) to the next cell and use
\(Z_r=e^{-h}Z_l+(1-e^{-h})(W+.34\epsilon)\).
The prefix bounds for \(Z_*,P_*\) are below .000408, closing first
contact by increasing radius. The settling set below a given radius
is compact and its lower clock boundary is continuous, so the same
argument covers contact there. At \(x=8\) the checked conclusions are
\[
 |Q-\widetilde Q|<.0004,\qquad |q|<.002,\quad k<.00049,\quad a<.00055 .
\]

**Projection onto the launch.** Integer endpoint sums give
\[
 G(s)=2^{-64}\left[31788624111690107\cos(\pi s/T)
 -34013486246582753\sin(\pi s/T)\right].
\]
The other coefficients cost \(<3.7\,10^{-8}\) in absolute sum.
Thus \(|G|<.00253,\ |G'|<.0047\). On launch relabel by \(v=r/R\).
Put \(V=\sqrt{R_0/R}\ge10^{30}\). We have \(C>e^8\) and
\(iT-\log(CV)=\log V\). The travel time from \(x_0\) to 8 plus excess
travel time beyond 8 is bounded by
\[
 \frac1{.49}\log\frac{e^{.49\cdot8}-1}{e^{.49x_0}-1}
       +\frac{1.23e^{-6}}{.75(1-1.23e^{-6})}<41<\log V .
\]
Hence the settled domain reaches the launch through \(\log(CV)\).
More explicitly extend its lower clock boundary from 8 by integrating
\(1/(1-1.23e^{-.75x})\). On this domain bootstrap \(|Q|\le.003\)
beyond 8. Radial integration gives \(|q|\le.003,\ k\le.00049,\)
\(a\le.00055e^{-.99951(x-8)}\). Consequently \(|F|<.0031\).
The excess time and the integral of \(a\,ds\) are bounded by
\(.00055/[.99951(1-.00055)]\). Multiplying by \(.0031+.0047\)
covers both the change of \(Q\) and the harmonic time shift.
This closes the bootstrap and yields on \(1\le v\le V\)
\[
 |Q(0,v)-G(iT-\log(Cv)+8)|<.000405,\qquad |Q(0,v)|<.00294 .
\]
At \(r=R\) the mass bound \(1-d\le.00049 e^8/C+2(.003)^2\)
gives \(Y=q^2-\frac12\log d<.000262\).

## 4. Escape and the domain used by the flux argument

Measure length and mass in \(R\), use \(x\) for ordinary dimensionless
radius and move \(u=0\) to the launch. The unit change relabels incoming
rays monotonically by §2. The inner label is \(v_0=1/C\), still the
same ray through marginality. Write \(M_0\) for the finite launch mass,
and
\(\alpha=.0028 e^{-4T}/C>9\,10^{-10}\).
On each finite rectangle after launch through \(u_A\), apply §1
while \(\lambda\ge0\), with \(x\ge\alpha\).

A cut going to arbitrarily large radius has \(\lambda>0\) by
Raychaudhuri. At fixed labels earlier cuts reach at least the same
radii by \(\nu<0\). Conversely if an untrapped rectangle at a limiting
cut reaches \(x>2M_0\) on a finite label, the expansion there is
positive, hence positive all the way in. Continue a little farther in
time on this rectangle with \(x\ge R_*>2M_0\) at its outer edge.
This occurs strictly before \(u_A\). On any larger finite truncation
a first zero farther out would give \(x=2m\le2M_0\), impossible. Also
\[
 \log\frac{\kappa(0,v)}{\kappa(u,v)}
 =\int_0^u\frac{2(-m_u)}{x d}\,du'\le\frac{2M_0}{R_*-2M_0}
\]
there. Since \(\kappa(0,v)=1/d(0,v)\ge1\), \(\lambda=\kappa d\)
has a positive lower bound beyond that label. These cuts escape.
Applying this first to launch, then at the supremum of escaping times,
proves existence of an interval \([0,u_H)\), \(0<u_H\le u_A\).
Section 1 gives a regular limiting slice on every finite rectangle with
\(x(u_H,v)\le2M_0\). Each later regular point in the characteristic
development has its incoming past, so it cannot exceed this bound for
\(v\ge v_0\). Smaller labels have radius at most \(v_0\). Future causal
curves have nondecreasing null coordinates. Thus the endpoint is the
event horizon for the end constructed below. On escaping cones,
\[
 M_B(u)=\lim_{v\to\infty}m(u,v)\le M_0,\qquad
 M_B(u)\ge m(u,v_0)\ge m(u_A,v_0)\ge\alpha/2 .
\]
Monotonicity in \(u\) gives the limiting mass before any decay estimate.

## 5. Revised cylinder estimate

Use the [exterior identities and inequalities](exterior_transfer.md)
§§2–5 with the constants here. All comparisons apply on finite
escaping intervals, up to any first \(Y_1=.014\) at \(x=1\).
Write \(t=\int_0^u b(u',1)\,du'\) and \(y=x/(t+x)\).
The near comparison for \(v\le V\) now takes
\[
 A=.00367,\quad B=.0043,\quad N=.12265,\quad H=.0336,\quad D=.0004.
\]
For \(|Q|\le Ay+B/x^2\), radial integration bounds
\(|q|\le Ay+N/x,\ k\le H/x+Dy^2\), since
\(c_0=2(\sqrt{.014}+B)^2<.03008\) and the same split .0023
works with the new \(A\). Hence \(v\le1.05(t+x)\).
The transport source is \(\mathcal R=2kQ+2(1+k)q^3-3kq\).
Its two pure scalar terms have opposite signs.
The estimate \(2(1+H+D)(N^2/H+A^2/D)<3\) gives
\(|\mathcal R|\le(H/x+Dy^2)(5Ay+(2B+3N)/x)\).
With \(J=5HA+.607D(2B+3N),\ J_3=H(2B+3N)/3\), the four kernel
integrals in [§2](exterior_transfer.md#near-labels) give
\(.00294+J+7.5DA<A,\ J_3<B\).
For \(v>V\) the same far formula there uses only
\(c_0<.03008,\ |Q(0,v)|\le.35,\ A<.35\) and unchanged \(B,N,H,D\).
In particular it dominates the near comparison at the join.
Both branches give \(v\le4(t+x)\) and uniform \(d\ge\delta>0\)
outside the cylinder. This requires no data at spatial infinity.

On crossing \(x=1\) set \(ds=\lambda_1\,dv\), with \(s=0\) at launch.
Then \(s=t\) there and \(1+s\le v\). Take \(X=(1+1.5s)^{3/5}\).
On the incoming segment \(1\le x\le X\), \(t+x\ge1+s\).
Thus \(xk\le K=.0346,\sqrt x |q|\le M=.13025\), using
\(H+1.5^2D<K,\ N+1.5A<M\) and the far estimate.
Put \(Z=-x\psi_u|_v/b,\ W=q-Z,\ P=Q+kq,\ \varpi=P(s,X)/X\).
The [wedge argument](exterior_transfer.md#3-the-moving-region-and-the-virial-estimate)
applies to every fixed \(x\ge1\), since its inner endpoint always
has mass at least \(\alpha/2\) by §4. It gives
\[
 \int bd f^2\,du \le x^2/(2\alpha),\qquad f=q,Z .
\]
The code verifies the divergence identity behind this bound and
the [projection cancellation](exterior_transfer.md#4-why-the-projection-controls-the-response)
with both signs of scalar flux. In particular the projection uses
\(G_b=-kq^2-(k-\log(1+k))/4\le0\), so the moving endpoint has
nonpositive contribution. The two response estimates there have
\(C_W<.030,\ C_I<1.072\). For \(I=\|\sqrt X\varpi\|_2\),
\(U=\|W_1\|_2\), the checker reconstructs the response polynomial
\(aU^2+b_*UI+cI^2\) by polarization, then completes the square against
\(-U^2\). At every endpoint \(S\) this yields
\[
 Y_1(S)\le D_0+2\int_0^S q_1\varpi\,ds,\qquad
 D_0=Y_1(0)+2(KM^2+K^2/8)+(c+b_*^2/[4(1-a)])I^2 .
\]

The [incident estimates](exterior_transfer.md#5-the-incident-term-and-first-contact)
now split at \(L=e^{14T}\). Set \(p_1=(1+K)A,\ p_3=B+KN\).
The two far norm remainders \(f_j,\ j=0,1\) use the formula there at
\(V=10^{30}\), with the inverse cube already charged globally for \(j=1\).
The checked bounds are
\[
 \begin{aligned}
 I&\le p_1\sqrt{1.5^{.6}/.4}+p_3/\sqrt3+f_1<.01172,\\
 E&=\int_{v\le L}|\varpi|ds
 \le14T(2/\pi)(.00253)+(J_3+KN)5/6\\
 &\hspace{16mm}+(J+KA)5/3+(7.5DA+.000405)14T <.057322,\\
 B_{\rm late}&=2\int_{v>L}|q_1\varpi|ds
 \le \frac{2}{\sqrt{2\alpha(.972)}}
 \left[p_1\sqrt{1.05/L}+p_3 L^{-1.3}/\sqrt{3.9}+f_0\right]<.00105 .
 \end{aligned}
\]
For the harmonic term \(ds\le dv\), so the integral has at most
fourteen periods of the absolute sinusoid in \(\log v\), independently
of phase. On the early segment apply \(|q_1|\le\sqrt{Y_1}\) and
integrate the square root of the running upper bound. The late pairing
is added once. With the **unrounded** bounds for \(D_0,E,B_{\rm late}\),
\[
 Y_1\le(\sqrt{D_0}+E)^2+B_{\rm late}
 \le .011175142 < .014 .
\]
Consequently the estimates hold on every escaping cut.

## 6. Infinity and the final mass

For fixed \(p>0\), \(t\to\infty\) as \(u\uparrow u_H\).
Otherwise a sufficiently large finite \(v\) could never meet the
cylinder by \(v\le4(t+1)\) at a crossing and would satisfy
\(x\ge v/4-\sup t>2M_0\) through the limit, contradicting §4.
The following estimates allow constants depending on this member.

For \(x\ge1\) trace back along the incoming ray to the original cone.
This stays outside the selected generator. Both §§2 and 5 bound
\(|q|\) and bound \(d\) away from zero. Since the original mass is
finite, \(k=O_p(1/x)\) throughout. Integrating \(h_u|_v=bkq/x\) with
\(x_u=-b\) from the initial compact \(h\) gives \(h=O_p(1/x)\).
For the iteration work throughout the original-to-escaping history at
\(x\ge x_b=1/R\), the original radius 1 in these units. The selected
generator stays inside, so the first bound for \(h\) applies all the
way back to the original cut, also at \(x_b\). In particular
\(\psi=h-q\) is uniformly bounded there. Integrating
\((x\psi)_x=h\) from \(x_b\) gives \(q=O_p((1+\log x)/x)\).
Integrating \(h\) back to the original cut once more now bounds
\(h=O_p((1+\log x)/x^2)\), integrable in \(x\). Repeating the radial
integration gives \(q=O_p(1/x)\), and the last incoming integration
gives \(h=O_p(1/x^2)\). On the bounded region \(1\le x\le x_b\)
after launch one simply uses the uniform bound on \(q\) from §5.
Thus \(g_\infty(u)\) is finite and positive
on each cut and
\[
 m=M_B+O_p(1/x),\quad g/g_\infty=1+O_p(x^{-2}),\quad
 b/g_\infty=1-2M_B/x+O_p(x^{-2}).
\]
In the retarded clock \(dU_B=2g_\infty\,du\) the physical metric
has cross term \(-2(g/g_\infty)\,dU_B\,dx\) and time coefficient
\(-gb/g_\infty^2=-1+2M_B/x+O_p(x^{-2})\). Hence the monotone limit
on each cut agrees with the Bondi mass in the clock normalized at infinity.

For smoothness at infinity work on any compact interval from the
original cone to an escaping cut. Use the original radius in units
\(R\) to label rays, so \(\lambda=1\) initially. First, §2 gives
divergence of launch radius in that label. Choose a finite label
at which the launch radius exceeds twice the finite **original**
mass \(M_{\rm init}\). All larger labels and earlier times then
have radius at least this fixed \(R_*>2M_{\rm init}\) by the two
null signs. The §4 flux estimate from the original cone to launch
gives \(\kappa\ge\exp[-2M_{\rm init}/(R_*-2M_{\rm init})]\).
Thus \(\lambda=\kappa d\) has a uniform positive lower bound there.
After launch, at a sufficiently large finite launch label on the
chosen last escape cut, repeat the estimate of §4 with \(M_0\).
Composing the increasing label maps, radius grows at least linearly
in the original label on the whole strip. In these labels
\(\kappa\) is also bounded above by its initial value. Integrating
\((\log(-\nu))_v\) therefore gives bounded \(b\) at large radii.
With \(z=1/x,\ F=x\psi,\ H=x^2h\) the equations are
\[
 F_z=-H,\quad m_z=-d(zH-F)^2,\quad(\log g)_z=-2z(zH-F)^2,
 \qquad
 (\partial_u+bz^2\partial_z)H=-2zbH+2mg(z^2H-zF).
\]
On a collar ending at fixed \(z_0>0\), truncate to the left by a
large incoming ray. Its boundary is characteristic, the other one
outgoing for this transport. The initial \(H\) vanishes near infinity.
Each spatial derivative of the radial integrals uses one fewer
derivative of \(H\). Successive transport estimates by Grönwall
therefore bound every derivative independently of the truncation.
Time derivatives follow from transport and the radial equations with
smooth traces at \(z_0\). The next-order bounds give continuous limits
of all derivatives. The conformal metric
\(-4z^2gb\,du^2+4g\,du\,dz+d\omega^2\) extends smoothly and
nondegenerately to the null end. Physical outgoing affine length is
infinite by the differential \(g\,dx\). The affine differential along
the conformal boundary is \(g_\infty du\) up to a constant, from its
\(uu\) Christoffel symbol. Its integral diverges since \(g_\infty\ge b_1\)
and \(t\) is unbounded.

Finally for every fixed \(x\ge1\), \(b(u,x)\ge b(u,1)\) and the wedge
estimate give \(\int_0^\infty d q^2\,dt\le x^2/(2\alpha)\).
The time average of this integrand vanishes pointwise in \(x\).
The integrable bound on \(q^2\) just proved allows dominated convergence
after radial integration. Thus the time average of
\(M_B(t)-m(t,1)=\int_1^\infty d q^2\,dx\) tends to zero. The cylinder
mass has a limit because \(dm(t,1)/dt=d_1(q_1^2-Z_1^2)\) is absolutely
integrable by the two wedge estimates. Since \(M_B\) has a limit too,
these limits coincide. Restoring units and using
\(d_1\ge e^{-2Y_1}\) gives
\[
 .0014R_n\le M_f\le \tfrac C2(1-e^{-2(.011175142)})R_i
 <33.16R_i .
\]
The numerical record uses the unrounded \(Y_1\) upper bound for the
exponential. The argument takes the infinite-time limit separately for
each fixed member, leaving only uniform constants in the conclusion.
