# A one-turn certificate for the signed family

## Claim and assumptions

Use the normalization of the
[transfer supplement](../../paper/stage4_transfer/stage4-transfer.tex).
Let \(f\) be the rising background wave, \(W_1\) the prescribed
physical trial, \(V\) the true growing vector in physical variables,
and \(Q_2\) the quadratic profile. Denote the reflected wave on the
\(j\)-th physical section by \(\widehat W_j\). The weight \(q_w\)
is the linear polygon with ordinates given by the 129 integers
in [weight.json](../escape-independent/weight.json) divided by 10000.
Use \(\|u\|_w=\sup|u|/q_w\). Direct integer tests give
\(1/41<q_w<.53\) and Lipschitz constant below 68.

Assume the regular RT solution in the prescribed gauge, parity, echo
and the joint weighted \(2^{-277}\) correction. Use the
[regular characteristic problem](../../paper/stage4_transfer/regularity.tex),
its first variations, the optical and physical identities, and the
[continuum comparison principle](../../paper/stage4_transfer/comparison.tex).
For the spectral premises take the signed optical map \(\mathscr A\),
growing eigenpair, normalized left functional \(\Lambda\), and inner
projection \(\Pi\) in the [induction argument](../../paper/stage4_transfer/induction.tex).
In particular take
\[
\begin{gathered}
 m_*=100.15346556405219474910905,\qquad
 |\mu-m_*|<5.5\cdot10^{-14},\qquad |\eta-1|<1.12\cdot10^{-15},\\
 \|\mathcal J_0(W_1-V)\|_H<1.85\cdot10^{-17},\quad
 \|\mathscr A\|<2010,\quad\|I-v_*\Lambda\|<3800,\quad
 \|\mathscr A^j\Pi\|\le136000000(.9)^j\quad(j\ge0).
\end{gathered}
\]
Here \(\mathcal J_0 u=J^2u(Y)\), \(v_*=\mathcal J_0 V\),
\(\eta=\Lambda\mathcal J_0W_1\), and the two remaining complementary
directions are the time and radius gauges with multipliers \(1,\rho^{-1}\).
The projection estimate includes \(j=0\). The apex and continuation
arguments for the spacetime remain separate.

Put \(t_j=\eta p\mu^j\), \(\epsilon=.0000151\), and take \(n\)
to be the first index with \(|t_n|\ge U\), where
\(U=22\epsilon\) for \(p>0\) and \(24\epsilon\) for \(p<0\).
For \(-3.39\cdot10^{-90}\le p\le3.11\cdot10^{-90}\), \(p\ne0\),
the checked numerical implications give \(n\ge44\) and
\[
 E_{n-5}:=
 \frac{\|\widehat W_{n-5}-f-t_{n-5}V-t_{n-5}^2Q_2\|_w}
      {|t_{n-5}|^2}<.001632 .
\]
The ensuing four predecessor resets and one signed cut meet every
specified launch budget. The early edge is controlled at matched
physical times through \((n-4)T\). For \(p=0\) the background
identities suffice and neither \(n\) nor this quotient is defined.

## 1. Input and comparison checks

[Rebuild](rebuild.py) produces the intermediate objects in a fresh
directory. [The checker](chain.py) compares the 645 packet hashes in
slab and node order between the optical and flow calculations. It
matches the five terminal packets again to both the small window and
reset inputs. On the signed stencils it checks both sets of nine
terminal packets and the common zero node on every slab. It matches
the weight, profile files, RT input, ray clock, coefficient file
and the per-column terminal files before composing estimates.

### Base and trial transport

The [optical chart](../trial-reconstruction/README.md) and the
[separate fixed-label comparison](../trial-independent/transport.md)
are regenerated. The latter evaluates polynomial defects with
[exact decimal packing](../trial-independent/defects.md), then uses
integer cell ranges and a positive comparison on 1024 radial cells.
Its dual norm is base magnitude plus \(2^{-14}\) times tangent
magnitude. In the [interface](transport_bridge.py) the four momentum
and slope launch prices come from the chart. The four density and
slope prices are bounded by the first jump from unit density and
zero tangent. All 129 first and previous faces are checked, with
strictly positive inclusion slack on each slab. At the last slab
the unscaled tangent errors in \(\delta L,\delta M,\delta L_y,\delta M_y\)
are bounded by
\[
 (3.907\cdot10^{-22},\ 2.788\cdot10^{-21},\
   6.564\cdot10^{-21},\ 9.981\cdot10^{-20}).
\]
The base prices are these same numbers divided by \(2^{14}\).
This identifies a uniform bound on the slab, which is needed because
the crossing time varies. The trial and base prices need no nonlinear
induction.

### Actual paths and the corrected polynomial

[The new flow driver](flow.py) regenerates 2967 packet occurrences
and 20769 nodal charges. These are \(129(5+9+9)\) occurrences with
one shared signed zero node per slab. Use the
[polynomial defect argument](../negative-independent/defects.md),
[range argument](../negative-independent/ranges.md) and
[comparison supplement](../../paper/stage4_transfer/comparison.tex).
The positive cut is obtained by numbering its actual files in the
order expected by the unsigned interpolation in \(\theta=i/8\).
No sign of a stored field is changed. The launch routine uses
\(-24\epsilon\theta\), so replace its trial input by \(-W_1\) on
this call only. Its comparison target becomes
\(P_0+24\epsilon\theta W_1+(24\epsilon\theta)^2Q_2\).
The quadratic term and constraint equations are unchanged.
The positive and negative files are read in separate directories.

Each comparison uses 16 substeps per slab, 1024 spatial cells and
4096 characteristic cells. The full trace is tested, including
\(L>.21,\ g<7,\ |N|<13,\ |M/L^2|<30,\ d/R<170\), and strict
guard inclusion. The terminal cell bounds cover all substeps of
slab 128. [flow.json](flow.json) records the maxima, scales via
the mode conventions below, hashes of the plans, ranges, error
prices, terminal files and traces. Reconstruct doubles as their exact
binary rational values. The flow generation uses the directed
arithmetic in the [comparison kernel](../negative-independent/kernel.hpp)
including its runtime environment and floating-point exception tests.

* The zero-cut witness for RT has a constant error below
  \(1.897\cdot10^{-18}\), a weighted momentum column \(A_h\) below
  32.860 and simultaneous unit forcing gain below 169.487.
  Add \(41(2\cdot10^{-39})A_h\) for the difference of \(P_0\) and
  \(f\), verified in §2. The sum is below \(10^{-17}\). The
  \(1.1\cdot10^{-9}\) guard thus contains the entire \(10^{-9}\)
  tube about **exact RT**. The bootstrap to first contact uses this
  same column for any two exact paths in the tube, and for their
  linearization. The constant witness error is paid only in placing
  the tube.
* For the corrected stencil, the zeroth and first coefficients are
  replaced by the true background and growing variation using the
  [low-order correction argument](../../paper/stage4_transfer/interpolation.tex).
  The zero and first sweeps enclose the replacements before pricing the
  residual of order two and higher. At \(a=3.63\cdot10^{-14}\) divide
  the small forced column by \(a^2\). Every remaining defect or jump
  term has degree at least two, so at \(|t|\le a\) multiply its
  price by at most \(t^2/a^2\). The common comparison stays valid
  at this smaller forcing by positivity. For the pure launch
  \(f+tV+t^2Q_2\) the resulting error from the corrected proposal is
  at most \(4.057\cdot10^{-8}t^2\) in \((\log L,M)\).
* In contrast, the error between the actual and pure paths for
  initial discrepancy \(et^2\) costs \(et^2 A_h\) in the **base**
  comparison. This distinction matters in the physical section.
  Neither the zeroth-order error nor a fixed numerical floor is
  divided by arbitrarily small \(t^2\).
* For predecessors \(R=3.63\cdot10^{-6}\), set
  \(\delta_0=2\cdot10^{-25}\). The constant, linear and quadratic
  prices \(b_0,b_1,b_*\) are bounded after division by \(r^2+\delta_0\)
  by \(b_0/\delta_0+b_1/(8\cdot10^{-13})+b_*\) since
  \(2\sqrt{\delta_0}>8\cdot10^{-13}\). Divide the first column by
  \(R^2+\delta_0\) and charge it at \(r^2+\delta_0\). The second
  column is the unscaled weighted response. Each signed comparison
  uses a constant, a nonnegative \(\theta=|t|/(24\epsilon)\)
  column and a weighted response. The full swept bounds permit
  \(10^{-11}\) weighted launch error and stay below \(10^{-9}\).

## 2. Physical profiles and a frozen weighted row

The base profile is reconstructed from the RT dyadics by
[profiles.py](profiles.py) using the certified series calculus of
[the trial reconstruction](../trial-reconstruction/). The coordinates
are \(X=Y(\xi)\), \(J=-Y'>0\). At the base crossing put
\[
 a=1-Y(\rho),\quad y=\frac{Y(\rho\xi)-Y(\rho)}{a},\quad
 E=e^{-T}/a,\quad L^{-1}=e^T\rho J(\rho\xi)/J(\xi).
\]
Both \(X\) and \(y\) run **downwards** from 1 to 0. Use
\(A=\partial_s w_*(0,\cdot)\) and \(C=A+f+X f'\).
The [profile bounds](profiles.json) include
\[
 \|A\|_w<132,\quad \|C\|_w<77,\quad
 \sup\sqrt2/(J^2 q_w(Y))<105,\qquad
 \sup\rho J(\rho\xi)/J(\xi)<.817 .
\]
The third expression follows from the anchored norm and
Cauchy–Schwarz. For the two dyadic modes apply \(2+X\partial_X\)
to the prescribed scalar polynomials. This gives
\(\|W_1\|_w<3.0824,\ \|Q_2\|_w<.192\),
\(\|W_1'\|_\infty<29.4,\ \|Q_2'\|_\infty<6\).
Direct subtraction after composition gives
\(\|P_0-f\|_\infty<2\cdot10^{-39}\) and derivative error below
\(10^{-34}\).

For terminal variations \(l=\delta L,\ m=\delta M\), the
fixed-clock response before reflection is
\[
 a_1m+b_1l+\sigma I(y)+\chi I(1),\quad
 I(y)=\int_0^y l,\quad
 (a_1,b_1,\sigma,\chi)=(E/L^2,2f/L,f'/E,-C/E).
\]
This follows from the moving functional in §4 with \(w=-f\)
and \(f_0=-A\). Add \(m_*W_1(X)\) to the trial response before
differentiating. The signed residual is its negative. With dots
denoting optical derivatives, the derivative error in physical radius
costs, pointwise, at most
\[
 J^{-1}\big[
 (|\dot b_1+\sigma\dot y|+|\dot\sigma|+|\dot\chi|)e_l+
 |\dot a_1|e_m+|b_1\dot y|e_{l_y}+|a_1\dot y|e_{m_y}\big].
\]
Indeed \(\dot I=l(y)\dot y\), and each integral error is at most
\(e_l\). Using §1 gives the physical derivative residual below
\(2.304\cdot10^{-13}\).

For the column \(A_h=(z,m)\) in log density and momentum use
\(d\nu=L\,dy/E=dX\). The integral coefficients are \(f'-C\)
and \(-C\). Charge each angular cell by its enclosed \(X\)-diameter
times the largest \(z\) on any incident label cell. The integral
from 0 to \(y\) uses the current and **later** angular cells.
The complementary integral uses the current and earlier cells.
Both include the current cell in full. With the local costs
\(a_1 m+2|f|z\) and division by the minimum possible weight at
the output, the maximum is below 1350.309.

### Radial enclosure rule

[grid.py](grid.py) uses \(2^{-172}\) directed endpoints. For a
degree-\(d\) polynomial \(\sum c_j T_j(2x-1)\) use
\(x=(1-\cos\theta)/2\) and coefficients \((-1)^j c_j\).
Cosines of the dyadic mesh angles follow by repeated half angles,
integer square root and reflection. Normalize the coefficients by
their absolute sum, round to multiples of \(2^{-30}\), and replace
cosines by integers on the same grid. Charge the absolute coefficient
residual against the true cosines first, then the rounded coefficient
mass against the largest certified cosine error. An exact absolute
sum below \(2^{62}\) before each integer matrix product bounds every
partial sum regardless of the reduction order. Outside the matrix
product use unbounded integers. The endpoint hull of a cell on
\(N\) equal angular intervals is extended by
\(10\sum j^2|c_j|/(8N^2)\), by the linear interpolation remainder.
The series remainder is charged separately, once. The physical
profiles use 65536 cells. The weight minimum tests both ends and
every internal knot. An exact seam touches both incident cells.

## 3. Window, transient and uniformity in the parameter

The [boundary calculation](boundary/README.md) first provides uniform
physical derivative bounds through order three, the spatial and
temporal displacement costs 134 and 168, and the two gauge coefficients.
Its estimate on the *perturbed* edge need not be assumed at this stage.
The [window calculation](window/README.md) combines those bounds with
§§1–2 and the spectral hypotheses. The regularity argument for \(V\)
uses the diagonal transport and a \(C^0\)-to-\(C^1\) source before
absorbing any slope. The resulting trial-to-eigenvector slope
correction is below .000012. The terminal Taylor calculation on
\(2^{20}\) closed radial cells gives
\[
 |\tau_{\rm hit}-\tau_*|\le .796|t|,\qquad
 \|\text{nominal signed remainder}\|_w\le N_2 t^2,\qquad
 N_2=\frac{73015000715516}{2^{44}}<4.151.
\]
Here the crossing is the true one and the remainder is the corrected
proposal evaluated there with the linear clock subtraction. The
nominal estimate uses the true image weight. The hypotheses are
\(|t|\le3.63\cdot10^{-14}\), both inputs within \(4|t|\) of \(f\),
and \((38e+5\cdot10^{-8})|t|<4\cdot10^{-13}\).
The two flow errors of §1 cost at most 1412 times the weighted
input discrepancy and 700 times the uniform forcing error before
weight conversion. Hence
\[
 E_{j+1}\le
 \frac{N_2+41(700)(5\cdot10^{-8})+1412 E_j}{100.15^2}.
\]
In particular the new inhomogeneous term is below 4.153.
The 1412 term uses the same homogeneous column at every time on
the final slab. The extension price for the two integrals can use
the sum of their actual measure masses, which is one. Their common
cell was already overcharged in the frozen estimate.

For completeness, the [rational induction](chain.py) reaches this
regime without an initial lower bound on \(|p|\). With \(a=A\),
\(c_b=C\) the initial direction is
\(Z_{\rm in}=W_1+(\beta-\alpha)a-\beta c_b\). Write
\[
 z_j=\mathcal J_0^{-1}\mu^{-j}\mathscr A^j
       (\mathcal J_0 Z_{\rm in}/\eta-v_*).
\]
Then \(t_0(V+z_0)=p Z_{\rm in}\) exactly, and the signed linear
return sends \(V+z_j\) to \(\mu(V+z_{j+1})\). The gauge contribution
is bounded using \(|\beta-\alpha|<.015,\ |\beta|<.014\).
On the gauge subspace the power polynomial is
\[
 \frac{(\rho^{-1} I-\mathscr A)+
             \rho^{-j}(\mathscr A-I)}{\rho^{-1}-1}.
\]
The ray interval gives \(2.87<\rho^{-1}<2.88\). Apply the inner
and gauge projections to \(\mathcal J_0(W_1-V)\), with the growing
projection removed by normalization. Since \(2.88/100.15<.0288\),
the bound on \(\|z_j\|_w/(.0288)^j\) is at most
\[
 \frac{105(1.85\cdot10^{-17})
 [136000000+(4020+3.88)(3800+136000000)/1.87]+.015(132)+.014(77)}
 {1-1.12\cdot10^{-15}}<4 .
\]
The slope and ray-time estimates are proved in
[the window bounds](window/README.md). Apply
[the transient comparison](../../paper/stage4_transfer/induction.tex)
with \(z_j\) subtracted in the linear term and denote the resulting
normalized error by \(b_j\). At \(j=0\) it is just
\(\|Q_2\|_w<.192\). For \(|t_j|<4\cdot10^{-44}\) and
\(b_j\le3\cdot10^{26}\), the two paths lie within \(456|t_j|\)
of RT. Subtraction of the transported transient gives forcing
\(10^{16}(456)(152)(.0288)^j t_j^2\) by the source Hessian.
The clock displacement is at most \(140|t_j|\), and the log density
and momentum changes relative to the crossing are bounded by
\((1200,4000)|t_j|\). The exact checks in **steps** substitute these
numbers in the second differential bound and obtain
\[
 b_{j+1}\le .15 b_j+2\cdot10^9+10^{26}(.04)^j .
\]
Summing the two geometric progressions bounds \(b_j\) by
\(.192(.15)^j+2\cdot10^9/.85+
  10^{26}((.15)^j-(.04)^j)/.11\), below the bootstrap ceiling.

At the two parameter extremes the code checks
\((1+1.12\cdot10^{-15})|p|\mu_+^{43}<U\) where
\(\mu_\pm=m_*\pm5.5\cdot10^{-14}\). Thus \(J_0=n-21\ge23\).
The preceding smallness assumption holds up to \(J_0\) by first
exit. At this **relative** index,
\(|t_{J_0}|\ge U/\mu^{21}\). Thus
\(E_{J_0}\le b_{J_0}+4(.0288)^{23}100.16^{21}/(22\epsilon)
<4.83\cdot10^{10}\).
For \(k=0,\dots,16\) use \(r_k=U\,100.15^{k-20}\) and cap the
weighted distance to \(f\) by
\[
 h_k=r_k\big[3.0824+105(1.85\cdot10^{-17})+
                     r_k(.192+e_k)\big].
\]
Here \(e_k\) is the conservative recurrence with 53 in place of
the new inhomogeneous term. Each of the 16 inputs satisfies the
three hypotheses above. The recurrence with the new constant lies
below the conservative one by monotonicity. Both are rounded up on
a \(2^{-200}\) grid. Their [final bounds](induction.json) are
.00730 and .001632 respectively. This proves the indicated entry
bound for every allowed nonzero parameter.

At earlier sections ending by \((n-i)T,\ 4\le i\le10\), the input
distance is at most \(1.12\cdot10^{-11}100^{4-i}\), by the same
bounds or the earlier \(8|t|\) bound. For
\(\delta=34.75(1.12\cdot10^{-11})100^{4-i}\), the
[matched-time estimate](../../paper/stage4_transfer/induction.tex)
yields
\[
 d_w=\delta\{\exp(.516+2.2(1.723+\delta)+3\delta)+134+168\}
       +13(\exp(3\delta)-1),\qquad
 d_k=1.65\{\exp((3.84+d_w/4)d_w)-1\}.
\]
Indeed the fixed-label difference alters the clock by at most
\(\delta\) and the radius along the segment at rate at most
\(2X(1-X)\delta\). The two displacement caps charge just these
two changes. Integrating the radial log lapse controls its oscillation
and thus the normalized edge ratio. The code bounds exponentials by
\((1-x/2^{70})^{-2^{70}}\) with upward rounding. Uniformly the three
differences in \(Q,q,k\) are at most
\((1.616\cdot10^{-7},8.08\cdot10^{-8},1.024\cdot10^{-6})100^{4-i}\).
This supplies the perturbation allowances used in the joint edge
strips of the [boundary proof](boundary/README.md). There is no
dependence of the induction on the perturbed strips.

## 4. Reset sections at the true clock

[The template proof](templates/README.md) supplies an exact rational
time polynomial and a reflected target \(P\) per family. For
\(Y_0=\int_0^y L,\ E=Y_0(1),\ X=Y_0/E,\ w=EM/L^2,\ S=\tau-\log E\),
the checked nominal prices at that proposed time are
\[
 J_c\ge |S-T|,\qquad
 J_w\ge\frac{|EM+L^2 P(X)|}{L^2 q_w(X_{\rm true})}.
\]
The numerator is bounded after time substitution by a residual
recurrence on the real amplitude interval. The weight is minimized
over an image padded by \(10^{-5}\). We now justify this padding and
the transfer to the true section.

[The separate moving calculation](moving.py) starts with the full
terminal polynomials before time substitution. On each window put
\(500\tau-257=c+b u\) and scale amplitude to \(v\) with
\(|u|,|v|\le1\). The predecessor variable in the file is \(2^{14}r\),
so its amplitude scale is \(2^{14}(3.63\cdot10^{-6})\).
For cuts the file variable is \(2\theta-1\). Use the exact binomial
transform and differentiate in \(u\) with factor \(500/b\).
Take the primitive termwise, setting its constant so it vanishes at
\(y=0\). For Chebyshev coefficients \(a_j\) in \(2y-1\), its
nonconstant coefficients are
\((a_{j-1}-a_{j+1})/(4j)\) with \(a_0\) doubled in this formula.
Sum the primitive coefficients at 1 for \(E\). For each field
charge terms of total degree at most two cellwise by §2 on 16384
angular cells. Charge the rest by absolute coefficient sums.
This does not drop the higher terms of the time derivatives,
which are taken first.

All three windows have \(L>.218,\ E>.298,\ S_\tau>3.30\) nominally.
Each proposed time has margin at least \(10^{-7}\) on predecessors
or \(9\cdot10^{-6}\) on cuts. On the entire terminal slab §1 bounds
the true log-density error by \(r_0=10^{-9}\), hence
\(|S_{\rm true}-S|\le r_0\) by positive averaging. Since
\(J_c<1.43\cdot10^{-20}\) in all cases, the endpoints bracket the
true hit, unique by the physical clock identity. The time movement is
at most \((J_c+r_0)/\inf S_\tau<3.03\cdot10^{-10}\).
On a state segment the density and its integrals change by factors
within \(1\pm r_0/(1-r_0)\), and the normalized image by at most
\(e^{2r_0}-1<3\cdot10^{-9}\). Add the time movement times the
computed supremum of \(|X_\tau|\). The sum is below \(10^{-5}\).

At each label freeze the nominal secant \(f_0\) of \(w+P(X)\)
against \(S\) between the proposed time and the actual time.
By the Cauchy mean value theorem it lies in the range of
\((w_\tau+P'X_\tau)/S_\tau\), also using the derivative in the
coincident case. The nominal functional
\(\Phi=w+P(X)-f_0(S-T)\) has equal values at these two times.
On the actual trajectory the clock term vanishes at the hit.
Differentiate in \((\log L,M)\) along the intervening state segment.
For \(d\nu=L\,dy/E\), a direction \((\zeta,m)\) gives
\[
 D\Phi=\frac{E}{L^2}m-2w\zeta+
 [w+f_0+(1-X)P']\int_0^y\zeta\,d\nu+
 [w+f_0-XP']\int_y^1\zeta\,d\nu .
\]
This follows by differentiating the quotient \(Y_0/E\).
For each label cell enclose the nominal images over the **whole**
time and amplitude window, then widen for the segment. Take \(P'\)
on every incident image cell. These ranges cover the intermediate
secant point even if it depends on the label. For a log column
bounded by \(z_i\) on a cell of length \(\ell_i\), charge
\(z_i\ell_i\sup L/\inf E\) there with both extrema widened for
the segment. Include the current cell in both sums. Divide all
local and integral terms by the minimum image weight. The resulting
[physical gains](moving.json) have the following strict ceilings.

| Family | Forced or constant | Normalized amplitude | Homogeneous | Clock |
|---|---:|---:|---:|---:|
| Predecessor | \(2.841291\cdot10^{-6}\) | — | 1353.323 | 131.178 |
| Positive | \(8.229\cdot10^{-17}\) | \(1.534\cdot10^{-11}\) | 1386.799 | 132.717 |
| Negative | \(8.209\cdot10^{-17}\) | \(1.532\cdot10^{-11}\) | 1384.109 | 132.626 |

A second cover with 32768 angular cells passes the same bounds.
All subsequent arithmetic uses the original 16384-cell integer
endpoints. The clock column prices \(J_c\) and the weighted
nominal wave price \(J_w\) is added directly.

## 5. Closed groups and detuning

Write \(x=|t_{n-1}|/\epsilon\). The departure rule gives
\(U/(\mu\epsilon)\le x<U/\epsilon\).
The positive cover decreases from 22 to \(7/32\) in consecutive
runs of \(6,2,10,4,8,8,9\) groups of widths
\(2,1,1/2,1/4,1/8,1/16,1/32\) respectively. The negative endpoints
multiplied by 64 are
\(15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536\).
Both covers contain the full required range by the multiplier bounds.
For either sign take \(v=\epsilon x_{\rm hi}\) in each closed group.
Put \(B_0=41(2\cdot10^{-39})\) and start at
\[
 r=v/\mu_-^4,\qquad h=B_0+105(1.85\cdot10^{-17})r+.015r^2.
\]
The first nominal amplitude is the true \(t_{n-5}\). The cap \(h\)
follows from §3 and the weighted errors in §§1–2. Apply four times
\[
 h_{\rm new}=A_h^{\rm sec}(h+B_0)+F_h^{\rm sec}(r^2+\delta_0)
                      +J_w(r)+J_h J_c(r),\qquad r_{\rm new}=m_*r .
\]
The extra base charge allows either launch convention.
Each \(J\) polynomial is in **physical** absolute amplitude with
nonnegative coefficients. Each input satisfies \(h+B_0<10^{-11}\)
and \(r<3.63\cdot10^{-6}\). At the fourth output include
\[
 B_0+v\max\{(m_*/\mu_-)^4-1,\ 1-(m_*/\mu_+)^4\}
              (3.0824+.192(v+r)).
\]
This pays for changing the nominal amplitude to the true one using
the difference of squares. The resulting input \(h<10^{-11}\)
is within the signed guard.

Charge the three signed columns at \(1,x_{\rm hi}/24,h\). Add
\(J_w+J_hJ_c\), the reserve \(41\cdot10^{-14}\), and on the
positive branch the refit charge of the group's own degree-eight
chart. The fits meet at 8 and 16. At each seam both charges are
checked, one in each neighboring group. No monotonicity of an actual
solution in amplitude is used. Every bounding expression is
nondecreasing in its input caps. [The resulting rows](handoff.json)
give strict fractions below .578712 and .586155 against the two
lists of launch budgets. Independently of those lists, every
requirement is also below .508863 times
\(6\cdot10^{-12}(1+x_{\rm hi}+x_{\rm hi}^2)\), the formula used by
the [separate negative sweeps](../negative-independent/join.md).
The downstream prefix must still include its own first-face jump.
This is the endpoint of the one-turn proof.
