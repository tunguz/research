# A positive integral comparison for the first variation

[Integer propagation](transport.py) · [Polynomial ranges](boxes.py) · [Slab results](transport.json) · [Tests](test_transport.py)

The point of this calculation is to bound the error in two scalar fields
and their radial derivatives at a *single return*. For that purpose the
constraints can be integrated directly. The calculation uses no matrix
of signed derivatives, archive of field ranges, saved tube, nonlinear
finite-amplitude comparison or spectral gap. It retains dependence on
the radial cell. A global supremum in every equation would discard much
of the advantage of integrating from the axis.

## From the field equations to fixed transport

Use the regular Bondi equations in central proper time \(U_c\) and areal
radius \(r\), with scalar \(\psi\) in the normalization
\(\operatorname{Ric}=4\,d\psi\otimes d\psi\). Let \(h=(r\psi)_r\),
\(p=\psi_r\), \(g_r=2rp^2g,\ (r\bar g)_r=g,\ g(0)=1\). The wave equation
is \(2h_{U_c}=\bar g h_r+r\bar g_r p\). With
\(\partial_*=\partial_{U_c}-\bar g\partial_r/2\), differentiating gives
\[
 \partial_* h_r=\bar g_r h_r+r g p^3-\tfrac32\bar g_r p
\]
by \(rp_r=h_r-2p\) and \(r\bar g_{rr}=2rgp^2-2\bar g_r\).

Label an incoming ray by its launch radius \(v\), in units with outer
radius 1. Label a cut by the ray \(u\) now reaching the regular axis.
Write \(a=1-u,\ \tau=-\log a,\ y=(v-u)/a,\ L=r_v,\ c=L(\tau,0)\).
Since \(r(u,u)=0\), \(dr/dU_c=-\bar g/2\) at fixed \(v\) and
\(\bar g=1\) at the axis, \(dU_c/du=2c\). Thus
\(\mathcal B=\partial_\tau+(y-1)\partial_y=2ac\partial_*\).
Define \(H_j f(y)=\int_0^1 s^j f(sy)\,ds\). Then
\[
 K=H_0 L,\quad r=ayK,\quad M=aL^2 h_r,\quad W=M/L,\quad
 N=ap=H_1(KW)/K^2.
\]
Indeed \(W=h_y\) and \((r^2p)_r=r h_r\). Radial integration gives
\[
  g=\exp(2y^2 H_1(KLN^2)),\qquad
  d=a\bar g_r=2yH_2(K^2 LgN^2)/K^2.
\]
Differentiate \(r_u=-c\bar g\) in \(v\), then differentiate \(M\) along
the ray. The two terms proportional to \(dM\) cancel. With
\(Z=\log L,\ F=2yK gN^3-3dN\) this leaves
\[
 \mathcal B Z=-cd,\qquad (\mathcal B+1)M=c L^2 F.
\]
At launch \(L=1,\ M=w_*+bW_1\), where \(b\) is a formal amplitude.
Only the value and derivative at \(b=0\) will be used.

The backward foot at elapsed time \(h\) is \(1-(1-y)e^{-h}\).
This affine substitution acts boundedly on every \(C^k[0,1]\), is
strongly continuous there, and uses no exterior data. Each \(H_j\)
is bounded at these levels by differentiating under its integral.
Products, inverses with positive floors, axis evaluation and exponentials
are smooth operations. Picard iteration of the integral equations on a
short time interval therefore gives a local smooth solution map in
initial data. Equivalently the differentiated fixed point equation has
an invertible linear part by the same contraction. This justifies
computing the tangent in the dual algebra. Bounded \(Z,M\) give
positive lower bounds on \(L,K\) and bound all integral sources.
Inductively each next spatial derivative has a linear bound with
coefficients controlled by the preceding levels. The integral equations,
Grönwall and strong continuity allow continuation through each compact
slab. This argument suffices along the smooth trial. It does not posit
same-regularity differentiability of a general moving-section map.

At the edge \(E=\int_0^1 L,\ s=-\log(aE)\).
Integrating \(L_\tau=(1-y)L_y-cLd\) gives \(E_\tau=E-c\bar g(1)\)
since \(\bar g_y=Ld\). Hence \(s_\tau=c\bar g(1)/E>0\).
Also \(X_y=L/E>0\) for the normalized physical radius \(X\).
The fixed-clock change of coordinates used in [the chart](chart.md)
therefore exists locally on the regular echo. Smooth data let us take
the time derivative and the spatial derivative needed in that change.

## Algebraic error bounds

Write a dual field as \(p_0+\epsilon p_1\), \(\epsilon^2=0\), with norm
\(|p_0|+2^{-14}|p_1|\). The norm is submultiplicative. Lower-case
letters are candidate fields from [the defect calculation](defects.md).
Residual symbols \(r_K,\ldots,r_M\) include their signs as defined there.
When used as bounds they denote dual norms. The program's pair \((v,e)\)
bounds the proposal and its difference from the true field. Products use
\[
  (v,e)(w,f)=(vw,vf+e(w+f)).
\]
Each signed sum is majorized by addition. A term wholly absent on the
true side contributes \((r,r)\). If the real part minus the weighted
tangent magnitude is at least \(b>e\), an inverse has pair
\((1/b,e/(b(b-e)))\). This follows from the explicit dual inverse
and subtraction. Throughout, a subscript \(+\) on a bound means \(v+e\).
An error on a product denotes the second entry computed by the product rule.

On a closed candidate tube let \(z,m_e\) bound the errors of \(\log l,m\).
With \(l_*,k_*\) the lower bounds above after subtracting the corresponding
errors, use
\[
\begin{aligned}
 e_l&=\|l\|z/(1-z), & e_k&=H_0 e_l+r_K,\\
 e_w&=(m_e+\|w\|e_l+r_W)/l_*,
 &e_n&=(H_1 e_{kw}+r_N/2+\|n\|e_{k^2})/k_*^2 .
\end{aligned}
\]
Here \(z<1\), and \(e^z-1\le z/(1-z)\).
For \(P=kln^2,\ Q=Pkg\), integration gives
\[
 e_g=\exp(2y^2H_1P_+)
  (r_{\rm axis}+yr_G+2y^2H_1(\|g\|e_P)),\qquad
 e_d=(2yH_2e_Q+r_D/2+\|d\|e_{k^2})/k_*^2 .
\]
The exponential is the integrating-factor bound for the metric
difference, with the true coefficient acting on the error.
The transport source errors are \(e_{cd}+r_L/b_l\) and
\(e_{cl^2F}+r_M\), where \(b_l\) is the proposal floor. The exact
\(-M\) term is integrated as damping and its exponential bounded by 1.
This avoids a large subtraction in the comparison.

## Derivative errors without a singular weight

All primes here denote \(y\) derivatives. To avoid division of a uniform
error by \(y\), put \(A=(yk)'=l+r_K,\ B=k^2d,\ B_0=r_D(0)/2\).
Then \(X=(B-B_0)/y\) extends continuously. Integrating
\(2B+yB'=2yQ+r_D\) gives
\[
 X=2H_2 Q+H_2\big((r_D-r_D(0))/y\big).
\]
The second summand costs at most \(\|r_D'\|_\infty/3\).
The following identities hold on the candidate, with the true versions
obtained by setting defects to zero.
\[
\begin{aligned}
 yn'&=(w-2An+r_N/k)/k,\qquad g'=2ylkn^2g+r_G,\\
 d'&=2lgn^2-2AX/k^3+(r_D-r_D(0))/(yk^2)-2k' B_0/k^3,\\
 F'&=2Agn^3+(6kn^2g-3X/k^2)yn'+2ykn^3g'-3B_0 n'/k^2-3d'n .
\end{aligned}
\]
The quotient in the \(d'\) formula costs the full derivative bound
before division by \(k^2\). The terms with \(B_0\) require only candidate
derivatives. The code applies the pair rules to these identities,
ignoring signs after deriving the cancellations.

Let \(P_z,P_m\) denote the entering derivative errors, \(b\) a common
proposal floor for \(l\), and \(p\) the candidate \(l'\) bound.
At each seam add the jumps \(j_l/b,j_m\) to the value bounds and
\(j_l'/b+p j_l/b^2,j_m'\) to the derivative bounds. Here the positive
floor is reduced by the value jump for the logarithm on the segment.
At the initial face the scalar discrepancy is taken from the direct
chart comparison and the \(l\) jumps use the exact initial density.
Since \([\partial_y,\mathcal B]=\partial_y\), differentiation adds
damping. Dropping that damping and writing \(h=1/250\), apply
\[
 P_z^+=P_z+h\big(\sup e_{cd'}+r_L'/b+p r_L/b^2\big),\qquad
 P_m^+=P_m+h\big(\sup e_{cl^2F'+2(\log l)'cl^2 F}+r_M'\big).
\]
Use the pair \((p/b,P_z^+)\) in the second update, valid throughout
the slab. The \(L_y\) error uses the same pair times the density pair.
Multiplying the resulting four bounds by \(2^{14}\) bounds the four
unscaled tangent errors on the **entire** last slab.

## Grid, rounding and strict comparison

For \(n=1024\) equal cells the range check samples the time powers
0, 1 and 2 at every radial edge. Higher powers cost their coefficient
masses. For a time row, form the values of \(T_j(2i/n-1)\) as exact
integers divided by \(n^j\), then floor in units \(2^{-23}\).
Floor the row coefficients in units \(2^{-30}\). In the latter units
the dot product costs one per coefficient plus the integer mass
divided by \(2^{23}\) and rounded up. One additional unit covers the
final floor. The node matrix uses signed 64-bit products. Each sum of
absolute products is checked below \(2^{62}\) *before* multiplying.
After shifting by 23 bits, the three row bounds and their error allowances
fit signed 64 bits. Linear interpolation between radial edges costs
\(\|\partial_y^2 p\|_1/(8n^2)\) for each retained time row, computed
from the exact derivative coefficients. The full tangent mass and
the required derivative masses use the exact raw integers.

The remaining comparisons use Python integers, in arrays of objects
when vectorized. Positive products, quotients and averages round up
on a \(2^{-212}\) grid. To bound \(\exp(x)\), the program checks
\(x<65536\) and squares the reciprocal of \(1-x/65536\) sixteen times,
rounding up each time. For \(H_j\) on cellwise upper bounds, take the
greater of the values at the two edges, obtained from cumulative sums
with weights \((i+1)^{j+1}-i^{j+1}\). At zero use the limit on cell 0.
Inside a cell the primitive divided by \(y^{j+1}\) is a constant plus
a constant times \(y^{-j-1}\), hence monotone.

On cell \(i\), the union of possible backward paths lies in cells from
\(i\) through \(i+\lceil(n-1-i)h\rceil\). For a whole step the foot is
in a cell of index at least \(i+\lfloor(n-i)(h-h^2/2)\rfloor\).
These statements follow from \(h-h^2/2\le1-e^{-h}\le h\). The final
face uses this smaller range for its initial data. The source integral
always uses the whole swept range. Each candidate tube is accepted
only when its entry bound plus \(h\) times its source bound is **strictly
smaller in every cell** than the candidate. The entry bound here covers
all possible feet, including intermediate times. At a first contact,
the bounds up to that time imply strict inequality on the same
characteristic, a contradiction. The method for proposing that tube
therefore needs no convergence hypothesis. The last accepted source
bound, applied to the final feet, gives the right face for the next slab.
