# The gravitational spectrum via the transverse operator

The separation operator for invariant spin-two perturbations can also be
computed from the first transverse deformation equation. This gives a second
calculation on non-affine backgrounds and an exact test at a seed where the
lowest invariant eigenvalue touches the effective AdS₂ Breitenlohner–Freedman
(BF) bound.

**Main local result.** At order \(n=4\), write \(W=G'''/G\) and
\(\tau=W^{(4)}(0)/4!\). On the non-affine family with
\(G'(0)=-\tau/2000\), there is a biaxially invariant angular eigenvalue
\[
 \lambda=-\frac14
 -\frac{16617006389652990478601891033}{428732799327632079615600891626000000}
 \tau^2+O(\tau^4).
\]
Thus the bound is violated for all sufficiently small nonzero real
\(\tau\) on this ray. The entire invariant angular spectrum of Kerr at the same
two spins lies **above** the BF bound on this ray. This comparison
concerns biaxially invariant angular modes only. It gives no explicit
radius of validity, reconstruction of a metric perturbation, or conclusion
about an asymptotically AdS exterior.
The rational calculation below is independent of the numerical spectral
truncation. It has not been formalized in Lean.

## 1. Comparison of operators

Use the [orbit coordinates and normalization](../../GEOMETRY.md) with
\(c=1,\ \Lambda=-1\). Write \(\gamma\) for the section metric,
\(G=L^2\) for the AdS₂ warp factor in the notation of Durkee and Reall,
\(k\) for the torus Killing field in \(h=(k^\flat-dG)/G\), and
\(P=|k|^2\). In these coordinates \(k=\partial_{\phi^1}\). All
derivatives and contractions below are intrinsic to the section.
Let \(\mathcal T\) be the restriction of [Li and Lucietti, (22)–(23)](https://arxiv.org/pdf/1509.03469#page=9)
to symmetric trace-free \(Y\). With \(S\) denoting symmetrization on
the two free indices, this is
\[
 \mathcal TY=-\tfrac12\Delta Y+S(\mathrm{Ric}\,Y)-\mathrm{Rm}(Y)
 +\tfrac32\nabla_hY
 +S\big[h_a\nabla^cY_{bc}-h^c\nabla_aY_{bc}+(dh)_{ac}Y^c{}_b\big]
 -\tfrac12 |h|^2Y .
\]
The other operator is \(\mathcal O_k\) of
[Durkee and Reall, (2.19)–(2.22)](https://arxiv.org/pdf/1012.4805#page=8)
with the same signed \(k\). For invariant tensors the identity is
\[
 \boxed{\mathcal O_k Y=2Y+2G\,\mathcal T Y.}
\]
The angular sign matters pointwise. The metric convention in
[their (2.4)](https://arxiv.org/pdf/1012.4805#page=5) has
\(d\phi-k R\,dT\). When our ingoing convention has the opposite sign,
the physical angular operator is \(\mathcal O_{-k}\). Simultaneous
inversion of both angles is a section isometry preserving \(G\), and its
pullback conjugates these two operators. This preserves the invariant
spectrum. The tensor components with exactly one angular index acquire
a minus sign.

**Derivation.** The condition \(\mathcal L_kY=0\) gives
\(\nabla_kY=-S[(dk)Y]\), since \(k\) is Killing. The Laplacian and
warp part of the drift in \(2G\mathcal T\) combine into
\(-G^{-2}\nabla^c(G^3\nabla_c Y)\). The remaining drift contributes
\(-3S[(dk)Y]\), and \(2G\,dh=2dk-2dG\wedge k^\flat/G\).
This produces precisely the antisymmetric coefficient
\(-dk-2dG\wedge k^\flat/G\) in (2.20). The two other first-order terms
agree by \(Gh=k^\flat-dG\). In dimension five the scalar difference
\(\mathcal O_k-2G\mathcal T\) is multiplication by
\[
 6-\frac{3P}{G}-2\Lambda G+2G R+\frac{|dG|^2}{G}.
\]
Here \(R=|h|^2/2-\nabla\cdot h+3\Lambda\) by the trace of the
horizon equation. Also
\(\nabla\cdot h=-\Delta G/G+|dG|^2/G^2\) and
\(\Delta G=P/G-2-2\Lambda G\) by the warp equation. Substitution gives
\(6-2P/G+4\Lambda G+2\Delta G=2\), as claimed.

Consequently \(\mathcal T\) is symmetric for the \(G^3\,dV_\gamma\)
measure by symmetry of \(\mathcal O_k\) for \(G^2\,dV_\gamma\).
The gravitational problem is
\(\mathcal T Y=(\lambda-2)Y/(2G)\). Its eigenvalues can only be
obtained by a scalar affine conversion from the ordinary transverse
eigenvalues when \(G\) is constant. The transverse kernel corresponds
to \(\lambda=2\). The zero of \(\lambda\) and the BF value
\(-1/4\) represent separate spectral questions.

## 2. Smooth frame implementation

Let \(A=Q/G,\ f=\sqrt A,\ \rho=\sqrt{1-x^2}\). Use the coframe
\[
 e^1=dx/f,\quad e^2=f\,d\phi^2/\sqrt P,\quad
 e^3=\sqrt P(d\phi^1+\omega d\phi^2).
\]
Set \(u=f'-fP'/(2P),\ v=fP'/(2P),\ w=P\omega'=\sqrt K/(GP)\).
Writing \(J(a,b,c)\) for the skew matrix with lower entries
\((21,31,32)=(a,b,c)\), the connection matrices are
\[
 \Omega_1=J(0,0,-w/2),\quad \Omega_2=J(u,w/2,0),\quad
 \Omega_3=J(w/2,v,0).
\]
Indeed \(de^2=u e^1\wedge e^2\) and
\(de^3=v e^1\wedge e^3+w e^1\wedge e^2\).
Thus \(D_iY=\delta_{i1} fY'+[\Omega_i,Y]\), and
\[
 \Delta Y=A Y''+A'Y'+2f[\Omega_1,Y']+f[\Omega'_1,Y]
 +\sum_i[\Omega_i,[\Omega_i,Y]]+(u+v)[\Omega_1,Y].
\]
The computation uses \(h=(-fG'/G,0,\sqrt P/G)\) and
\(\mathrm{Ric}=hh^T/2-S(\nabla h)-I\).
In three dimensions
\(\mathrm{Rm}(Y)=I(\mathrm{Ric}:Y)-2S(\mathrm{Ric}\,Y)+RY/2\)
for trace-free \(Y\).

Use five component functions in the order
\[
 (Y_{33},Y_{13},Y_{23},(Y_{11}-Y_{22})/2,Y_{12}),\qquad
 s=(0,1,1,2,2).
\]
Each is \(\rho^s\) times a smooth function of \(x\).
At either axis \(\rho\) is a smooth positive multiple of the polar
radius, and \(e^3=k^\flat/\sqrt P\) is a smooth nonzero covector.
The orthogonal plane has a radial and an azimuthal direction. Invariance
forces the radial and azimuthal vector components to vanish to first
order and the traceless plane components to second order. For example in
a smooth polar disk, \(\rho\,e^1,\rho\,e^2\) extend as invariant
one-forms, with any longitudinal mixing of order \(\rho^2\).
The plane trace is smooth since the plane metric is
\(\gamma-e^3\otimes e^3\). These polar conditions at both ends are
built into the functions
\(\rho^s d^sP_j(x)/dx^s,\ j\ge s\), where \(P_j\) is the Legendre
polynomial. Their span is dense by polynomial approximation of the
smooth factors and by density in each weighted radial component.

## 3. Exact perturbation calculation

Use [the local analytic branch](../../BIFURCATION.md#2-exact-integral-formulation)
and define \(\tau=[x^n]W\) at \(x=0\). The leading Jacobi polynomial has
nonzero coefficient of \(x^n\), so \((\tau,G'(0))\) are analytic local
coordinates. The regular integral formulation can be differentiated
and bootstrapped to any fixed finite spatial regularity, using the
factored endpoint integrals there. In particular the metric and its
derivatives required here depend analytically on these parameters in
fixed smooth axis charts, with each collapsing primitive angle fixed by
its own regularity normalization.

The invariant angular operator is elliptic and self-adjoint on the compact
spherical cover. A simple eigenvalue varies analytically. For clarity,
identify the nearby tensor bundles by trace-free projection and trivialize
the varying density. On invariant \(H^2\to L^2\) the operator coefficients
vary analytically. At the seed the inverse on the orthogonal complement of
a simple eigenspace is bounded \(L^2\to H^2\) by ellipticity and the
spectral gap. Adding one eigenvector normalization gives the invertible
linearization of the eigenpair equation, so the analytic implicit function
theorem applies. For even \(n\), reflection sends
\((\tau,G'(0))\) to \((-\tau,-G'(0))\). Axis exchange is isometric,
so the eigenvalue on \(G'(0)=a\tau\) is even in \(\tau\).

To check simplicity, put \(X=(n+1)(n+6)/10\), \(m=X/(1+3X)\),
\(l=j(j+1)\). For \(j\ge2\) use the
[Berger matrix \(M_j\)](../physics.md#5-first-order-transverse-deformation).
The determinants of \((2-\lambda_*)I+2M_j/(1+3X)\) are

| \(n\) | \(\lambda_*\) | determinant |
|---:|---:|---|
| 0 | 0 | \(3125\,l^2(l-12)(l-2)^2/537824\) |
| 1 | 0 | \(3125\,l^2(l-20)(l-2)^2/11881376\) |
| 4 | \(-1/4\) | \((l-30)(l^2-16l-240)(l^2+6l+144)/1048576\) |

The smaller \(j=0,1\) blocks are invertible in all three tests. The
relevant roots are simple and unique at \(j=3,4,5\), respectively.

[The exact calculation](transverse_shift.py) uses the
[central Taylor recurrence](../physics.md#3-exact-fixed-spin-entropy-differences).
Here are the extra steps for \(G'(0)=a\tau\) at even orders. Subscripts
denote ordinary Taylor coefficients in \(\tau\).
Add \(ax\) to \(G_1\), then solve \(Q_i''=6G_i\) with zero endpoint
values for \(i>0\). Use \(W_1=G_1'''/m\),
\(W_2=(G_2'''-G_1W_1)/m\). Find the even polynomial \(G_2\) of degree
at most \(2n+6\) by
\[
 Q_0W_2'+3Q_0'W_2+Q_1W_1'+3Q_1'W_1+10G_2''=0,
\]
\[
 \int_{-1}^1(1-x^2)^3 W_1
 \sum_{i=1}^2 (Q_i W_{3-i}''+4Q_i' W_{3-i}'+28G_i W_{3-i})\,dx=0 .
\]
The latter condition projects the third-order equation onto the Jacobi
kernel. It fixes the constant term of \(G_2\). The second-order homogeneous
freedom in \(W_2\) vanishes by parity. Thus a polynomial solution of
these identities gives the actual jets of the analytic family.
For \(n=4\) the first coefficient is
\(G_1=x^7/672-x^5/416+5x^3/4576+ax\).

At \(n=4\), \(-1/4\) is also the lowest invariant eigenvalue.
For \(j\ge2\) the positive diagonal matrix with entries
\(3/2,2l,2l,l(l-2)/2,l(l-2)/2\) symmetrizes each Berger block.
Use its initial positive entries for \(j=0,1\). Every leading principal
minor of the shifted block is positive for \(j=0,\dots,5\), except the
full determinant at \(j=5\), which vanishes. For \(j\ge6\) expand each
minor as a polynomial in \(l-42\). Every coefficient is positive.
The exact checks of these finite lists are in `check_seed`. The simplicity
and positive gap to the next eigenvalue persist locally by compact
elliptic perturbation theory. Equivalently, the coercive quadratic forms
after a common constant shift are uniformly comparable with ratios
tending to one, so the min-max principle controls the next eigenvalue.

The script constructs \(X\mathcal T\) in the dimensionless frame.
Specifically \(F=\sqrt{XQ/[(1-x^2)G]}\) and the dimensionless radial
derivative is \(\rho F\partial_x\). It writes
\[
 \sqrt X(u,v,w)=(U/\rho,\rho V,bW_{\rm rot}),\qquad
 \sqrt X(h_1,h_3)=(\rho A_h,H C_h),
\]
with the functions on the right obtained directly from the background
formulas in section 2. The dimensionless Ricci tensor uses the term
\(-XI\). The script removes the five factors \(\rho^s\) and constant factors
\((1,H,b,1,Hb)\) with \(H^2=2+4X,\ b^2=2+2X\).
Only even powers of the formal radicals remain. Multiplying the equations
by \(1-x^2\) clears the polar denominators. The code expands the resulting
operator \(O=2I+2G\mathcal T\) over the rationals, including the twist
first integral, and solves
\[
 (O_0-\lambda_*)Y_k=
 -\sum_{i=1}^k (O_i-\lambda_i)Y_{k-i}
\]
in Legendre derivatives. Every polynomial forcing uses finitely many
harmonics. Projection onto the left kernel fixes \(\lambda_k\), and the
remaining forced blocks are inverted. At every order the script verifies
the full residual as a polynomial identity. No tail estimate for a finite
harmonic cutoff enters these coefficients. Along fixed rays the quadratic
term is a polynomial of degree at most two in \(a\), by joint analytic
dependence, so exact evaluations at \(0,\pm1\) suffice.

**Order four.** In \(\lambda=-1/4+C(a)\tau^2+O(\tau^4)\) one obtains
\[
 C(a)=\frac{61848}{340561}a^2+
 \frac{1547106705}{7959467046674}a+
 \frac{223397180759509453616774311}{17149311973105283184624035665040000}.
\]
It is positive at zero. A separate exact evaluation at \(a=-1/2000\)
gives the negative rational in the opening statement. The two roots are
approximately \(-0.00099845944\) and \(-0.00007184058\).
Determining the sign exactly on either straight tangent ray requires
higher terms.

For the extremal Kerr comparison at the same two angular momenta, the
corresponding lowest invariant eigenvalue is
\[
 \lambda_{\min,\rm Kerr}=-\tfrac14+
 \left(\frac{61848}{340561}a^2+\frac{1051205}{36015687994}a+
 \frac{2785997009749}{274004484528332638080}\right)\tau^2+O(\tau^4).
\]
The quadratic has negative discriminant and positive leading coefficient.
At \(a=-1/2000\) its value is
\(35085892409769473/856264014151039494000000\).
This proves the strict opposite signs of the invariant BF margins for the
two geometries at the same spins.

**Local BF boundary on the order-four sheet.** There are exactly two
analytic curves through the seed where the lowest invariant eigenvalue
equals \(-1/4\). To see this, write \(s=G'(0)\) and
\(F(\tau,s)=\lambda_{\min}(\tau,s)+1/4\). Its quadratic Taylor
polynomial is the homogeneous form \(\tau^2 C(s/\tau)\) extended
polynomially to \(\tau=0\). This form is positive in the pure slope
direction, with two distinct real null lines. Reflection removes all
odd total degrees. On any closed set of directions disjoint from the
null lines, the quadratic sign therefore holds uniformly near the seed.
Near each null line use \(a=s/\tau\) and apply the implicit function
theorem to the analytic extension of \(F(\tau,a\tau)/\tau^2\).
The two roots of \(C\) give unique analytic functions
\(a_\pm(\tau)=a_\pm(0)+O(\tau^2)\). For small nonzero \(\tau\),
violation occurs precisely between \(s=\tau a_-(\tau)\) and
\(s=\tau a_+(\tau)\). These statements are on the local parameter sheet
before identifying reflections. The matched Kerr quadratic form is
positive definite, so its entire invariant spectrum is strictly above
the bound throughout a sufficiently small punctured neighborhood.
Nonzero Fourier sectors require separate analysis.

**Lower-order shifts.** At order zero, with \(G'(0)=a\tau\), the simple
mode leaving zero on the non-affine family and on Kerr at the same two
angular momenta has
\[
 \lambda_{\rm new}=\left(\frac{910a}{5973}
 -\frac{1033847}{205459254}\right)\tau^2+O(\tau^4),\qquad
 \lambda_{\rm Kerr}=\left(\frac{1003}{1135134}
 -\frac{910a}{5973}\right)\tau^2+O(\tau^4).
\]
At order one on \(G'(0)=0\),
\[
 \lambda_{\rm new}=\frac{4050}{2887027}\tau+O(\tau^2),\qquad
 \lambda_{\rm Kerr}=-\frac{4050}{2887027}\tau+O(\tau^2).
\]
The comparison uses the same squared-spin equations and nonsingular
Kerr Jacobian as the [entropy calculation](../physics.md).
A negative shift away from zero alone does not violate the BF bound.
No thermodynamic preference follows from these shifts.

## 4. Numerical checks and reproduction

[transverse.py](transverse.py) evaluates the strong Li–Lucietti equation
in the frame of section 2, including second derivatives. At degree \(r\),
Gauss–Legendre quadrature with \(2r+16\) nodes forms
\[
 H_{ij}=\int G^3 Y_i:\mathcal T Y_j\,dx,\qquad
 (M_p)_{ij}=\int G^p Y_i:Y_j\,dx .
\]
The invariant volume element contributes only a constant torus factor.
Solve \(Hv=\mu M_3v\) for ordinary transverse eigenvalues (LL), and
\(Hv=(\lambda-2)M_2v/2\) for gravitational eigenvalues (DR).
After measuring the raw skew part, the code symmetrizes the matrices.
It evaluates the mass-normalized strong equation at another quadrature
grid with 13 extra points. The residual is the weighted \(L^2\) norm with
the corresponding mass, taking \(2G\mathcal T+2I\) for DR.

The [table](transverse.csv) reports 10 low eigenvalues per problem,
the maximum change among them with increasing truncation, the largest
strong residual among them, the maximum absolute matrix entry of
\(H-H^T\) divided by the largest absolute entry of \(H\), and the
maximum scalar warp-equation defect. The cuts are \(16,24,36\) on the
standard profiles and \(24,36,48\) on the extended samples.
Both homogeneous profiles are tested against the analytic Berger blocks.
For each non-affine sample the Kerr comparison uses the matched spins.

| Profile | \(\lambda_1\) | \(\lambda_2\) | \(\lambda_3\) |
|---|---:|---:|---:|
| n0_1 | -0.2475717775 | -0.0049576840 | 0.5371864943 |
| n0_2 | -0.2460026506 | -0.0189815209 | 0.5518183515 |
| n1_0.6 | -0.2421623580 | -0.1778198736 | 0.0007263149 |
| n1_-6_N64 | -0.2504671806 | -0.1765891820 | -0.0198059831 |
| n0_s0.12_N80 | -0.2512518330 | 0.0177735221 | 0.4869278900 |
| n1_4_N80 | -0.2379393327 | -0.1779595623 | 0.0007047573 |

Across these runs, the largest changes from the middle to final cuts
were \(2.3\times10^{-13}\) (DR) and \(1.3\times10^{-12}\) (LL).
Maximum strong residuals were below \(4.6\times10^{-11}\) (DR) and
\(3.1\times10^{-10}\) (LL). The first five DR eigenvalues on all
27 shared profiles agreed to \(2\times10^{-13}\) absolute with the
[direct Weyl calculation](weyl.csv), which uses the weak operator and
a different trial space. These are numerical diagnostics without
interval bounds.

[transverse_n4.py](transverse_n4.py) independently solves the full
nonlinear horizon ODE using 33 and 49 Chebyshev nodes. It fixes
\(G'(0)\) and \(W^{(4)}(0)/24\) directly and checks four sign changes.
For \(a=-1/2000\) the latter resolution gives
\(\lambda=-0.25000000969287\) at \(\tau=1/2\) and
\(-0.25000003881079\) at \(\tau=1\). At \(a=0\) the corresponding
values are \(-0.24999999674330\) and \(-0.24999998697267\).
The Kerr comparison obtained by integrating the spins of the tilted
background and solving for the Kerr parameters gives
\(-0.24999998975562\) and \(-0.24999995901649\), respectively.
A direct Weyl calculation at 41 collocation nodes gives the same four
tilted and matched values within \(2\times10^{-14}\). These
finite-amplitude checks agree with the local signs.

Run from the project root with Python and assertions enabled. The first
script needs only SymPy. The second uses the saved profiles and NumPy and
SciPy. The last also uses mpmath and the independent collocation solver.

~~~sh
python3 -B research/spectrum/transverse_shift.py
python3 -B research/spectrum/transverse.py
python3 -B research/spectrum/transverse_n4.py
~~~

The extra 41-node test can be run from `research/spectrum`.

~~~python
from transverse_n4 import profile, kerr
from weyl import spectrum

for tau in ('0.5', '1'):
    bg, drift = profile(tau, '-0.0005', 40)
    new = spectrum(bg, 24)[0]
    matched = spectrum(kerr(bg['m'], bg['z']), 24)[0]
    print(tau, new, matched)
    assert new < -0.25 < matched
~~~
