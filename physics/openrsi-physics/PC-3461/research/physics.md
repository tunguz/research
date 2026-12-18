# Entropy, angular momenta and a test for smooth exterior data

**Research note, revised 15 December 2026.** Near the first bifurcation the order-zero slice \(G'(0)=0\) has more area than extremal Kerr–AdS at the same two angular momenta. The equal-spin curve also has an excess. Other nearby solutions have a deficit. These comparisons give no dynamical stability criterion. A separate linear test for a smooth exterior uses invertibility at the homogeneous Kerr seeds through order 48. At order 49 its operator has a kernel, which does not rule out an exterior. The calculations here determine no asymptotic mass or global exterior.

Sections 1–3 and 5 are mathematical arguments with exact symbolic checks, conditional on the [analytic branches](../BIFURCATION.md) and the cited field equations. Section 4 gives separate numerical evidence. None of the new calculations in this note has been formalized in Lean.

## 1. Charges from axis data

Use the [reconstruction](../GEOMETRY.md#axes-signs-and-periods) on the spherical cover at \(\Lambda=-1,c=1\) in the conventions \(\mathrm{Ric}=\Lambda g\), \(L^2=-4/\Lambda\). The dimensionless area and spins are
\[
 a_H=\frac{A_H}{2\pi^2 L^3},\qquad
 j_i=\frac{4G_5 J_i}{\pi L^3},\qquad
 S=\frac{A_H}{4G_5}=\frac{\pi^2 L^3}{2G_5}a_H .
\]
Here \(G_5\) is Newton's constant. The dimensionless formulas survive changing \(L\) by homothety. Choose the primitive rotations \(m_-=v_-\), \(m_+=-v_+\), so both spins are positive. Each angle has period \(2\pi\). Changing the orientation of a rotation reverses its angular momentum. The horizon Komar expression is
\[
 J_i=\frac{1}{16\pi G_5}\int_H h(m_i)\,dV_\gamma .
\]
This follows from the normal component of the exterior derivative of the metric dual of \(m_i\) in Gaussian null coordinates. See [Kunduri and Lucietti, Eqs. (30)–(32)](https://arxiv.org/pdf/1306.2517#page=16). The Ricci term in a comparison with an outer Komar integral vanishes on an invariant spacelike hypersurface since \(\mathrm{Ric}(m_i,N)=\Lambda g(m_i,N)=0\) for its normal \(N\). We only require the horizon integral here.

Write \(G_i=G(i)\), \(q_i=|Q'(i)|\), and
\[
 \ell_i=2G_i\sqrt{P_i}/q_i,\qquad
 U=\int_{-1}^1 G\,dx=(4-q_--q_+)/6,\qquad
 D=\omega_+-\omega_-=4(1-U)/\sqrt K .
\]
Then
\[
 \boxed{a_H=\ell_-\ell_+ D/2,\qquad
 j_i=a_H\ell_i D(q_i+2U)/4.} \tag{1}
\]

**Derivation.** In coordinates \((x,\phi^1,\phi^2)\) the volume density is one, and the determinant of the two primitive generators has magnitude \(\ell_-\ell_+D\). Thus \(A_H=8\pi^2\ell_-\ell_+D\) in the chosen units \(L=2\). Let \(H\) denote the angular metric matrix, \(B=H^{-1}H'\), \(k=\sqrt K\) and \(\beta=(P/G)(1,\omega)\). The [angular Einstein equation](../GEOMETRY.md#orbit-space-and-reduction) gives \((QB)'=2G\mathbf 1-e_1\beta\). At either axis,
\[
 QB\longrightarrow\begin{pmatrix}
 -k\omega & -\omega Q'-k\omega^2\\
 k & Q'+k\omega
 \end{pmatrix}.
\]
The 22 entry gives \(kD=2U+q_-+q_+=4(1-U)\), using \(Q''=-2+6G\). Choose the angular shear so \(\omega_-=0\). The first row gives
\(\int\beta_1=2U+kD\) and \(\int\beta_2=D(q_-+2U)\).
Consequently \(\int_{-1}^{1}h(m_i)dx=\ell_i D(q_i+2U)\). Combining with the volume formula gives (1). On a lens quotient of order \(p\) the area and the Komar integrals for these same descended vectors divide by \(p\). A change to another integral angular basis also transforms the components of the charge covector.

## 2. A unique extremal Kerr comparison

Put \(G=m+zx\), \(|z|<m\), \(3m+|z|<1\). Substitution of the affine data in (1) gives
\[
 a_K^2=\frac{2m(m^2-z^2)(1-2m)}{[(1-3m)^2-z^2]^2},\qquad
 j_-^2=a_K^2\frac{(m-z)(1-2m)(1-m+z)}{(m+z)(1-3m+z)^2}.
\]
The other spin follows by \(z\mapsto-z\). The [numerical check](physics.py) also computes charges in the usual black-hole parameters by the [Kerr map](../GEOMETRY.md#every-admissible-affine-solution-comes-from-kerrads) and [Gibbons, Perry and Pope, §3](https://arxiv.org/pdf/hep-th/0408217). The larger spin for positive \(z\) is \(j_+\).

Every strictly positive ordered pair of spins belongs to exactly one such extremal Kerr solution. To see this put \(X=m-z,Y=m+z,s=X+Y,p=XY,b=1-s-X,d=1-s-Y\). The domain is \(X,Y,b,d>0\), so \(0<s<2/3\). At fixed \(s\),
\[
 \frac{j_-^2}{j_+^2}=\frac{X^2(1-X)d^2}{Y^2(1-Y)b^2}
\]
strictly increases from zero to infinity with \(X\), since \(X,Y<1/2\). Direct differentiation gives
\[
 \det\frac{\partial(\log j_-^2,\log j_+^2)}{\partial(X,Y)}
 =\frac{2[s(1-s)^2(3-2s)+p(1-s^2+p)]}{p(1-X)(1-Y)s(1-s)bd}>0 .
\]
Thus along any fixed spin ratio, \(j_+\) strictly increases with \(s\). The endpoint limits are zero and infinity, respectively, since \(X,Y\to0\) at one end and \(X,Y\to1/3\), \(b,d\to0\) at the other. This proves uniqueness, existence and analytic dependence. In what follows each comparison uses the same \(L,G_5,J_-,J_+\). The ODE constant \(K\) is free to differ.

## 3. Entropy differences at matched spins

On the central slice \(G'(0)=0\) use \(W=G'''/G\), \(\tau=W^{(n)}(0)/n!\) at order \(n\). The Jacobi polynomial at first order has degree \(n\) and nonzero top coefficient. Thus \(\tau\) is a valid local analytic coordinate, by the [branch theorem, §§2–3](../BIFURCATION.md). At orders zero and one it equals \(G'''(0)/G(0)\) and \(G''''(0)/G(0)\), respectively. In particular,
\[
 \frac{S}{S_K(J_-,J_+)}-1=
 \begin{cases}
 \dfrac{3683}{1805895000}\tau^4+O(\tau^6),& n=0,\\[4pt]
 -\dfrac{1}{68318250}\tau^3+O(\tau^4),& n=1.
 \end{cases} \tag{2}
\]
For the first six orders the exact leading coefficients are as follows.

| Order | Leading power | Coefficient |
|---:|---:|---:|
| 0 | 4 | 3683/1805895000 |
| 1 | 3 | −1/68318250 |
| 2 | 4 | 8195852552/969078882167192671875 |
| 3 | 3 | −4304/2519345757003075 |
| 4 | 4 | 33604010464/80715346149497895767806875 |
| 5 | 3 | −14848/13412465596504099125 |

Reflection sends \(W(x)\) to \(-W(-x)\), and exchanges the spins. For even \(n\) this makes the ratio even in \(\tau\). For odd \(n\) the profile is symmetric by local uniqueness, hence its spins are equal. On the odd slices sufficiently small negative amplitudes have an entropy excess and positive amplitudes a deficit. These are comparisons at extremality. There is no equal-mass assertion or thermodynamic stability inference.

**Reproducible exact calculation.** The following recurrence specifies all operations in [physics_series.py](physics_series.py). Subscripts now denote ordinary Taylor coefficients in \(\tau\). Set \(d_n=n(n+7),m_0=(d_n+6)/(3d_n+28), b_0=1-3m_0\). Start at \(G_0=m_0,Q_0=b_0(1-x^2),W_0=0\). At step \(r\ge1\) solve
\[
 b_0[(1-x^2)W_r''-8xW_r'+d_n W_r]
 =-\sum_{i=1}^{r-1}(Q_i W_{r-i}''+4Q_i'W_{r-i}'+28G_iW_{r-i}).
\]
This is the derivative of \(QW'+3Q'W+10G''=0\). In descending monomials the diagonal is \(b_0[d_n-j(j+7)]\). The resonant row \(j=n\) fixes the constant term of \(G_{r-1}\) for \(r>1\), with coefficient \(-(3d_n+28)\) on the right. The coefficient of \(x^n\) in \(W_r\) is one for \(r=1\), zero thereafter. This polynomial solution is the Taylor coefficient of the analytic family since the only smooth homogeneous freedom is the Jacobi mode.

Use \(G_r'''=(GW)_r\), \(G_r''(0)=-(QW'+3Q'W)_r(0)/10\), \(G_r'(0)=0\) and leave \(G_r(0)\) for the next step. Integrate \(Q_r''=6G_r\) with both endpoints zero. Run through the resonant row one order beyond the desired degree. At either endpoint,
\[
 P=Q'G'+2G(1-G),\quad
 P'=Q'(2G''-G'^2/G)+2GG',\quad K=GPQ'P'-2G^2P^2+P^3.
\]
The program checks the two values of \(K\) coincide. Use (1) squared to keep all coefficients rational. Solve for the Kerr Taylor coefficients one order at a time by the fixed nonsingular Jacobian of the squared spins at \((m_0,0)\). The script checks equality of both spins squared and vanishing of every lower coefficient of \(a_H^2/a_K^2-1\). Halving the first nonzero coefficient gives the table.

[A separate polynomial check](charge_audit.py) verifies the undifferentiated orbit equation, projects the next equation onto the Jacobi mode to test the last undetermined constant, and integrates both Komar densities directly. All six Taylor expansions agree with the endpoint formulas through the stated degrees. It uses the same input profiles.

### Varying the central slope at order zero

The first row of the table concerns one slice of a two-parameter family. Write \(u=G'(0)\) and compare each solution on \(u=\alpha\tau\) with its own Kerr counterpart at the same two angular momenta. The spins may vary along the path. For fixed \(\alpha\),
\[
 \frac{S}{S_K(J_-,J_+)}-1 =
 \left(\frac{3683}{1805895000}-\frac{13\alpha}{123750}\right)\tau^4+O(\tau^6).
\]
The coefficient is positive at \(\alpha=0\) and negative at \(\alpha=3/100\). At \(\alpha=40513/2086812\) it vanishes, so the quartic term gives no sign. Equal spins select \(u=-3\tau/140+O(\tau^3)\), giving a relative excess of \(53269\tau^4/12415528125+O(\tau^6)\). Thus equal spins and zero central slope describe different curves.

See [the manuscript, §8.3](../output/pdf/PC-3461-biaxial-horizons.pdf), the [independent rational calculation](../review/response-2026-12-14/area_sign.py) and its [exact coefficients](../review/response-2026-12-14/exact.txt). The calculation also tests the location of the matched Kerr solution relative to its resonance. Neither that sign nor the area comparison establishes which branch is dynamically preferred.

## 4. Numerical comparison away from the seed

These are selected 49-point collocation results. The area columns use the dimensionless normalization in (1).

| Order | Amplitude | Left spin | Right spin | Area | Matched Kerr area | Relative excess |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1.338899 | 1.796600 | 0.8263664492 | 0.8263647434 | +2.06426 × 10⁻⁶ |
| 0 | 2 | 1.130787 | 2.052772 | 0.8109206211 | 0.8108928233 | +3.42805 × 10⁻⁵ |
| 1 | −0.6 | 10.922760 | 10.922760 | 3.6202017184 | 3.6202017056 | +3.53625 × 10⁻⁹ |
| 1 | 0.6 | 10.992368 | 10.992368 | 3.6370465891 | 3.6370465992 | −2.80146 × 10⁻⁹ |

[Full numerical results](physics.csv) include two resolutions, the corresponding Kerr parameters, equation residuals and a direct quadrature check. The code solves each sample with the [independent solver](../review/independent-2026-12-14/branch_check.py). It also integrates \(\omega'=\sqrt K/(GP^2)\) and the Komar integrands via Chebyshev interpolation. The largest relative discrepancy between quadrature and (1) at 49 points was \(6.1\times10^{-17}\) or less. At amplitude 2 the order-zero excess changed by \(1.4\times10^{-11}\) between the two resolutions. These diagnostics are empirical and provide no rigorous error bound.

## 5. First-order transverse deformation

**Local result.** Each sufficiently small smooth biaxial perturbation through near-horizon solutions around any homogeneous seed of order 0 through 48 admits a smooth biaxial first-order transverse deformation with positive trace. After fixing the trace to one, the deformation is unique in this gauge. This includes the nearby non-affine solutions. It gives a necessary linear test for an exterior with marginally trapped sections. Nonlinear extension and asymptotically AdS boundary conditions remain open.

Use [Li and Lucietti, Eqs. (20)–(29)](https://arxiv.org/pdf/1509.03469#page=9). Write \(k\) for the transverse derivative of the section metric in Gaussian null coordinates and \(f\) for an invariant gauge function. The change of \(T=\operatorname{tr}_\gamma k\) is
\[
 \Delta f-h\cdot df=G^{-1}(Qf')'.
\]
Thus \(\overline T=\int GT\,dx/\int G\,dx\) is gauge invariant. A gauge with \(T=\overline T\) is obtained by integrating \((Qf')'=G(\overline T-T)\) from the left end. The numerator of \(f'\) vanishes at both ends, so the simple zeros of \(Q\) give smooth extension. Only constant invariant gauge functions remain. A positive mean trace can now be normalized to one by a positive rescaling of the deformation.

Let \(\mathcal L\) be the left side of Li and Lucietti's (22), a trace-free output, and \(\mathcal L_0\) its restriction to trace-free tensors. It suffices to invert \(\mathcal L_0\) on the biaxial subspace to solve
\[
 k=\gamma/3+k_0,\qquad \mathcal L_0 k_0=-\mathcal L(\gamma/3).
\]
Equations (20) and (21) then supply the two other first-order fields.

**Homogeneous calculation.** Put \(u=(n+1)(n+6)/10\). The [homogeneous metric](../POSITIVE_ISOMETRIES.md#global-identifications) at the seed, in units \(\Lambda=-1\), is \(u\) times the metric in the orthonormal coframe
\[
 e^1=d\theta,\quad e^2=\sin\theta\,d\phi,\quad
 e^3=c_B(d\psi+\cos\theta\,d\phi),\qquad
 c_B^2=2(1+u),\quad h=H e^3,\quad H^2=2c_B^2-2 .
\]
In particular \(c_B\) is a Berger metric coefficient. This follows by setting the affine ratio \(c/m=3+1/u\) in that metric and writing the unit round Hopf metric with coefficient \(1/4\). Constant metric rescaling only changes the operator by an overall factor in this trace-free calculation.

For a Legendre mode \(Y=P_r(\cos\theta)\) set \(l=r(r+1)\), \(Z=\partial_\theta Y\), \(V=-\cot\theta\, Z-lY/2\). Take the components of \(k_0\) in this frame to be
\[
 \begin{pmatrix}
 -A Y/2+D V & E V & B Z\\
 E V & -A Y/2-D V & C Z\\
 B Z & C Z & A Y
 \end{pmatrix}.
\]
These span all invariant trace-free tensor modes. After quotienting the Hopf circle the vertical part is scalar, the mixed parts are one-forms and the trace-free horizontal parts are spin-two components on the round two-sphere. Equivalently, the three bases are the associated Legendre functions of orders 0, 1 and 2 since \(V=(1-\cos^2\theta)P_r''(\cos\theta)/2\). Completeness in each radial component also follows by density of polynomials times the respective factors \(1,\sin\theta,\sin^2\theta\) in \(L^2(\sin\theta\,d\theta)\). The modes are smooth tensors by construction from gradients, trace-free Hessians and their rotations. Use only \(A\) when \(r=0\), and \(A,B,C\) when \(r=1\).

In the basis \((A,B,C,D,E)\) write \(b=c_B\), \(t=b^2-1\), \(v=l-2\). Substituting in (22) gives
\[
 \begin{pmatrix}
 (l+t+3)/2&-Hl&bl&0&0\\
 -3H/4&(l+2)/2&0&-Hv/4&bv/4\\
 3b/4&0&(l+2)/2&-bv/4&-Hv/4\\
 0&-H&-b&(l-3t-1)/2&0\\
 0&b&-H&0&(l-3t-1)/2
 \end{pmatrix}.
\]
The [symbolic calculation](physics_transverse.py) uses the frame bracket \([e_1,e_2]=-\cot\theta\, e_2+b e_3\), all other brackets zero, and sectional curvatures \(1-3b^2/4,b^2/4,b^2/4\). It checks that the full output agrees with the harmonic ansatz, the gauge tensor has zero output and a homogeneous trace-one solution has vertical component \((2-b^2)/(b^2+2)\). The determinants are
\[
 \frac{t+3}{2}\ (r=0),\qquad -7(t-1)\ (r=1),\qquad
 \frac{l^2}{32}(l-6t)(l^2-14tl+21t^2+3)\ (r\ge2).
\]
For these seeds \(t=1+(n+1)(n+6)/5\). Unless \(n\equiv4\pmod 5\), neither factor in parentheses can vanish for an integer \(l\). Multiply the linear factor by 5 and the quadratic by 25 and reduce modulo 5. In the remaining case write \(n=5q-1\), so \(t=1+5q(q+1)\). A necessary condition for either factor to vanish at \(l=r(r+1)\) is that \(1+24t\) or \(28t^2-3\) be a square, respectively. For \(q=1,\dots,9\) neither is a square, as checked equivalently by the exact rational-root test in the script. This proves invertibility for orders 0 through 48.

At \(q=10\), order 49, \(t=551\) gives \(1+24t=115^2\) and \(r=57\) gives \(l=3306=6t\). The nontrivial trace-free kernel prevents this inverse argument from extending to that seed. A kernel by itself does not obstruct an exterior. In fact the homogeneous parent Kerr solution still provides a transverse deformation there.

**Persistence.** The trace-free operator has leading term \(-\tfrac12\nabla^2\). On the compact spherical cover it is Fredholm from \(H^{s+2}\) to \(H^s\) on invariant trace-free tensors, with index zero. Indeed the connection Laplacian plus identity is an equivariant isomorphism, and lower-order terms give compact operators on these spaces. The harmonic calculation excludes an invariant kernel, hence gives a bounded inverse. In a smooth family, use fixed primitive angular coordinates and the smooth axis disks to identify the covers equivariantly. The trace-free bundles are identified by trace-free projection, invertible for nearby metrics. The operators vary continuously in norm, so the inverse persists, and elliptic regularity gives smooth solutions. The invariant deformation descends to the compatible lens quotients.

This transverse calculation concerns a radial derivative in a possible parent metric. The tangent to the family of near-horizon solutions is a different perturbation. Neither calculation by itself establishes dynamical stability or integration to a full black hole.

## Reproduction

Run from the PC-3461 directory with Python, SymPy, NumPy and mpmath. The checks here used SymPy 1.14.0, NumPy 2.0.2 and mpmath 1.3.0. Leave assertions enabled.

~~~sh
python3 -B research/physics_series.py
python3 -B research/charge_audit.py
python3 -B review/response-2026-12-14/area_sign.py
python3 -B review/response-2026-12-14/block_check.py
python3 -B research/physics_transverse.py
python3 -B research/physics.py 32 48 > research/physics.csv
~~~
