# A non-invariant gravitational mode below the AdS₂ bound

**Computer-assisted result.** On the regular even order-one solution at
\(\Lambda=-1,\ c=1,\ \tau=G''''(0)/G(0)=4\) certified in
[the background proof](audit.md), the Durkee–Reall gravitational angular
operator in the \(S^3\) Fourier sector \((2,-2)\) has

\[
                 \lambda_{\min} < -0.250787 < -1/4 .
\]

Both circle generators act nontrivially on the mode, while the contraction
\(k^I m_I\) vanishes. This violates the effective Breitenlohner–Freedman
bound of the separated Weyl equation. The result uses a fixed test tensor
and interval arithmetic. It does not assume the numerical eigenfunction is
exact. It supplies no asymptotic exterior, metric reconstruction or growing
solution with specified boundary conditions. The proof is outside Lean.

Run these commands from this directory with python-flint and assertions enabled.

~~~sh
python3 -B audit_existence.py
python3 -B weyl_bound.py
~~~

## The operator and frame

Use [Durkee and Reall, (2.20)–(2.24), (2.32)](https://arxiv.org/html/1012.4805).
Set \(G=L^2,\ A=Q/G=(1-x^2)B/G,\ GP^2\omega'=\sqrt K\). Use the coframe

\[
 e^0=dx/\sqrt A,\qquad e^1=\sqrt P(d\phi^1+\omega d\phi^2),\qquad
 e^2=\sqrt{A/P}\,d\phi^2.
\]

The section volume is constant in these coordinates. Our
\(k=-\partial_{\phi^1}\) has frame components \((0,-\sqrt P,0)\).
Simultaneous angular reversal gives the equivalent opposite convention.
Write \(\beta=k-dG,\ C=-dk-2dG\wedge k/G,\ \kappa=k^I m_I\).
For symmetric trace-free tensors the three-dimensional Riemann identity gives

\[
 R_{acbd}Y^{cd}=\delta_{ab}\operatorname{tr}(\mathrm{Ric}\,Y)
 -(\mathrm{Ric}\,Y+Y\,\mathrm{Ric})_{ab}+\tfrac12 RY_{ab}.
\]

After one integration by parts, the Rayleigh quotient has denominator
\(\int G^2 |Y|^2 dx\). Its numerator is the integral against \(G^2dx\) of

\[
 G|\nabla Y|^2+(6-\kappa^2-4P/G+2G+GR)|Y|^2
 +\operatorname{Re}\overline Y_{ab}
 \big[(6G\,\mathrm{Ric}_{ac}+C_{ac})Y_{cb}
       +2\beta_a\nabla_cY_{cb}-2\beta_c\nabla_aY_{cb}\big].
\]

The \(C\) contribution is purely imaginary. The raw numerical matrix keeps
this term for a self-adjointness check. The interval evaluation of the real
quadratic form omits it.

Let \(J_{ij}\) send unit vector \(i\) to \(j\), \(j\) to \(-i\), and annihilate
the third direction. With \(u=\sqrt A P'/(2P),\ v_2=A'/(2\sqrt A)-u,\ F=\sqrt K/(2GP)\),
the connection matrices acting by commutators are

\[
 \Gamma_0=FJ_{12},\quad
 \Gamma_1=uJ_{01}+FJ_{02},\quad
 \Gamma_2=FJ_{01}+v_2J_{02}.
\]

For example the intrinsic Ricci components used by the numerical solver are
\(R_{00}=-A''/2+2u v_2-2F^2,\ R_{11}=-\sqrt A u'-(u+v_2)u+2F^2,\)
\(R_{22}=-A''/2-R_{11},\ R_{12}=-\sqrt A F'-2uF\).
The interval checker uses the equivalent horizon-equation formula for Ricci
in [audit.md](audit.md), reducing derivative requirements.

## Regular Fourier trial

Write \(x=\sin\theta,\ s=\cos\theta,\ d=s^2,\ v=\sqrt{B/G}\). The two positive-spin
axes of [the charge computation](../physics.md) have identical normalization
\(\ell=G(1)\sqrt{P(1)}/B(1)\) by evenness. For angular labels \((2,-2)\)
the phase is \(\exp(2i\phi^2/\ell)\). Its derivatives in directions 0 and 1
vanish. Direction 2 gives \(2iV/s\) times the phase with \(V=\sqrt P/(\ell v)\).

Define \(z_\pm=(e^0\pm i e^2)/\sqrt2\) and orthonormal helicity tensors
\(E_{\pm2}=z_\pm\otimes z_\pm,\ E_{\pm1}=(z_\pm\otimes e^1+e^1\otimes z_\pm)/\sqrt2,\)
\(E_0=\operatorname{diag}(-1,2,-1)/\sqrt6\).
They satisfy \([J_{02},E_h]=-ih E_h\). Suppressing the phase, take

\[
 Y=\sum_{h=-2}^2 p_h(x) w_h E_h,\qquad
 w_h=(1+x)^{(2-h)/2}(1-x)^{(2+h)/2}.
\]

The real and imaginary monomial coefficients of the degree-nine \(p_h\)
are the integer pairs in TRIAL in [weyl_bound.py](weyl_bound.py).
At the left axis the local Cartesian component has angular frequency \(2-h\).
At the right axis it has frequency \(-2-h\), since both radial and horizontal
directions reverse there. The factors \(w_h\) give exactly the corresponding
powers of polar radius, so this field extends smoothly.

In direction 0, the derivative of a scalar coefficient is \(v\partial_\theta\).
In direction 2 combine the phase and the \(J_{02}\) commutator. Write
\(\alpha=v P'/(2P),\ \gamma=s v_2=d(v'-\alpha)-xv\).
The combined multiplier on \(p_h E_h\) is \(i(2V-h\gamma)w_h/s\).
For \(h=0,\pm1\) the factor \(s\) cancels directly. For \(h=2\epsilon,\ \epsilon=\pm1\),
set \(Z=(V-v)/d\). Then

\[
 \frac{(2V-h\gamma)w_h}{s}
 =2s\left[(Z-\epsilon(v'-\alpha))(1-\epsilon x)^2+v(1-\epsilon x)\right].
\]

This removes the apparent pole. The remaining commutator in direction 2 is
with \(FJ_{01}\).

## Interval enclosure

The [existence checker](audit_existence.py) proves the exact solution lies
within \(10^{-9}\) uniformly of the decimal polynomials and constant in
the n1_4_N80 record for \(G,G',G'',B,B',P,P',K\). To bound \(Z\), use

\[
 N=G^2 P-\ell^2 B^2,\qquad H=N/(1-x^2),\qquad
 Z=\frac{vH}{\ell B(G\sqrt P+\ell B)} .
\]

For the central polynomials define \(\ell_0\) by their own endpoint values.
The checker verifies evenness and computes \(H_0\) by polynomial division.
Both \(N\) and \(N_0\) vanish at both endpoints. Integrating from the nearer
endpoint gives \(\|H-H_0\|_\infty\le\|N'-N_0'\|_\infty\). Each product in
\(N'=2GG'P+G^2P'-2\ell^2BB'\) uses the telescoping bound
\(\prod(M_i+\delta_i)-\prod M_i\), with central coefficient sums \(M_i\)
and individual errors \(\delta_i\). The endpoint formula encloses the
error in \(\ell^2\).

The [checker](weyl_bound.py) separates real and imaginary parts and integrates
with \(dx=s\,d\theta\), 160-bit Arb balls, 64 equal cells and eighth-order
Taylor remainders. As in [the invariant proof](audit.md), freeze all errors
at the evaluation point and expand in \(\theta\) with those constants.
This bounds each allowed value without differentiating the errors. Odd
coefficient centers integrate to zero and their radii multiply the absolute
moments. The final denominator is positive and the quotient has upper
endpoint below \(-0.25078740\). The assertion uses \(-0.250787\).
On the nominal profile, independent projection of this trial into the
degree-36 [Fourier matrix](fourier.py) gives \(-0.250787764534\).

## Numerical spectrum and residual checks

Run the following command with NumPy and SciPy for the numerical tables.

~~~sh
python3 -B weyl.py
~~~

The invariant [solver](weyl.py) expands \(U=GY\) in a real orthonormal basis.
The tensor factors are \(E_0\), the normalized symmetric \(01,12\) components,
\(\mathrm{diag}(1,0,-1)/\sqrt2\) and the normalized symmetric \(02\) component.
Their orders are \(m=0,1,1,2,2\). The radial factors are normalized
\((1-x^2)^{m/2}\partial_x^m P_j(x)\) for Legendre polynomials \(P_j\),
with \(m\le j\le36\). These pole powers ensure smoothness in the invariant
sector. The mass matrix is the identity.

[weyl.csv](weyl.csv) records the first five eigenvalues for each input profile.
It includes the largest entry of the unsymmetrized matrix minus its transpose,
the degree-28 to degree-36 change and strong equation residuals.
The residual is \(\|G(\mathcal O^{(2)}Y-\lambda Y)\|_{L^2(dx)}\) for a unit mode.
It uses analytic second derivatives on 107 fresh Gauss nodes, with no projection
back into the trial space. For the 111 inputs the maximum raw asymmetry is
below \(5\,10^{-12}\), the largest change below \(2\,10^{-13}\), and the
largest of these residuals below \(7\,10^{-10}\). The solver also tests four
homogeneous backgrounds through \(j=12\) against the [equal-spin block
formula](../durkee_reall.py), including the reduced \(j=0,1\) blocks.

[weyl_fourier.csv](weyl_fourier.csv) applies the same intrinsic differential
check to degree-36 eigenpairs from [fourier.py](fourier.py), with covariant
phase derivatives and Jacobi radial equations. For \(\tau=4,\ (2,-2)\) it
gives \(\lambda_1\simeq-0.250789084149\) and residual below \(3\,10^{-13}\).
The invariant value on this background is about \(-0.237939332686\).
For the tilted order-zero input n0_s0.12_N80 the invariant minimum is about
\(-0.251251832985\), and a fixed degree-six integer trial gives
\(-0.250746717929\). Those order-zero values are numerical. The interval
argument above concerns only the specified order-one Fourier sector.
