# The constraint identities and geometric transfer

[Certificate](certificate.json) · [Raw coefficients and rational bounds](echo.py) ·
[Tensor identities](tensors.py) · [Verifier](verify_geometry.py) · [Tests](test_geometry.py)

Assume the selected gauged equations have a root with **joint** error
at most \(2^{-277}\) and the homogeneous sharp operator is injective
at a strictly smaller pair of admissible weights. These are separate
parts of the Stage 1 proof. We obtain the analytic solution, wedge,
scaling, quantitative decimal enclosures and nonzero curvature of the
main theorem of [Reiterer and Trubowitz, §§1–3, equations (2), (3),
(11) and (16)](https://arxiv.org/pdf/1203.3766v1). We also obtain the
Bondi conventions used in the subsequent stages.

The integer check uses the compressed dyadic input and Python's
standard library. Symbolic checks use SymPy. The implementation derives
the differential identities by first-derivative elimination, and
contracts the four-dimensional connection directly in each of three
charts. The calculation uses the reference fields and mathematical
definitions only. No original algebra program or numerical record
enters the verification.

From the repository root run

~~~sh
.venv/bin/python -B review/rt-independent/geometry/verify_geometry.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/rt-independent/geometry
~~~

The first invocation recomputes the complete record and compares
it byte for byte. Use the optional --write flag to issue a new record.
The tests include corrupted gauge, parity and commutator conventions,
a second arctangent identity, and an incorrect scalar normalization.

## 1. Analytic data and conventions

Write \(\nu\) for the positive parameter called \(\mu\) by RT.
Put \(\alpha=65/64,\ \beta=5/4,\ c_j=2-\delta_{j0}\) and
\(\epsilon=2^{-277}\). The selected fields are
\(a,\ B_-, C_-, F_-\) in order, where a coefficient table \(v\) gives
\[
 \sum_{m,n\ge0}c_m c_n T_n(x)
       \operatorname{Re}(v_{mn}e^{im\tau/2}),\qquad
 \|v\|_*=\sum_{m,n\ge0}c_mc_n\alpha^m\beta^n
       (|\operatorname{Re}v_{mn}|+|\operatorname{Im}v_{mn}|).
\]
The assumed bound is on \(|\delta\nu|\) plus all four coefficient
errors measured in this norm. The parser verifies the decompressed
SHA-256, the scale and four field exponents \(-650\), offsets,
dimensions, all nested integer pairs, and the end of the input.
It checks reality at \(m=0\), even temporal indices for the first
three fields, odd temporal indices for the last, odd radial parity of
\(a\), and \(\operatorname{Re}(F_-)_{10}=0\). Require the same
linear restrictions on the correction. The direct norm sum uses
integers with denominator \(2^{650+6(450-1)+2(1350-1)}\).

Complexify in time by pairing the two frequencies with conjugate
coefficients. From \(T_n((z+z^{-1})/2)=(z^n+z^{-n})/2\), the norm bounds
the uniform absolute sum on \(|\operatorname{Im}\tau|\le2\log\alpha\),
in the closed Bernstein ellipse of parameter \(\beta\). We get joint
analyticity inside, including the entire real strip
\(|x|<41/40\). Each perturbation on this strip is bounded by its own
contribution to the joint error. Products are ordinary convolution after
even extension in \(n\) and conjugate reflection in \(m\).
If both weights are reduced by a common factor less than one while
remaining above one, every derivative of fixed order has finite norm.
For example \(T_n'\) has Chebyshev mass \(n^2\), all its degrees at
most \(n\), by the sine quotient for \(T_n'\). The weight loss absorbs
these powers and the temporal factors \(m/2\). Divided differences
at the axis also have finite reduced norm by the geometric sum for
division in the Chebyshev basis. We can take intermediate widths as
needed.

Let \(P\) reflect \(x\). Set \(B_+=-PB_-\), and likewise for \(C,F\).
Use
\[
 D_s=s\partial_\tau+\nu(1+sx)\partial_x,\qquad s=\pm1 .
\]
These satisfy \(PD_s=-D_{-s}P\) and
\([D_-,D_+]=\nu(D_-+D_+)\). The fields have period \(4\pi\), and a
time shift by \(2\pi\) changes just the signs of \(F_\pm\).
In fact \(\operatorname{Im}(F_-)_{10}>.2349\) after charging
\(\epsilon/(2\alpha)\). Uniqueness of Fourier and Chebyshev coefficients
implies any common positive time period is at least \(4\pi\).

## 2. Recovering both omitted equations

Here is a compact specification of the residuals used to generate all
the identities. Fix \(s\), write \(b=B_s,\ B=B_{-s},\ c=C_s,\ f=F_s\)
and \(H=(a-b-B)^2/4\). In order \(1,2,2\sharp,3,4\) form
\[
 \Omega^s=
 x(D_s+s\nu)(a,B,b,C_{-s},F_{-s})^{\mathsf t}
 +\nu(2a,a+b+B,2(b-c),-a,f+F_{-s})^{\mathsf t}
 +x\begin{pmatrix}
 H-b(a+B)+c(a+b-B)-f^2\\
 H-2bB\\ b(2c-b)-f^2\\ bB-H-f F_{-s}\\ -fB-F_{-s}b
 \end{pmatrix}.
\]
The program checks \(P\Omega^+=-\Omega^-\) on independent first
derivatives. In this paragraph only, take \(b,c\) to be respectively
the even and odd parts of \(B_-\), \(d,e\) those of \(C_-\), \(f,g\)
those of \(F_-\). Selection takes
\((\Omega^+_1-\Omega^-_1)/2,\Omega^+_2,\Omega^+_3,\Omega^+_4\).
The coefficients of \(x\) in the nonlinear part are precisely
\[
 (b-d)a-2be+2fg,\quad
 a^2/4-ac+2b^2-c^2,\quad
 f^2-g^2-b^2-a^2/4+ac,\quad
 2(bf-cg).
\]
This is checked as a polynomial identity, including the transport terms
and \(\nu(0,a+2c,-a,2g)\). The latter are odd or zero, so dividing
the selected numerators by \(x\) with regularized division loses
no equation. Vanishing of the selected coefficient series makes
\(\Omega_1^+=\Omega_1^-=z\) odd in \(x\), kills \(2,3,4\) for both
signs, and leaves \(h=\Omega^-_{2\sharp}\) with
\(\Omega^+_{2\sharp}=-Ph\).

To see why these residuals satisfy a closed system, form
\[
 T_1=\tfrac{x}{2}[(D_++\nu)\Omega^-_1-(D_--\nu)\Omega^+_1],
 \qquad
 T_2=x[(D_++\nu)\Omega^-_{2\sharp}-(D_--\nu)\Omega^+_2].
\]
No same-direction second derivative is needed. Use fourteen independent
first derivatives and seven independent mixed derivatives \(D_+D_-\),
replacing \(D_-D_+\) by the commutator formula. Each residual \(r\)
has its own distinct leading first derivative \(q_r\) with coefficient
\(x\). For each \(T\), generate the multipliers
\(M_r=-\partial_{q_r}T/x\). Exact expansion verifies
\(T+\sum_r M_r r=0\) identically, before imposing any equations.
On the selected solution, substitute \(z,0,h_o-s h_e,0,0\) for
the five residuals with sign \(s\), where \(h_e,h_o\) are the even
and odd parts of \(h\). The two reduced identities, checked separately,
give after division by \(x\)
\[
 \begin{pmatrix}
 (\partial_\tau+\nu x\partial_x+\nu)z\\
 (D_++\nu)h+\nu z/x
 \end{pmatrix}
 +
 \begin{pmatrix}
 (b-d)z-(a/2+e)h_e+(b+d)h_o\\
 (a/2-c)z+(2b-c-a/2)h
 \end{pmatrix}=0 .
\]
The regular term \(z/x\) is defined by analyticity at zero.
Both residuals have even time modes, since \(F\) enters them only
quadratically. The estimates in §1 place \(z,h\) and their derivatives
in the reduced spaces with exactly the parity restrictions of the sharp
problem. Thus the assumed sharp injectivity gives \(z=h=0\).
This argument requires no frame positivity before applying injectivity.

## 3. Frame and primitives

Put \(A=\nu+x(a-B_--B_+)/2=\nu+x^2 Q\). Because the numerator
defining \(Q=(a-B_--B_+)/(2x)\) is odd, \(A,Q\) are analytic and
even. The exact frame identities are
\[
 \Omega_1^s-\Omega_2^s-\Omega_{2\sharp}^s
 =2[D_s A-A(B_s-C_s)].
\]
After vanishing of the residuals, add the two equations to obtain
\(\nu A_x=A(B_--C_-)_o\). Starting from \(A(\tau,0)=\nu\),
integration gives positivity directly. With
\(G=\|(B_{-,\rm ref}-C_{-,\rm ref})_o\|_*+\epsilon\)
and \(\nu_{\min}=\nu_{\rm ref}-\epsilon\),
\[
 A\ge\nu_{\min}\exp[-41G/(40\nu_{\min})]>2.1285\cdot10^{-6}.
\]
The code subtracts the coefficient arrays before taking absolute
values and retains only odd radial terms.

Define one-forms by \(\eta(D_s)=C_s+s\nu,\ \theta(D_s)=F_s\).
Their curls on \((D_-,D_+)\) multiplied by \(x\) are
\(\Omega_3^--\Omega_3^+\) and \(\Omega_4^--\Omega_4^+\), respectively.
The two vector fields are a basis, and closure extends to the axis
by continuity. On the simply connected real strip integrate to
\(d\zeta=\eta,\ d\phi=\theta\). Choose the additive constants by
\(\zeta(0,0)=0,\ \phi(2\pi,0)=-\phi(0,0)\).
The forms are invariant under reflection, so the primitives are even
since the reflection fixes the axis. Then
\[
 B_s=D_s(\zeta+\log A)-s\nu,\quad
 C_s=D_s\zeta-s\nu,\quad F_s=D_s\phi,\quad
 a=2(A-\nu)/x+2\nu\partial_x(\zeta+\log A).
\]

## 4. Independent metric calculation

Write \(E=e^\zeta\), \(r=x/(EA)\), and use the metric
\[
 g=E^{-2}\big[-d\tau^2+(dx/\nu-x\,d\tau)^2\big]+r^2 d\mathbb S^2 .
\]
For \(x>0\) compute its four-dimensional Ricci tensor and scalar wave
operator in coordinates \((\tau,x,y,\chi)\) with angular metric
\(dy^2/(1-y^2)+(1-y^2)d\chi^2\), taking \(y=\cos\theta\).
Treat \(E,A,\phi\), their first derivatives and symmetric second jets
as independent. In each metric calculation the verifier inverts the
four by four metric, computes
\(\Gamma^a_{ij}=g^{ab}(\partial_j g_{ib}+\partial_i g_{jb}
-\partial_b g_{ij})/2\), then uses
\[
 R_{ij}=\partial_a\Gamma^a_{ij}-\partial_j\Gamma^a_{ia}
        +\Gamma^a_{ba}\Gamma^b_{ij}-\Gamma^a_{bj}\Gamma^b_{ia}.
\]
The equator restriction \(y=0\) is made **after** differentiation.
Rotational symmetry transfers the identities to every sphere point.
The scalar operator is the metric trace of the covariant Hessian.

Use the frame \(e_0=\partial_\tau+\nu x\partial_x\),
\(e_1=\nu\partial_x\), \(e_{2,3}=A/x\) times the equatorial
angular coordinate vectors. For \(L=\operatorname{Ric}-2d\phi^2\)
and \(S=\Omega^-+\Omega^+\), substitution of the last formulas of
§3 verifies
\[
\begin{aligned}
 2x L_{00}&=-S_2+S_{2\sharp}-S_3,&
 2x L_{11}&=S_1+S_3,\\
 2x L_{01}&=\Omega_1^+-\Omega_1^-+\Omega_3^+-\Omega_3^-,&
 4x L_{22}=4x L_{33}&=S_1+S_2-S_{2\sharp},\\
 2x E^{-2}\Box_g\phi&=S_4 .
\end{aligned}
\]
All off-diagonal components with an angular index vanish. This proves
the equations on \(x>0\). In Cartesian coordinates \(X^i\) of radius
\(x\), the inverse metric is \(E^2\) times the negative square of
\(\partial_\tau+\nu X^i\partial_i\) plus the sum of the squares of
\(A\partial_i-Q X^i X^j\partial_j\) as symmetric tensors. The spatial
frame has eigenvalues \(\nu,A,A\), and \(\zeta,\phi,Q\) extend
analytically in \(x^2\). This gives a regular Lorentzian center and
the same equations there by continuity.

In particular the scalar curvature at the normalized center \((0,0)\)
is \(-2\phi_\tau(0,0)^2=-2F_-(0,0)^2\).
Direct summation with \(T_n(0)=\cos(n\pi/2)\) and the error
\(\epsilon\) proves it is below \(-.20489\).

## 5. Null signs, clock and scaling

Set \(u=-(1+x)e^{-\nu\tau},\ v=-(1-x)e^{-\nu\tau}\).
The determinant is \(2\nu e^{-2\nu\tau}>0\). Inversion gives
\(x=(u-v)/(u+v)\) and \(\tau=-\log(-(u+v)/2)/\nu\). Hence
\(0<x<41/40\) covers the full wedge \(u<0,\ u<v<-u/81\),
including a neighborhood across \(v=0\). Reflection interchanges the
two coordinates. The radial metric is \(-L^2du\,dv\) with
\(L=e^{\nu\tau}/(\nu E)\). A second independent metric computation
in this chart gives
\[
 (rr_u)_v=(rr_v)_u=-L^2/4 .
\]
At the center \(r_v=-r_u=L/2\) at each finite axis point.
Integrating from the axis gives \(r_v>0,\ r_u<0\) on \(u<v<0\).
For \(v=0\), the second sign follows by integration up to zero.
For the first, retain just the integral over \(u\le u'\le u/2\)
for \(v\) sufficiently near zero and pass to the limit. Continuity
and strict positivity give a strictly positive lower bound there.

The shift \(\tau\mapsto\tau+2\pi\) adds a constant \(T\) to \(\zeta\)
and negates \(\phi\), by the parities and primitive normalizations.
The cone speed and two means give
\[
 \partial_\tau\log(R_0/r)|_{x=1}=\nu-B_-(\tau,1),\quad
 T=2\pi(\nu-\langle B_-(\cdot,1)\rangle)
  =2\pi(\nu-\langle C_-(\cdot,0)\rangle).
\]
Indeed \(D_-\log r=\nu/x-B_-\) and \(D_-=-\partial_\tau\)
on the cone. At the center \(\zeta_\tau=\nu-C_-\).
The means use just the zero time row. The joint error gives
\(|\delta T|\le2\pi\epsilon<2.588\,10^{-83}\) for either expression,
and bounds the discrepancy between the two reference means by
\(\epsilon\). Check the discrepancy and intersect the resulting
intervals. The computed enclosures imply the decimal assertions of
RT (2) and (3) to the stated \(10^{-80}\) tolerance.
The echo rescales \((u,v)\) by \(\rho=\exp(-2\pi\nu)\), the metric
by \(e^{-2T}\) and scalar curvature by \(e^{2T}\). The nonzero center
curvature ensures a nonzero value at a nearby interior point.
Iteration yields unbounded absolute curvature along an echo sequence.

The clock speed is also enclosed numerically on the entire circle.
The unperturbed speed is the real part of an ordinary polynomial
of degree at most 224 in \(e^{i\tau}\), scaled by \(2^{-650}\).
Use \(1024\) intervals in \(t\in[0,1]\) on each quadrant via
\((1-t^2+2it)/(1+t^2)\), rotated by quarter turns. All sample points
are rational. Each Horner step floors two coordinates after an exact
unit rotation, with Euclidean error below two integer units. Rotation
preserves earlier error norms. Consecutive angles differ by at most
\(2/1024\), since \(d(2\arctan t)/dt\le2\).
For coefficients \(a_j\), the linear chord error is at most
\(\sum j^2(|\operatorname{Re}a_j|+|\operatorname{Im}a_j|)/(2\cdot1024^2)\).
After including the joint correction the speed lies strictly between
.247098 and .300881.

All transcendental bounds here use rational arithmetic. The arctangent
addition law gives \(\pi=16\arctan(1/5)-4\arctan(1/239)\), with the
branch fixed by positivity and the first-quadrant bounds. Use two
successive alternating partial sums. For positive exponent \(z\)
round the input outward on a \(10^{-108}\) grid. Use the degree \(N\)
exponential series, adding at the upper endpoint \(y\) the tail bound
\(y^{N+1}/[(N+1)!(1-y/(N+2))]\). The code checks convergence, uses
\(N=120\) for the optical factors and 180 for the frame estimate,
and takes reciprocals by reversing the endpoints.

## 6. Bondi normalization

Take \(dU/du=W=L(u,u)>0\) and change to \((U,r)\) inside and on
the cone. The strict sign of \(r_v\) justifies the radial change.
A direct pullback gives the radial metric \(-g b\,dU^2-2g\,dU\,dr\)
with \(g=L^2/(2Wr_v),\ b=-2r_u/W\), both one at the center.
Set \(\psi=\phi/\sqrt2,\ H=(r\psi)_r\). The third direct tensor
calculation, now with \(\operatorname{Ric}=4d\psi^2\), gives
\[
 (\log g)_r=2r\psi_r^2,\qquad (rb)_r=g,\qquad
 (\partial_U-b\partial_r/2)H=r b_r\psi_r/2 .
\]
For \(y=v/u\) on a fixed outgoing cone ending at optical time \(t\),
\(x=(1-y)/(1+y)\), \(\tau=t-\log(1+y)/\nu\) and
\(\partial_y=-D_+/[\nu(1+y)]\). Denote evaluation at \((\tau,-x)\)
by a hat. Then \(D_+\log r=\nu/x+\widehat B_-\),
\(D_+\phi=-\widehat F_-\), and
\[
 Y=\frac{r}{r(u,0)}
 =(1-y)\exp\!\left(-\int_0^y\frac{\widehat B_-(s)}{\nu(1+s)}\,ds\right),
 \quad J=-Y_y>0,\quad
 \psi_Y=-\frac{\widehat F_-}{\sqrt2\,\nu(1+y)J},
 \quad H_Y=2\psi_Y+Y\psi_{YY}.
\]
The reflected argument in the pullback and the unreflected cone
clock therefore follow from the same chart. This concludes the
geometric implication under the two hypotheses at the start.
