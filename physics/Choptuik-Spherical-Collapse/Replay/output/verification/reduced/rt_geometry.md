# From the periodic RT equations to the Bondi chart

[Exact algebra](rt_geometry_algebra.py) · [Coefficient check](rt_geometry.py) ·
[Record](rt_geometry.json) · [Tests](../../../tests/test_reduced_rt_geometry.py)

The [combined proof](rt_proof.md) verifies both hypotheses below.

**Conditional transfer theorem.** Let the selected RT equations have a
zero in their gauged space, within \(2^{-277}\) of the reference in the
joint norm below. Assume the homogeneous sharp system has only the zero
solution in the class of the resulting residuals. These premises imply
the geometric conclusions of the **Main result** in §1 of
[Reiterer and Trubowitz, Choptuik's critical spacetime exists](https://arxiv.org/abs/1203.3766v1).
They give an analytic Einstein–scalar solution across the critical cone,
a regular center, the stated echo symmetry and unbounded scalar curvature.
The last part below derives the additional chart conventions used by
[the phase calculation](phase_source.py) and [the signed trial](trial_source.md).

The [residual](rt_residual.md), [contraction](rt_contraction.md) and
[exterior operator](rt_exterior.md) estimates are separate. This check
alone supplies neither an inverse bound nor a proof that the zero
exists. The RT existence statement makes no claim about perturbations,
global uniqueness, critical exponents, or an asymptotically flat exterior.
The two analytic arguments below deduce frame positivity from a radial
ODE after the constraints vanish, and the signs of the null expansions
inside and on the cone from the angular equation and axis regularity.

## Fourier and Chebyshev conventions

Write \(P f(\tau,\xi)=f(\tau,-\xi)\), \(\alpha=65/64\),
\(\beta=5/4\), \(c_j=2-\delta_{j0}\). Extend the nonnegative-index
coefficients by even reflection in \(n\) and conjugate reflection in
\(m\). For real \(\tau,\xi\) the scalar series and norm are
\[
 F(v)=\sum_{m,n\ge0}c_mc_n\,T_n(\xi)
     \operatorname{Re}(v_{mn}e^{im\tau/2}),\qquad
 |v|_*=\sum_{m,n\ge0} c_mc_n\alpha^m\beta^n
      (|\Re v_{mn}|+|\Im v_{mn}|).
\]
The assumed error is \(|\delta\mu|+\sum_{i=1}^4|\delta v_i|_*\le
\epsilon=2^{-277}\) relative to the sum of RefA and RefB. This is the
ball in RT §4 with scalar weight one and the radius in §5. It implies
both of their separate estimates for the scale and multifield. In
particular \(\mu>0\) since the reference scale exceeds \(\epsilon\).
The coefficient check reads all four \(450\times1350\)
arrays in [the reference](../inputs/rt/RefAplusB.dat.xz) as integers
scaled by \(2^{-650}\). The reality condition is \(v_{0n}\in\mathbb R\).
Fields 1–3 have even \(m\), field 4 has odd \(m\), field 1 has odd \(n\),
and \(\Re(v_{4,1,0})=0\). These hold by inspection of the reference and
by the correction space for the true fields. In particular
\(\omega_i=F(v_i)\) are real, \(P\omega_1=-\omega_1\), and only
\(\omega_4\) changes sign at time \(2\pi\).
The actual \(\Im(v_{4,1,0})\) exceeds \(0.2349\) even after charging
\(\epsilon/(2\alpha)\). Any period of \(\omega_4\) is therefore a
multiple of \(4\pi\) by uniqueness of both expansions.

For complex time, replace the real part in the formula for \(F\) by
\((v_{mn}e^{im\tau/2}+\overline{v_{mn}}e^{-im\tau/2})/2\).
For \(|\Im\tau|<2\log\alpha\) and \(\xi\) inside the open Bernstein
ellipse of radius \(\beta\), the exponential Fourier and Chebyshev weights
are dominated by the norm. The real interval extends to
\(|\xi|<(\beta+\beta^{-1})/2=41/40\). The series converge normally
on smaller closed domains there. Each field correction is bounded by
\(\epsilon\), and its time derivative at real time by \(64\epsilon\) since
\(m/2\le64\alpha^m\). These bounds also justify Cauchy estimates for
the pullbacks on any smaller ellipse whose image is inside the joint
domain. Convolution corresponds to pointwise product by absolute
convergence. Reflection multiplies a coefficient by \((-1)^n\).
For a fixed time mode and nonnegative radial index \(n\), the coefficients
of \((1+\xi)f_\xi\) and \(Xf=(f-f(\tau,0))/\xi\) are respectively
\[
 nv_n+2\sum_{j>n}jv_j,\qquad
 2\sum_{h\ge0}(-1)^h v_{n+1+2h}.
\]
The first follows from \(T_j'=j U_{j-1}\), the second by multiplying by
\(\xi\) and matching every nonconstant coefficient. These formulas
extend from polynomials by exponential decay. Taking derivatives can
require slightly smaller exponential weights.

## From selected equations to the sharp system

Use \(D^\sigma=\sigma\partial_\tau+\mu(1+\sigma\xi)\partial_\xi\)
and \(\omega_i^-=\omega_i,\ \omega_i^+=-P\omega_i\) for \(i=2,3,4\).
List the residuals in order \(1,2,2\sharp,3,4\). The function
[omega](rt_geometry_algebra.py) implements the five local first-order
equations of RT §2 for either sign. The calculation expands the polarized
convolution formula of §3 separately, proves its symmetry and checks
\[
 \Omega^+=\xi(D^++\mu)
   (\omega_1,\omega_2^-,\omega_2^+,\omega_3^-,\omega_4^-)^t
  +\mu\Gamma_1\omega+\xi\Gamma_2(\omega,\omega).
\]
The [projected product test](../../../tests/test_reduced_rt_geometry.py)
also matches the four pointwise polynomials in the modular residual
calculation, including the frequency shift in products of two odd modes.

The selection applies \(X\) to the even part of row 1, and to the
entire rows \(2,3,4\) in physical numbering. Each selected numerator
vanishes at \(\xi=0\) since the terms from \(\Gamma_1\) in these rows
are odd before projection and all remaining terms have a factor \(\xi\).
Hence multiplying back by \(\xi\) recovers the selected numerators. Thus
\((1+P)\Omega_1^+=\Omega_2^+=\Omega_3^+=\Omega_4^+=0\).
Using \(PD^\sigma=-D^{-\sigma}P\) gives \(P\Omega_i^+=-\Omega_i^-\).
Consequently \(z=\Omega_1^-=\Omega_1^+\) is odd in \(\xi\),
\(h=\Omega_{2\sharp}^-=-P\Omega_{2\sharp}^+\), and these are exactly
the two sharp unknowns.

The algebra check first verifies both full differential identities of
RT §2.3 before imposing any equations. It treats seven field values,
their first null derivatives and one mixed derivative each as independent,
using \(D^-D^+=D^+D^-+\mu(D^-+D^+)\) on each field.
In particular these identities require no positivity premise.
The odd and even coefficient columns are given in
[bianchi_columns](rt_geometry_algebra.py). Substituting the selected
equations leaves
\[
 \begin{pmatrix}
 \tfrac12(1-P)(D^++\mu)z\\
 (D^++\mu)h
 \end{pmatrix}
 +\mu\binom{0}{Xz}+\Gamma_2^\sharp(\omega,(z,h))=0 .
\]
Division by \(\xi\) is valid off the axis and at the axis by analyticity.
The projected first operator is the parity-preserving part of \(D^++\mu\)
on odd inputs. The remaining bilinear term is checked directly against
the sharp formula in §3. Sharp uniqueness now implies that all ten
\(\Omega\)'s vanish.

There is a norm issue in applying uniqueness. The derivatives defining
\(z,h\) need not have finite norm at the original weights. They have
finite norm at \((\lambda\alpha,\lambda\beta)\) for every
\(\max(\alpha^{-1},\beta^{-1})<\lambda<1\), since a polynomial
factor in either index is absorbed by the reduction in weights.
For example, the derivative formula above has column mass at most
\(2j(j+1)\) times the reduced radial input weight, and
\(\sup_j j(j+1)\lambda^j<\infty\). The extra derivatives in the
homogeneous system are justified by first taking \(z,h\) at any
scale strictly between \(\lambda\) and 1. Both fields have even time
modes, since \(\omega_4\) enters their defining residuals only through
squares. Only \(z\) is required to be odd
in the radial index. This puts them in the sharp space of
[the contraction check](rt_contraction.md) §4. Its full operator
argument interpolates the conjugated defect between scales 1 and
\(128/129\) to obtain a strict bound at a specific scale below 1.
The alternative scale \(65535/65536\) in §5 there belongs to the
original RT block estimates, which have different matrix hypotheses.

## Frame regularity and positivity

Define
\[
 Q=\frac{\omega_1-\omega_2^--\omega_2^+}{2\xi},
 \qquad A=\mu+\xi^2 Q.
\]
The numerator is odd, so \(Q\) extends to a real analytic even function.
An exact polynomial identity checked for both signs is
\[
 \Omega_1^\sigma-\Omega_2^\sigma-\Omega_{2\sharp}^\sigma
 =2\big[D^\sigma A-A(\omega_2^\sigma-\omega_3^\sigma)\big].
\]
Adding the resulting first-order equations gives
\(2\mu A_\xi=A(\omega_2^-+\omega_2^+-\omega_3^--\omega_3^+)\).
Since \(A(\tau,0)=\mu>0\), the solution is a positive exponential.
In fact for \(B=|v_{2,\rm ref}|_*+|v_{3,\rm ref}|_*+\epsilon\),
\[
 A\ge \mu\,\exp[-41 B/(40\mu)]>4.20\,10^{-20}.
\]
The checker computes both weighted sums with exact integers. The bound
is only used to exclude degeneracy. We may now divide by \(A\) to obtain
\(D^\sigma\log A=\omega_2^\sigma-\omega_3^\sigma\).

For the one-forms defined by
\(\eta(D^\sigma)=\omega_3^\sigma+\sigma\mu\) and
\(\theta(D^\sigma)=\omega_4^\sigma\), the exterior derivatives evaluated
on \((D^-,D^+)\), multiplied by \(\xi\), equal
\(\Omega_3^--\Omega_3^+\) and \(\Omega_4^--\Omega_4^+\).
These are checked identically. The two fields \(D^-,D^+\) have
determinant \(-2\mu\) in \((\tau,\xi)\) coordinates, so the identities
imply closure off the axis and by continuity on it. On the universal
cover \(\mathbb R\times(-41/40,41/40)\) integrate the forms to
\(d\zeta=\eta,\ d\phi=\theta\) with \(\zeta(0,0)=0\) and
\(\phi(2\pi,0)=-\phi(0,0)\).
Reflection preserves both forms, as its differential sends \(D^\sigma\)
to \(-D^{-\sigma}\) at the reflected point. Each primitive therefore
differs from its reflection by a constant which vanishes on the axis.
These normalizations uniquely determine the primitives for the given
coefficient solution. Moreover
\[
 D^\sigma(\zeta+\log A)=\omega_2^\sigma+\sigma\mu,\qquad
 2\xi Q+(D^-+D^+)(\zeta+\log A)=\omega_1 .
\]
This recovers all seven defining fields in RT §2.1. The convergent
even radial series of \(Q,\zeta,\phi\) at the axis give
analytic Cartesian fields by replacing \(\xi^2\) by \(\sum_i (x^i)^2\).

## Curvature and null signs

Write \(E_0=\partial_\tau+\mu x^i\partial_i\),
\(E_i=A\partial_i-Q x^i x^k\partial_k\), with spatial coordinates
summed in the radial vector. The metric inverse is
\(e^{2\zeta}(-E_0^2+\sum_i E_i^2)\) in symmetric tensor notation.
The spatial frame has eigenvalues \(\mu,A,A\), so the full metric is
analytic and Lorentzian throughout the ball. For \(\xi>0\) the
radial frame is \(e_0=E_0,\ e_1=\mu\partial_\xi\). Put
\[
 \eta_0=-d\tau^2+(d\xi/\mu-\xi\,d\tau)^2,\qquad
 h=e^{-2\zeta}\eta_0,\quad r=\xi e^{-\zeta}/A,\quad
 g_4=h+r^2 d\mathbb S^2 .
\]
Here \(D^\sigma=\sigma e_0+e_1\). The commutator is
\([e_0,e_1]=-\mu e_1\), giving the only nonzero base connection terms
\(\nabla^{\eta_0}_{e_1}e_i=\mu e_{1-i}\) and
\({\rm Ric}_{\eta_0}=\mu^2\eta_0\).
The warped product identities for \(g_4\) follow by adjoining the
mixed symbols \(\Gamma^i_{a j}=(r_a/r)\delta^i_j\) and
\(\Gamma^a_{ij}=-r\nabla^a_h r\,\gamma_{ij}\) for the unit sphere
metric \(\gamma\). In particular
\[
 \begin{aligned}
 {\rm Ric}^{(4)}_{ab}&={\rm Ric}^{h}_{ab}-2r^{-1}(\nabla_h^2 r)_{ab},\\
 {\rm Ric}^{(4)}_{ij}&=(1-|dr|_h^2-r\Box_h r)\gamma_{ij},\\
 \Box_{g_4}\phi&=\Box_h\phi+2\langle d\log r,d\phi\rangle_h .
 \end{aligned}
\]
Mixed components vanish. The checker substitutes
\({\rm Ric}^h=(\mu^2+\Box_{\eta_0}\zeta)\eta_0\) and the conformal
Hessian, with independent first and second derivatives of
\(\zeta,\log A,\phi\). For \(F={\rm Ric}^{(4)}-2d\phi\otimes d\phi\)
and \(S_i=\Omega_i^-+\Omega_i^+\), the resulting identities are
\[
\begin{aligned}
 2\xi F_{00}&=-S_2+S_{2\sharp}-S_3,\qquad
 2\xi F_{11}=S_1+S_3,\\
 2\xi F_{01}&=-\Omega_1^-+\Omega_1^+-\Omega_3^-+\Omega_3^+,\qquad
 F_{10}=F_{01},\\
 4\xi F_{\perp\perp}&=S_1+S_2-S_{2\sharp},\qquad
 2\xi e^{-2\zeta}\Box_{g_4}\phi=S_4 .
\end{aligned}
\]
The perpendicular component uses a unit tangential vector in the
unscaled RT frame. All right sides vanish. The field equations at the
axis follow by continuity in Cartesian coordinates.

Set \(u=-(1+\xi)e^{-\mu\tau},\ v=-(1-\xi)e^{-\mu\tau}\).
The notation in RT is \(u=u_+\), \(v=u_-\). This is an analytic
bijection from \(\tau\in\mathbb R,\ 0<\xi<41/40\) onto the entire
domain in their Main result,
\[
 M=\{(v,u):u<0,\ u<v<-u/81\},\qquad
 \xi=\frac{u-v}{u+v},\qquad
 \tau=-\frac1\mu\log\!\left(-\frac{u+v}{2}\right).
\]
Indeed \(v/u=(1-\xi)/(1+\xi)\) decreases from 1 to \(-1/81\).
This includes the open exterior collar beyond \(v=0\). Interchanging
\(u,v\) fixes \(\tau\) and reverses \(\xi\), so \(\phi,\zeta,Q\) all
extend by the stated analytic reflection across the diagonal.
With \(L=e^{\mu\tau-\zeta}/\mu>0\), the metric on \(M\times S^2\)
has radial part
\[
 h=-L^2du\,dv
   =-\frac{2e^{-2\zeta}}{\mu^2(u+v)^2}
      (du\otimes dv+dv\otimes du).
\]
Together with the angular part \(r^2d\mathbb S^2\) this is the metric
in RT §1.

In \(u<v<0\) the angular equation gives
\[
 (r r_v)_u=(r r_u)_v=-L^2/4 .
\]
The diagonal has \(r=0\) and bounded first derivatives at every finite
axis point. Integrating in \(u\) from \(v\) backwards gives \(r_v>0\).
Integrating in \(v\) from \(u\) forwards gives \(r_u<0\).
At \(v=0,\ u<0\) both inequalities stay strict. For the first, retain
the positive integral over \(u\le u'\le u/2\) and take \(v\uparrow0\).
For the second one can integrate all the way to zero. The analytic
extension through \(\xi=1\) justifies these limits. In particular this
argument never integrates through the accumulation point \(u=v=0\).

## Echo and curvature in the RT theorem

The shift \(\tau\mapsto\tau+2\pi\) preserves \(A,Q,d\zeta\) and
negates \(d\phi\) by the Fourier parities. Hence \(\zeta\) gains a
constant \(K\), and the sum of the shifted and original \(\phi\)
is a constant fixed to zero by its normalization. At the axis
\(\zeta_\tau=\mu-\omega_3^-(\tau,0)\). At the cone \(\xi=1\),
\(D^-=-\partial_\tau\) and \(D^-\log r=\mu-\omega_2^-(\tau,1)\).
The cone clock \(s=\log(R_0/R)\) with \(R=r(u,0)\) increases since
\(du/d\tau=-\mu u>0\) and \(r_u<0\). Its elapsed time is
\(T=K>0\) over the optical half-turn by the formula for \(r\), and
\[
 K=2\pi(\mu-\langle\omega_3^-(\cdot,0)\rangle)
  =2\pi(\mu-\langle\omega_2^-(\cdot,1)\rangle).
\]
Lengths rescale by \(e^{-K}\), optical labels by
\(\rho=e^{-2\pi\mu}\). The full echo has duration \(2K\).
The reference means use exactly the zeroth time row with the factors
\(c_n T_n(0)\) and \(c_n T_n(1)\). Their difference is bounded by
\(\epsilon\). Each formula for \(K\) has correction cost
\(2\pi\epsilon<2.588\,10^{-83}\) since the norm charges the scale
and all fields jointly. The checker verifies the two published decimal
errors of \(10^{-80}\) for \(K,\mu\) using exact decimal centers and
448-bit Arb. The record distinguishes this correction cost from the
independently rounded enclosures.

In coordinates on \(M\times S^2\) the shift is the diffeomorphism
\(\Theta(v,u,\omega)=(\rho v,\rho u,\omega)\), with \(\omega\in S^2\).
The metric formula gives \(\Theta^*g_4=e^{-2K}g_4\).
The scalar curvature \(\mathcal R=2g_4^{-1}(d\phi,d\phi)\) therefore
satisfies \(\mathcal R\circ\Theta=e^{2K}\mathcal R\).

To see that this curvature is nonzero somewhere, work in the connected
interior \(u<v<0\), where
\[
 \mathcal R=-8 L^{-2}\phi_u\phi_v,\qquad
 r\phi_{uv}+r_u\phi_v+r_v\phi_u=0 .
\]
If \(\mathcal R\) vanished identically there, analyticity would force
one of \(\phi_u,\phi_v\) to vanish identically. The wave equation and
the strict null signs proved above then force the other to vanish.
This would make \(\omega_4^-=D^-\phi\) zero on an open set and hence on
the entire connected cylinder, contradicting the certified first mode.
For a point \(p\) with nonzero curvature,
\(\lvert\mathcal R(\Theta^j p)\rvert=e^{2jK}\lvert\mathcal R(p)\rvert\)
diverges as the optical labels tend to zero. This proves unboundedness
along an echo sequence. It gives no limit along arbitrary approaches to
the accumulation point.

## Transfer to the reduced sources

Here restrict to \(u<0,\ u\le v\le0\), the region on which the
strict null signs were established, including their axis limits.
For central proper time \(U\), take \(dU/du=W=L(u,u)>0\).
At the center \(r_v=-r_u=L/2\), by the explicit radius. Change from
\((u,v)\) to \((U,r)\). The radial metric is
\(-g\bar g\,dU^2-2g\,dUdr\), where
\(g=L^2/(2Wr_v)\), \(\bar g=-2r_u/W\), both one at the axis.
The reduced scalar is \(\psi=\phi/\sqrt2\) so that
\({\rm Ric}^{(4)}=4d\psi\otimes d\psi\).
An independent Christoffel calculation in these coordinates gives
\[
 (\log g)_r=2r\psi_r^2,\qquad (r\bar g)_r=g,\qquad
 (\partial_U-\tfrac12\bar g\partial_r)H
 =\tfrac12r\bar g_r\psi_r,\quad H=\partial_r(r\psi).
\]
These are the radial and scalar equations used in
[the Bondi formulation](../../../plan/centre_cone/hypothesis_lwp_proof.md#12-coordinate-transformation-and-system-equations).

Finally let \(x=v/u,\ Y=r/R,\ J=-Y_x\). At fixed \(u\) let \(t\)
be the time at its cone endpoint. Then
\[
 \xi=(1-x)/(1+x),\quad \tau=t-\log(1+x)/\mu,\quad
 \partial_x=-D^+/[\mu(1+x)] .
\]
The reduced pullback uses the **reflected** argument
\(\widehat\omega_i=\omega_i^-(\tau,-\xi)=-\omega_i^+(\tau,\xi)\).
The clock above uses the unreflected \(+1\) at the cone.
From \(D^+\log r=\mu/\xi-\omega_2^+\) and \(D^+\phi=\omega_4^+\),
\[
 \begin{aligned}
 h&=\widehat\omega_2/[\mu(1+x)],\qquad
 Y=(1-x)\exp\left(-\int_0^x h(z)\,dz\right),\\
 J&=-u r_v/R>0,\qquad
 n=\psi_Y=-\widehat\omega_4/[\sqrt2\,\mu(1+x)J],\qquad
 w=H_Y=2n+Y n_Y .
 \end{aligned}
\]
All center values extend regularly. This proves exactly the radial
orientation, scalar scaling and field parity used by the reduced
source and launch checks.

## Replay

Run from the repository root with python-flint and SymPy.

~~~sh
.venv/bin/python -B output/verification/reduced/rt_geometry.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_rt_geometry.py
~~~

The script accepts --reference for a plain or xz-compressed copy.
The default uses tmp/track2-cert/RefAplusB.dat if present and the
archived xz file otherwise. The --check option authenticates the record
only. The --write option requires a byte-identical reconstruction.
The tests independently reverse a Bianchi multiplier and rescale the
scalar to ensure the identities detect both changes. They also compare
the reconstructed constants against the [phase record](phase_source.json).
