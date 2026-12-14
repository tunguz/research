# A global chart at odd angular maxima from order 197

Use the [normalization and notation of the confinement proof](ODD_RIGIDITY.md).
The order counts the interior zeros of \(G'''/G\), and the axes are
ordered. Include affine resonances when taking limits.

**Theorem.** At each odd \(n\ge197\) there is a unique global maximizer.
It is non-affine, even in the volume coordinate and has negative first
axis sign. Its angular value \(M_n\) is specified by a single strictly
concave scalar maximization in §7, with a convergent rational algorithm
for \(\log(M_n/K_n)\).

The whole order surface over \(K\ge K_n\) is a closed disk. Its
only angular critical point is the maximum, which is nondegenerate.
At \(K=K_n\) the circle contains the homogeneous seed. Removing that
point leaves one open non-affine arc. For \(K_n<K<M_n\) the fiber is a
single non-affine circle with two reflection-fixed profiles, hence an
interval after reflection. At \(K=M_n\) it is one point and above
\(M_n\) it is empty. Every non-affine point in this disk belongs to
the signed component attached to Kerr, and the entire non-affine
range is \((0,M_n]\) by [continuation below the resonance](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

The [earlier large-order theorem](HIGH_ORDERS.md) gives an existential
cutoff. Our explicit argument uses the phase coordinate to remove the
variable leading coefficient. We solve a *projected* system with a
separate, simple eigenvalue equation. For this system there is a
uniform analytic ball in scaled variables. The original equations
hold throughout the ball by analytic continuation from the local
bifurcation. This avoids dividing by a small non-affine amplitude.
The [constant checks](verify_phase_chart.py) use rational arithmetic.
The proof is outside Lean.

## 1. Variables and projected equations

Put \(l=n+3,\ \lambda=l(l+1),\ b=10/(3\lambda-8),\ m=(1-b)/3\),
\(\alpha=2(1-m),\ \beta=2(1-2m),\ K_n=m^3\alpha^2\beta\). Let
\[
 H=(\pi/\ell)^2,\quad \ell=\int_{-1}^1Q^{-1/2}\,dx,\quad
 \theta=\sqrt H\int_{-1}^x Q^{-1/2}\,dx,\quad X=-\cos\theta,\quad
 d=1-X^2,\quad t=dx/dX,\quad g=t_\theta/t,\quad h=H/b=1-\delta .
\]
Unmarked means and norms use \(dX/2=\sin\theta\,d\theta/2\).
Write \(p=\sqrt3 X,\ \eta=\sqrt{2l+1}P_l(X)\) for two orthonormal
Legendre modes, and \(\mathcal D=-\partial_X(d\partial_X)\). Set
\[
 F=\frac1b\log(G/m),\quad U=\frac1b\log(G^2P/(m^3\alpha)),\quad
 \kappa=\frac1b\log(K/K_n),\quad v=U-3F,\quad j=3F-2U+\kappa .
\]
For scalar or function arguments let
\(E(y)=(\exp(by)-1)/b,\ R(y)=(E(y)-y)/b\). Define
\[
 \begin{aligned}
 a&=((1-b)E(F)-\delta)/h,\quad w=4\sqrt d/\pi,\quad \langle w\rangle=1,\\
 N&=2mR(F)+\alpha R(v),\qquad
 B=6mR(F)+\alpha R(v)+\beta R(j),\\
 \mathcal B&=3-4m/\alpha-4m/\beta=25\lambda/((\lambda-1)(\lambda+4)).
 \end{aligned}
\]
On genuine profiles the equations of [the effective proof](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
give
\[
 \begin{aligned}
 g_\theta+2g\cot\theta&=a-g^2,\qquad
  \langle w(a-g^2)\rangle=0,\\
 (\mathcal D-2)U&=D-\beta\kappa/(bh),\quad
 D=2\delta U/h+gU_\theta-B/h,\\
 (\lambda-\mathcal D)F&=\alpha U/(bh)+J,\quad
 J=N/h-\lambda\delta F/h-gF_\theta,\\
 \kappa&=\mathcal B\langle t E(F)\rangle
       -b\langle t(3R(F)+2R(v)+R(j))\rangle .
 \end{aligned}                                                    \tag{1}
\]
Indeed \(Q=Hdt^2\) and the flux of \(F\) is
\(H(-\mathcal D F+gF_\theta)\). The last row follows by integrating
the logarithmic fluxes and using the product law for \(K\).
We always define \(t\) by integrating \(g\) and normalizing the
exponential to mean one.

The remaining scalar input is the oscillation eigenvalue.
Use the reference modes \(Y_i\) of [the phase calculation](EFFECTIVE_EVEN.md#the-mode)
orthonormal for ordinary \(d\theta\), with energies
\(E_i=(i+3)(i+4)-8/3\), in particular \(E_n=10/(3b)\).
Here \(E_i\) is indexed, unlike \(E(y)\).
Define \(\mathcal T\) as in (9) of that calculation, by integration
of \(\psi_\theta+2\psi\cot\theta=u\) from the nearer end and
taking \(\mathcal T u=\psi\cot\theta\).
Our input potential, defined even off the solution set, is
\[
 V=35[-a/6+\mathcal T(a-g^2)/2+g^2/4] .
\]
If the perturbed eigenvalue near \(E_n\) is \(E_n+\tau\), update
\(\delta\) to \(\tau/(E_n+\tau)\). For genuine profiles
\(\mathcal T(a-g^2)=g\cot\theta\) and this is exactly the
Liouville transformation. In §2 we identify the eigenvalue by index.

### One iteration

Fix \(s=\langle p F\rangle,\ Z=\langle\eta F\rangle\). Superscript
\(+\) indicates the new iterate. Expressions on the right otherwise use
old inputs. Let \(D_2^{-1}\) invert \(\mathcal D-2\) on degrees
\(\ge2\) and vanish on degrees 0 and 1. Let \(R_l\) invert
\(\lambda-\mathcal D\) except at degrees \(0,1,l\), where it vanishes.
Write \(\Pi_{01}\) for the first two degrees.

1. Compute \(\delta^+\) from the eigenvalue. Compute \(g^+\) by
   solving \(\psi_\theta+2\psi\cot\theta=\operatorname{proj}(a-g^2)\)
   with both regular ends. Here the orthogonal projection removes
   the component along \(\sqrt d\), making the two integrals agree.

2. Set \(U_\perp^+=D_2^{-1}D\) and
   \(F_\perp^+=R_l[\alpha U_\perp^+/(bh)+J]\).
3. Use the compatibility condition in (1) for the constant
   \[
   c^+=\frac{\delta+h\langle wg^2\rangle}{1-b}
       -\langle(w-1)(Z\eta+F_\perp^+)\rangle
       -b\langle w R(F)\rangle .
   \]
   Set \(F^+=c^++sp+Z\eta+F_\perp^+\).
4. Use
   \[
   U^+=U_\perp^++(b/\alpha)
     [\lambda c^++(\lambda-2h)sp-\Pi_{01}(N-hgF_\theta)] .
   \]
5. Compute \(\kappa^+\) from the last row of (1), using \(F^+\) in the first mean only.

This iteration temporarily omits the lowest two \(U\) equations
and the degree \(l\) equation for \(F\). It does not presume that
any one of the omitted equations forces the others.

## 2. The simple eigenvalue

Let \(L=\log(3l)\). With \(e_i=\sqrt{2/\sin\theta}\,Y_i\), the
kernel bound in [the reference proof](EFFECTIVE_EVEN.md#uniform-bounds-on-the-reference-basis)
gives
\[
 K_i'=\|e_i^2\|_2\le4.5\sqrt{\log(3\max(l,i+3))}.
\]
Thus \(|\langle V e_i e_j\rangle|\le\|V\|_2\sqrt{K_i'K_j'}\).
For the off-mode denominators put
\[
 S=\sum_{i\ne n}\frac{K_i'}{|E_i-E_n|}\le 12L^{3/2}/l<1 .
\]
Indeed up through \(i+3\le2l\) use the gap \(l|i-n|\),
\(\sqrt{\log(6l)}\le1.06\sqrt L\) and two harmonic sums bounded
by \(2L\). For \(k=i+3>2l\) use the gap \(3k^2/4\) and integrate
\(\sqrt{\log(3x)}/x^2\) from \(2l\) to infinity. The integral is
at most \((\sqrt{\log(6l)}+1/(2\sqrt{\log(6l)}))/(2l)\)
by integration by parts. This tail contributes at most \(4\sqrt L/l\).

For complex \(V\) with \(\|V\|_2\le 7.2R_0,\ R_0=1/200\),
the complementary eigenvalue equations are invertible for
\(|\tau|\le l/10\). Divide each row and column by the square root
of its absolute gap at \(\tau=0\). The diagonal part has inverse
norm at most \(1/0.95\). The perturbation has norm at most
\(S\|V\|_2\), and the off-diagonal column coupling to \(n\) has
squared norm at most \(K_n' S\|V\|_2^2\). This follows directly
by Cauchy–Schwarz, including for infinite sequences. Eliminating the
complement gives the scalar equation \(\tau=D_{nn}+\text{correction}\)
where \(D_{nn}=\langle V e_n^2\rangle\) and
\[
 |\text{correction}|\le
 K_n'S\|V\|_2^2/(0.95-S\|V\|_2).
\]
The right side of the equation has modulus at most
\(34\sqrt L R_0<l/10\). Rouché's theorem gives one simple root
depending holomorphically on the input. In particular
\(|\delta^+|\le0.003R_0\).

For real bounded potentials this is the eigenvalue of index \(n\).
The reference modes form a complete basis by polynomial density with
Jacobi weight. The complementary inverse acts on the form domain
by the gap scaling, whose high-degree weights grow quadratically.
The reconstructed eigenvector solves the weak equation, hence the
operator equation for a bounded perturbation. Conversely any eigenvalue
in the disk satisfies this elimination, since a zero \(n\)-coefficient
would give a zero vector. Continuous variation along \(vV,\ 0\le v\le1\),
or the min–max principle, preserves the index since the boundary of
the disk stays free of spectrum. We only require this identification
at smooth real solutions, where the potential is bounded. The mode
index equals the interior zero count by the
[nodal argument](HIGH_ORDERS.md#length-from-the-oscillation-mode).


## 3. A holomorphic ball with an explicit radius

Use the complex ball \(|s|^2+|Z|^2<R_0^2\). The iteration acts
on \(F,U,g,\delta,\kappa\) in the open unit ball for the maximum of
the following normalized norms. Each entry in the second column is
multiplied by \(R_0\) to obtain the denominator.

| Quantity | Bound divided by \(R_0\) |
|---|---:|
| \(\|F\|_2,\quad\|F_\theta\|_2/l\) | 1.2 |
| \(\|F\|_\infty/\sqrt l\) | 2 |
| \(\|U\|_2,\quad\|U\|_\infty/\sqrt l\) | 3.2, 1.5 |
| \(\|\sqrt d\,U_\theta\|_\infty\) | 5.5 |
| \(\|v\|_2,\quad\|j\|_2\) | 3.6, 4 |
| \(\|g\|_\infty,\quad\|g/\sqrt d\|_2\) | 1.02, 0.73 |
| \(|\delta|,\quad|\kappa|\) | 0.003, 0.01 |

Use weak interior derivatives and essential suprema. These intersection
spaces are complete, as can be seen by testing the derivative relations
on compact interior intervals. Products and exponentials here are
holomorphic on the ball. In particular
\(\|gU_\theta\|_2\le\|g/\sqrt d\|_2\|\sqrt d\,U_\theta\|_\infty\).
We give the bounds explicitly to specify the scope of the arithmetic
check. All decimal inequalities can be read with exact rational constants.

**Phase.** The arguments \(by\) of the exponentials have absolute
value below 0.00007 since \(b\le10/(3l^2)\).
Thus \(|E(y)|\le1.0001|y|\) and \(|R(y)|\le1.0001|y|^2/2\).
Both \(|h|,|1/h|\) are below 1.0001. We get
\(\|a\|_2\le1.21R_0\). For the two-ended inverse in step 1, the
two-sided integral and energy bounds of
[the finite calculation, §5](FINITE_EVEN.md#5-controlling-the-final-diagonal)
apply with \(t=1\) and the projected right hand side in place of
\(ta\). For complex inputs apply the energy inequality to real and
imaginary parts. They give output norms bounded by
\(\sqrt{2/3}\) and \(1/\sqrt3\) times
\((1.21+1.02^2 R_0)R_0\). These fit strictly inside the two bounds
on \(g\). The linear contraction
\(\|\mathcal T/2-I/6\|_{2\to2}\le1/6\) gives
\(\|V\|_2\le(35/6)\|a\|_2+(35/4)\|g^2\|_2\le7.2R_0\).
This gives the strict eigenvalue bound of §2.
The normalized exponential for \(t\) is well-defined since its
unnormalized change relative to its value at any point is bounded
by \(\exp(\pi\|g\|_\infty)-1<1\). From \(\langle t\rangle=1\)
and \(t_\theta=tg\) we have
\[
 \|t\|_\infty\le(1-\pi\|g\|_\infty)^{-1}<1.02,\qquad
 \|t-1\|_2\le\|tg\|_2/\sqrt2\le0.74 R_0
\]
by the degree-one Legendre gap.

**Sources.** In units of \(R_0^2\) use the constants
\[
 N_1=\tfrac{1.0001}2[(2/3)1.2^2+1.334(3.6)^2],\qquad
 N_2=\tfrac{1.0001}2[(2/3)1.2\cdot 2+1.334\cdot3.6\cdot7.5].
\]
Then
\[
 \|N\|_1\le N_1 R_0^2,\quad
 \|N\|_2\le N_2\sqrt l R_0^2,\quad
 \|D\|_1\le21 R_0^2,\quad
 \|D\|_2\le34\sqrt l R_0^2,\quad
 \|J\|_2\le3.2l R_0^2 .
\]
For the bound on \(J\) restrict the \(\delta\) denominator
in the table to \(34.1\sqrt L/l^2\) times \(R_0\), which is smaller
than \(0.003R_0\) and strictly encloses all updates. For the term
\(N/h\) use \(N_2/\sqrt l\le N_2/14\) in units \(l R_0^2\).
Use \(\|v\|_\infty,\|j\|_\infty\le(7.5,9.01)\sqrt l R_0\),
respectively, in the two bounds on the source \(D\).

**Legendre inverses.** The squared \(L^1\) to \(L^2\) and
\(L^2\) to sup norms of \(D_2^{-1}\) are bounded by
\(\sum_{i\ge2}(2i+1)/(\mu_i-2)^2<0.75^2\),
where \(\mu_i=i(i+1)\). Sum through 5 then use \(3/i^3\).
Also \(\|\sqrt d\,\partial_\theta D_2^{-1}D\|_\infty
\le 2\|U_\perp^+\|_1+3.5\|D\|_1\) by integration of the
zero-mean flux. The factor 3.5 accounts for removing the constant
and linear parts, the latter of \(L^1\) operator norm \(3/2\).
Thus \(U_\perp^+\) has \(L^2\), scaled sup and flux norms bounded
by \(16,26,106\) times \(R_0^2\), respectively.

From \(L^2\) into \(L^2\), scaled sup and \(l^{-1}\)-scaled
\(\theta\) derivative in \(L^2\), the bounds on \(R_l\) are
\(0.5/l,1.3/l,0.51/l\). The first and third follow from the
two nearest gaps, the second from
\(\sum_{i\ne l}(2i+1)/(\lambda-\mu_i)^2\le\pi^2/(3(2l+1))\).
In the first input to \(R_l\) use the partial fraction identity
\[
 R_l D_2^{-1}D=
 \frac{(I-\Pi_l)D_2^{-1}D+R_l D}{\lambda-2},
\]
where \(\Pi_l\) projects onto \(\eta\). For the sup estimate the
omitted degree in \(D_2^{-1}D\) can be bounded separately by
\(\sqrt{2l+1}\|D\|_2/(\lambda-2)\).
The coefficient \(\alpha/(b h(\lambda-2))\) has modulus below
0.401. The resulting \(F_\perp^+\) bounds in the three norms are
\(9,16,5\) times \(R_0^2\). In the derivative estimate one may
use \(\|\partial_\theta D_2^{-1}D\|_2\le2\|D\|_2\).

**Low coefficients.** Since \(\|w-1\|_2<0.29\) and
\(|\langle w\eta\rangle|\le3/(l^2\sqrt{2l+1})\) by
[the Legendre coefficients](EFFECTIVE_EVEN.md#2-the-length-shift-is-strictly-quadratic),
step 3 gives \(|c^+|\le5R_0^2\). The linear factors for the two
coefficients in step 4 belong to the disk of radius 0.01 about 2.5
and have modulus at most 2.501, since
\(|\lambda-2h|\le\lambda-2+2|\delta|\le\lambda\). The projected source in that step
has norm at most \(0.05R_0^2\) after multiplication by \(b/\alpha\).
Consequently \(\|U^+-(b/\alpha)(\lambda-2h)sp\|_2\le29R_0^2\).
These estimates give strict bounds in every row for \(F,U,v,j\),
using orthogonality of \(p,\eta\) on linear terms.

At a fixed point \(|\langle t E(F)\rangle|\le6R_0^2\)
by the \(c^+\) estimate and \(\|t-1\|_2\).
As specified in step 5, evaluate the last row of (1) using the **new**
\(F^+\) in the mean \(\langle t E(F^+)\rangle\) and the old
\(F,v,j\) in the remainders. This ensures the same bound on that mean
throughout the iteration. Since \(\mathcal B/b\le7.51\),
\[
                 |\kappa^+/b|\le70 R_0^2 .
\]
In particular the \(\kappa\) row holds with strict slack. The
[arithmetic script](verify_phase_chart.py) checks the bounds using
\(l\ge200,\ \log(600)<6.4\) and monotonicity of the ratios involving
positive powers of \(L\) divided by powers of \(l\).

### Existence, uniqueness and analytic dependence

For clarity, the holomorphic self-map argument only needs the uniform
strict inclusion just proved. On the open complex unit ball define
the infinitesimal norm at \(x\) of \(v\) by taking the supremum of
\(|Df(x)v|\) over all holomorphic maps to the unit disk. It is
between \(\|v\|\) and \(\|v\|/(1-\|x\|)\) by linear functionals and
Cauchy's inequality. On each closed concentric ball of radius
less than one the ambient path distance is complete, since there
it is equivalent to norm distance by integrating on segments.
If the iteration map \(T\) has image in a concentric ball of radius
\(q<1\), then for some fixed \(\epsilon>0\) the map
\(z\mapsto T(z)+\epsilon(T(z)-T(x))\) still takes the ball into
itself. At \(z=x\) its derivative is \((1+\epsilon)DT(x)\).
Composing with the disk maps gives contraction in path distance
by \(1/(1+\epsilon)\). Restrict this distance to the closed ball of
radius \(q\). Iteration from zero thus gives the unique
fixed point, holomorphic in \((s,Z)\) by locally uniform convergence.
Complex conjugation gives reality on real inputs. In particular
\[
 \Gamma(s,Z)=\log(K/K_n)/b^2=\kappa/b,\qquad
            |\Gamma|\le70R_0^2                                  \tag{2}
\]
on the complex ball, with \(K=K_n\exp(b\kappa)\).

## 4. Why this chart describes genuine solutions

Near the homogeneous resonance take the additional sheet of the
[local classification](BIFURCATION.md). Its two first variations of
\(F\) span a tilt and a nonzero Legendre coefficient at \(l\), up
to constants. Indeed a transverse variation has third derivative
proportional to \(P_l'''\), and the log flux linearization eliminates
degree two. The coordinate change does not contribute at first
order to a constant profile. Thus \(s,Z\) are local coordinates on
the sheet. Its auxiliary data satisfy the iteration and tend to zero,
including the flux and scaled derivative norms. They coincide with
the unique fixed points on an open parameter neighborhood.

The omitted flux equations are analytic residuals, as tested against
smooth interior test functions of \(X\). So is the additional identity
\[
 (U_X/t)_X=-b\,(U_X^2-3U_XF_X+3F_X^2)/t .                        \tag{3}
\]
All expressions are defined as distributions in the interior,
where the first derivatives are locally square integrable. For
complex data, \(t\) and its reciprocal are bounded by the
exponential construction. The residuals vanish on the open
neighborhood, so they vanish on the connected ball by analyticity.

Here are the endpoint details. At a fixed point the phase projection
removes zero, by the \(c^+\) equation. Its primitive formula and
bounded right side give \(g=O(\sin\theta)\) at either end. For real
inputs \(t>0\). Integrating \(dx/dX=t\) from \(-1\) gives a bijection
to the fixed interval with \(Q=Hdt^2\). The Riccati equation gives
\(Q_{xx}=2H(a-1)=6G-2\) and both zeros are simple. The reconstructed
fluxes have bounded derivatives in \(x\) by the unprojected equations.
Nonzero endpoint limits of the fluxes would give logarithmic
divergences in \(F\) or \(U\). Thus both functions have bounded
derivatives, extend continuously, and are \(C^1\) by dividing the
integrated continuous sources by the simple zeros of \(Q\).
Repeated differentiation then gives smoothness up to both ends.
Equation (3), the fluxes and the mean identity are the sufficient
system in [the earlier reduction](HIGH_ORDERS.md#1-notation-and-the-reduced-equations).
They reconstruct solutions with positive \(G,P,K\). These same
integral formulas give continuous dependence in every fixed smooth
norm, starting with the sup norms and \(Q_{xx}=6G-2\). The inverse
coordinates are continuous by their definition.

For non-affine profiles the regular mode \(G'''/G\) now gives the
eigenvalue of §2 and has index \(n\). At affine profiles the
eigenfunction given by §2 yields the regular affine resonance.
For example, the regular endpoint mode is selected because the
second local solution grows as distance to the axis to power \(-3\)
before the Liouville transform and is not square integrable after
transformation. The regular solution follows from the integral
equation for the mode, and reduction of order gives that second
solution. In particular the only affine point of this chart with
\(K\ge K_n\) is the seed by strict decrease of the resonant
value away from zero tilt.

### Global coverage above the threshold

Conversely, for **any** regular profile of this order with \(K\ge K_n\),
[confinement](ODD_RIGIDITY.md) gives
\[
 \sqrt{s^2+Z^2}\le1.6\sigma,\qquad \sigma\le10l^{-5/2},\qquad
                \sqrt{s^2+Z^2}<r_*=0.000029 .
\]
It gives every required \(F,U\) row in §3 since
\(12\sqrt l\,\sigma\le120/l^2\), with the other sup norm bounded
even more strongly. The \(v,j\) bounds follow by the triangle
inequality and \(0\le\kappa\le7.5 b\sigma^2\).
For clarity, (8) of the [effective argument](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
uses only the bounds on \(t,a\) after the length estimate. Here
\(|\delta|\le1.08\sigma,\ t\in[0.99,1.01],\
\|a\|_{2,X}\le5\sigma\) by the same change of measure and (2)
of the confinement proof. Apply the two-sided estimates of
[the finite argument](FINITE_EVEN.md#5-controlling-the-final-diagonal)
to \(t_\theta\) with source \(ta\) to obtain
\(\|g\|_\infty,\|g/\sqrt d\|_2\le6\sigma\).
The actual shift satisfies
\(|E_n\delta/h|<l/10\), so §2 already identifies it with the
update, giving the stronger input restriction on \(\delta\).
All auxiliary data therefore lie inside the fixed point ball.
Uniqueness captures the profile. This step includes potential
competitors on other components.

## 5. Uniform strict concavity on the captured disk

We first prove \(D^2\Gamma(0)[v,v]<-6.56\) for every real unit
direction \(v\) of the parameter plane. In this section subscripts
1 and 2 on functions denote Taylor coefficients, without factorials,
on a line in that direction. Write its components as \(s_1,Z_1\).
By the iteration and (2),
\[
 F_1=c_1+s_1p+Z_1\eta,\quad
 U_1=(b/\alpha)[\lambda c_1+(\lambda-2)s_1p],\quad
 |c_1|\le5R_0,\quad
 \|F_2\|_2\le14 .
\]
In particular \(\|F_1\|_2\le1.001,\ \|F_1\|_\infty\le1.56\sqrt l\)
and \(\|(F_1)_\theta\|_2\le1.003l\).
From \(a=(1-b)E(F)-\delta+\delta a\) and the input bounds,
\[
 \|a_2\|_2\le 14+b\|F_1\|_\infty\|F_1\|_2/2
       +0.003/R_0+0.003\cdot1.21 <15 .
\]
Thus \(\|V_2\|_2<97\). The quadratic term of the eigenvalue
correction in §2 uses just the unperturbed complementary inverse,
giving
\[
 |\tau_1|\le34\sqrt L,\qquad
 |\tau_2|\le4.5\sqrt L(97+7.2^2 S),\quad
 |\delta_2|\le|\tau_2|/l^2+|\tau_1|^2/l^4<0.043 .
\]

### Mean shift in the original volume coordinate

We need an upper bound on the second coefficient of
\(T=\langle t E(F)\rangle\), without assuming the sign of the
angular gain. In the original \(x\) coordinate write \(A=1-x^2\),
\(w_x^*=4\sqrt A/\pi,\ H_*=w_x^*-1,\ H_l=\langle H_*\eta\rangle_x\),
where \(\eta\) is now evaluated at \(x\). The arcsine Jensen
bound gives
\[
 T\le\delta/(1-b)-\langle H_*F\rangle_x
                   -b\langle H_*R(F)\rangle_x .
\]
Use
\(\widetilde H=\lambda(\lambda-\mathcal D_x)^{-1}(H_*-H_l\eta)\)
with the resonant coefficient set to zero. The
[projected Jensen estimate](ODD_RIGIDITY.md) gives
\(\|\widetilde H\|_\infty\le1.18,\
\langle A\widetilde H_x^2\rangle_x\le2\)
and \(\langle\widetilde H U\rangle_x\ge0\).
These three facts only use the Legendre coefficients and concavity
of \(U\) in \(x\) from (3). In particular the energy estimate
without the weight \(1/(1+e)\) follows by bounding the part
through \(l/2\) by \(1.34^2\cdot16/(3\pi^2)\) and the other part
by \(122/l\), excluding \(l\) as in
[the inverse estimate](EFFECTIVE_EVEN.md#2-the-length-shift-is-strictly-quadratic).

Testing the first log flux in \(x\) now gives
\[
 \langle H_*F\rangle_x
 = H_l\langle\eta F\rangle_x+
 \frac{\langle\widetilde H(\alpha U+b N)
       +\widetilde H_x(Q-bA) F_x\rangle_x}{b\lambda}.
\]
The dropped nonnegative \(U\) term and the Jensen inequality are
equalities at the origin. When comparing quadratic coefficients one
can average the inequalities at opposite parameters and take the
limit. In the integrals one can pull back to \(X\), where
\(A(x(X))/d\) is analytic in the parameters in the sup norm by
integrating \(t\) from each end. For the test derivative, \(H_*\)
is smooth in the interior and \(\widetilde H_x\) is continuous up
to the ends by integrating its Legendre equation. Thus the
quadratic term of the derivative product needs only the first
variations of \(Q-bA\) and \(F\). No linear error is discarded.

The change from \(Z\) to \(\langle\eta F\rangle_x\) costs at
second order at most \(3.26l\). Indeed
\(\|t_1\|_\infty\le\pi\cdot1.02\) from the zero mean and derivative
in \(\theta\), and \(|x_1|\le\|t_1\|_\infty d\) by integrating from
the nearer end. The coefficient is the mean of
\((\eta' x_1+\eta t_1)F_1\), bounded using
\(\|\sqrt d\eta'\|_2=\sqrt\lambda\). Its product with
\(|H_l|\le3/(l^2\sqrt{2l+1})\) is below 0.0025.
At first order \(F_1\) is the same in either coordinate.
The Dirichlet formula for \((Q-bA)''_1=6mb F_1\)
gives \(\|(Q-bA)_1/A\|_\infty\le 3mb\|F_1\|_\infty\)
and, more usefully, \(6mb\|F_1\|_2/\sqrt3\) by the kernel
squared mean \(1/3\). Using the centered kernel and
\(|c_1|\le5R_0\) improves this to
\(6mb(|c_1|/2+1/\sqrt{12})\le1.001 b\).
Consequently the derivative term costs at most \(1.45/l\).
All told,
\[
 T_2\le 0.043/(1-b)+0.0025+1.45/l+b+1.18 N_1/\lambda <0.055 .
\]
Here \(N_1\) denotes the source bound from §3. The \(b\) term bounds \(b|\langle H_*F_1^2/2\rangle_x|\).

The subtracted entropy term of \(\Gamma\) from (1) has quadratic
coefficient
\[
 \tfrac32\|F_1\|_2^2+\|v_1\|_2^2+\tfrac12\|j_1\|_2^2
 \ge 1.5+0.499^2+1.98^2/2 .
\]
Indeed on \(p\) use \(2.49<b(\lambda-2)/\alpha<2.501\) and on
\(\eta\) the \(U\) coefficient vanishes. The constant contributions
are nonnegative. Since \(\mathcal B/b\le7.51\),
\(\Gamma_2<-3.28\), as required.

### Extending the Hessian bound

For real unit vectors \(u,v\) apply Cauchy's inequality to
\(\Gamma(\xi u+\zeta v)\) on radii \(R_0/3,2R_0/3\) by taking
limits from below. Sum the mixed coefficients with \(\zeta\)
degree two and positive \(\xi\) degree. For \(r\le r_*\), (2) yields
\[
 |D^2\Gamma(ru)[v,v]-D^2\Gamma(0)[v,v]|
 \le 13.5\cdot70\,r/(R_0-3r)<5.6 .
\]
Thus throughout the real disk of radius \(r_*\) we can use the
strict bound \(D^2\Gamma<-0.95 I\).

## 6. Global maximum and topology

On the boundary of this disk \(K<K_n\) by §4. At zero
\(\Gamma=0\) and \(\partial_Z\Gamma=(\mathcal B/b)C_l>0\)
by the [odd first variation](ODD_RIGIDITY.md).
Reflection sends \((s,Z)\) to \((-s,Z)\), since \(l\) is even.
The unique maximum is therefore at an interior point
\((0,Z_*)\) with \(Z_*>0\). Every profile at or above \(K_n\)
lies inside the disk. This proves global uniqueness and excludes
additional critical points at these levels.

Every ray from the maximum meets each lower level through
\(K_n\) once, transversely. This gives the stated disk and circles.
The only possible affine point is the seed and the punctured disk
after deleting this boundary point is connected. The sign near
the seed along \(Z>0,\ s=0\) is negative by \(P_l'''(-1)<0\),
hence is negative everywhere on that non-affine part. The reflection
description follows from the two intersections with the fixed line.

## 7. Computing the maximum to arbitrary accuracy

On the symmetry line define \(y=\sqrt{2l+1}\,Z\). Then
\[
 \boxed{ M_n=K_n\exp\left(b^2\max_{0\le y\le r_*\sqrt{2l+1}}
            \sum_{i\ge1}\gamma_i y^i\right),\qquad
 \sum_{i\ge1}\gamma_i y^i=\Gamma(0,y/\sqrt{2l+1}). }
\]
The coefficients are rational. The [implementation](odd_maximum.py)
takes an odd order and a truncation degree. Its function **enclose**
returns rational lower and upper bounds for \(\log(M_n/K_n)\).
Only the final display uses Arb.

### Polynomial recursion

Use subscripts for coefficients of \(y\). At zero \(t=1\),
\(h=1\), and \(F,U,\delta,\kappa,\tau\) vanish. Define
\(L_g=t_X/t\), so \(g=\sqrt d\,L_g\). Reflection gives even
functions of \(X\) except for \(L_g\), which is odd. The following
induction proves polynomiality at the same time as it computes the
coefficients. For any zero-constant series \(z\),
\[
 R(z)_r=\frac1r\sum_{i=1}^{r-1}i z_i E(z)_{r-i},\qquad
 E(z)_r=z_r+bR(z)_r .
\]
This follows by differentiating the exponential. Accordingly the
sources \(N_r,B_r\) are known from earlier stages.

* In the second row of (1) the nonconstant part of \(U_r\) is found
  by inversion of \(\mathcal D-2\), since \(gU_\theta=dL_g U_X\).
  The third row then gives the nonconstant part \(F_r^\perp\) of
  \(F_r\). Invert \(\lambda-\mathcal D\) away from degree \(l\).
  Add \(P_l\) at \(r=1\), and zero at higher orders, by the choice of
  \(y\). The resonant right hand side is checked to vanish exactly.
* Set
  \[
   a_r^*=(1-b)(F_r^\perp+bR(F)_r)+\sum_{i=1}^{r-1}\delta_i a_{r-i}.
  \]
  With \(c_r=\langle F_r\rangle\), we have
  \(a_r=a_r^*-C\), where \(C=\delta_r-(1-b)c_r\).
  Determine the odd polynomial \(L_{g,r}\) and \(C\) by
  \[
   d\,\partial_X L_{g,r}-3X L_{g,r}
             =a_r^*-[dL_g^2]_r-C .
  \]
  Match descending even powers until just the constant remains.
  Its residual fixes \(C\), equivalently the compatibility condition.
* Divide the eigenfunction by \(\sin^{7/2}\theta\) and normalize the
  resulting \(W\) to have fixed projection \(W_0=P_l'''\) in weight
  \(d^3\). Here \(W\) denotes the normalized Jacobi eigenfunction.
  Since \(V=35(-a/6-XL_g/2+dL_g^2/4)\), solve
  \[
  (d\partial_X^2-8X\partial_X+n(n+7))W_r=
     V_r W_0+\sum_{i=1}^{r-1}(V_i-\tau_i)W_{r-i}-\tau_r W_0 .
  \]
  The resonant projection determines \(\tau_r\). The equation
  \((E_n+\tau)\delta=\tau\) gives \(\delta_r\), hence \(c_r\).
  These polynomial inverses are triangular in descending monomials.
  The diagonal vanishes at precisely the indicated degree whenever
  the kernel is retained. Subtracting its projection fixes the normalization.
* Recover the mean of \(U_r\) from the third row of (1), integrate
  \(t_X=L_g t\) with fixed mean, and use the last row for
  \(\kappa_r=b\gamma_r\). The remaining constant equation of the
  second row is also checked exactly.

At each step these are the coefficients of the unique analytic
solution by §§2–4. The code independently checks the first coefficient
against \((\mathcal B/b)C_l/\sqrt{2l+1}\) using the closed Legendre
moment formula.

### Certified truncation

Take \(d_0=\lfloor10^{10}\sqrt{2l+1}\rfloor/10^{10}\).
The interval \([0,r_*d_0]\) still contains the maximizer by §4.
For a truncation \(P_D\), evaluate at any \(y\) in that interval,
putting \(q=y/(R_0d_0)\) and \(B_0=70R_0^2\). By (2) the
value and derivative errors are at most
\[
 e_0=B_0q^{D+1}/(1-q),\qquad
 e_1=\frac{B_0}{R_0d_0}\frac{q^D(D+1-Dq)}{(1-q)^2}.
\]
By §5 the second derivative is bounded above by
\(-0.95/(2l+1)\). Maximizing the upper tangent quadratic gives
\[
 P_D(y)-e_0\le\frac{\log(M_n/K_n)}{b^2}
 \le P_D(y)+e_0+\frac{2l+1}{1.9}\big(|P_D'(y)|+e_1\big)^2 .
\]
The code selects \(y\) by bisection using \(P_D'\). The bound holds
even if some sign tests would differ for the infinite series.
As \(D\) increases, the first and second derivatives converge
uniformly on this interval. Thus eventually the polynomial has
strictly decreasing derivative with a unique interior zero, and the
increasing number of bisections forces the enclosure width to zero.
This is an exact computable specification of the threshold. It
need not terminate a comparison against an arbitrary real input
if that input is exactly the threshold.

## 8. A uniform two-sided bound with no polynomial recursion

For every odd \(n\ge197\), the following rational comparisons
already confine the threshold to a short window.
\[
             \boxed{165<l^9\log(M_n/K_n)<225.}
\]
Use the symmetric direction \((0,Z)\) of §5, taking coefficients
in \(Z\), and set \(A_1=\Gamma_Z(0)\). We have
\[
 3.31<bl^2<10/3,\quad 7.49<\mathcal B/b<7.51,\quad
 4.4<C_l l^{5/2}<4.55,\quad A_1=(\mathcal B/b)C_l .
\]
For the lower bound on \(C_l\), in [the moment formula](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family)
use \(a_i^2\ge1/(3.16i)\) for \(i\ge100\) by the recurrence
and monotonic increase of \(ia_i^2\), and
\(a_{3l/2}^2\le1/(3.14\cdot3l/2)\). The rational prefactor
is at least \(4.3/l^2\).

The entropy coefficient in §5 lies between 15 and 15.001 here.
In fact \(F_1=C_l+\eta\), \(U_1=b\lambda C_l/\alpha\),
\(\kappa_1=\mathcal B C_l\) and \(C_l<0.000009\).
The upper bound on \(T_2\) there gives \(\Gamma_2<-14.58\).
To bound the other side, evaluate the compatibility and mean
identities directly in \(X\).
\[
 T_2=\frac{\delta_2+\langle wg_1^2\rangle}{1-b}
     -\langle(w-1)F_{\perp,2}\rangle+
     \langle t_1 F_1\rangle-b\langle(w-1)F_1^2/2\rangle .
\]
The \(g_1^2\) term is nonnegative and the \(t_1\) term costs
at most \(1.02/l\) by projection onto \(\eta\) and
\(\|(t_1)_\theta\|_2\le1.02\). In the remaining projection write
\[
 \langle(w-1)F_{\perp,2}\rangle
  =\frac{\alpha}{b\lambda}\langle\widetilde H U_{\perp,2}\rangle+
       \frac1{\lambda}\langle\widetilde H J_2\rangle
\]
using the test of §5 in variable \(X\). The term of \(J_2\)
in \(\delta_1 F_1\) vanishes in this pairing. The absolute
contribution is at most
\(1.18(N_1+1.02\cdot1.003l)/\lambda<0.0064\), with the §3 source bound.

In computing \(U_{\perp,2}\), the only term in \(D\) at second
order away from degrees \(0,l\) is \(-(10+8b)\eta^2\) projected
onto these complementary degrees. Indeed \(U_1\) is constant and
\(3m+9(\alpha+\beta)/2=10+8b\). The Legendre coefficients of
\(w-1\) are all nonpositive and sum to \(-1\), with coefficient
\(-5/8\) at degree two. On replacing \(w-1\) by \(\widetilde H\)
the absolute sum of the differences is below \(0.18\) as in the
[projected estimate](ODD_RIGIDITY.md#lower-bound-with-the-resonant-term-retained).
The exact degree-two multiplier is \(\lambda/(\lambda-6)\).
Using \(\langle P_2\eta^2\rangle=\lambda/(4\lambda-3)\)
by the three-term Legendre recurrence and
\(|\langle P_i\eta^2\rangle|\le1\), we obtain
\[
 \frac{\alpha}{b\lambda}|\langle\widetilde H U_{\perp,2}\rangle|
 \le .401\cdot10.001\left(\frac{(5/8)1.001\cdot.251}{4}
                 +\frac{3/8+.18}{18}\right)<.282 .
\]
Here 4 and 18 are the first two even denominators in \(D_2^{-1}\).
Together with \(|\delta_2|<.043\), these estimates give
\(T_2>-.34\) and \(\Gamma_2>-17.56\).

For \(0\le Z\le r_*\), the absolute Taylor remainder beyond degree
two is at most \(70 Z^3/(R_0-Z)<.42Z^2\) for \(Z>0\) by (2).
Since the maximum is positive, \(Z_*< A_1/(14.58-.42)
<2.42l^{-5/2}\). On this shorter interval the remainder bound
improves to \(.062Z^2\). For an upper bound maximize
\(A_1 Z-(14.58-.062)Z^2\). For a lower bound use
\(Z=A_1/36\), which lies in the disk, in \(A_1 Z-18Z^2\).
Multiplication by \(b^2 l^9\) gives the claimed inequalities,
with [exact constant checks](verify_phase_chart.py).
