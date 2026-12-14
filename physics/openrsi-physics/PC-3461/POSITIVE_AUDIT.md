# Positive Λ · Signed Kerr angles and the global spacetime isometries

The [positive classification](POSITIVE.md) uses an ordered pair of
primitive axis circles. This note converts the label of a quotient in
the actual Kerr angles to those circles. It also determines every global
isometry of the unextended near-horizon chart, including at a triple
root. The [isometry table](POSITIVE_ISOMETRIES.md) holds unchanged. In
particular a sign change of an individual spin on a fixed quotient can
matter.

Use \(G=1+sx\), \(t=c/m\) and the angular frame of the
[normalized metric](POSITIVE_ISOMETRIES.md#normalization-and-smooth-filling).
Fix the Einstein constant \(\Lambda>0\). On a section \(S\), write
\(e=e_1\) for the angular Killing field, \(R_u\) for its complete flow
at time \(u\), and
\[
 h=-d\log G+\gamma(e,\cdot)/G.
\]
Write \(p\) for the order of the fundamental group. All statements
about labels assume \(p>1\).

## 1. Converting a signed Kerr action

Order the actual spins of [the Kerr limit](POSITIVE.md#direct-metric-comparison)
by \(|a_1|\ge |a_2|\) and put \(\varepsilon_i=\operatorname{sgn}a_i\).
A quotient in the original Kerr angle order translates
\((\varphi_1,\varphi_2)\) by \(2\pi(1,Q)/p\), where \(Q\) here denotes
a unit modulo \(p\). If the spins are interchanged in putting them
in order, first replace \(Q\) by \(Q^{-1}\).

**Two nonzero spins.** The normalized label is
\[
                 q=-\varepsilon_1\varepsilon_2 Q^{-1}\pmod p .
\]
Indeed \(x=1-2\sin^2\theta\), so the left collapsing direction is the
second Kerr angle and the right collapsing direction is the first.
The two primitive generators have length-normalizing factors \(L_\pm>0\)
in
\[
 v_\pm=L_\pm(-\omega_\pm e+e_2),\qquad
 L_\pm=\frac{2\sqrt{P(\pm1)}}{|A'(\pm1)|},\qquad A=|dx|_\gamma^2 .
\]
Since \(\Delta\omega=\omega_+-\omega_->0\),
\[
 e=\frac{1}{\Delta\omega}
       \left(\frac{v_-}{L_-}-\frac{v_+}{L_+}\right).
\]
The Kerr components of this field have signs \(\varepsilon_i\), since
the unnormalized components are
\(2\sqrt R\,a_i(1+\Lambda a_i^2/4)/(R+a_i^2)^2\) and the warp
rescaling multiplies both by the same positive number.
The primitive periods on the sphere therefore give exactly
\(v_-=\varepsilon_2\partial_{\varphi_2}\) and
\(v_+=-\varepsilon_1\partial_{\varphi_1}\).
The generator in that basis is \((\varepsilon_2 Q,-\varepsilon_1)\)
in units of \(2\pi/p\), proving the formula.

**Single rotation.** Here \(a_2=0\) and the adapted generator \(v_+\)
is a positive multiple of \(e\). Consequently
\(v_+=\varepsilon_1\partial_{\varphi_1}\) and
\(v_-=\pm\partial_{\varphi_2}\). The resulting class is
\(\{Q^{-1},-Q^{-1}\}\). This uses neither a twist sign at zero nor a
choice of sign by continuity from a two-spin metric.

Thus at fixed \(Q\), reversing one nonzero spin while the other is
nonzero has the following implications.

* For unequal magnitudes the two quotient fields are isometric exactly
  when \(p=2\).
* For equal magnitudes they are isometric exactly when \(p=2\) or
  \(Q^2\equiv-1\bmod p\).

Indeed the reversal changes \(q\) to \(-q\). For unequal magnitudes
only equality is allowed. For equal magnitudes inversion of the
label is allowed as well. For example, at \(p=5,\ Q=2\), changing
one sign preserves the class for equal spins and changes it for
unequal nonzero spins. On the sphere all such sign choices give the
same fields up to isometry.

## 2. The group on a fixed lens section

Let \(\mathcal A=\operatorname{Isom}(S,\gamma,h)\).
The [global section comparison](POSITIVE_ISOMETRIES.md#global-identifications)
gives the following groups, with \(C\) the order-\(p\) deck subgroup
and \(T^2\) the phase torus of the spherical cover. For \(p=1\)
take \(C\) trivial.

* For \(s>0\) and two nonzero spins, \(\mathcal A=T^2/C\).
* For single rotation, \(\mathcal A=T^2/C\) when \(p>2\).
  For \(p=1,2\) adjoin the involution negating the left angle,
  giving a semidirect product by a group of order two.
* At \(s=0\) use the complex coordinates \((z_1,\overline z_2)\).
  If \(p=1\) or \(q=-1\bmod p\), then \(\mathcal A=U(2)/C\).
  Otherwise start with \(T^2/C\), adjoining the unitary swap
  exactly if \(q^2=1\bmod p\), again as a semidirect product.

To check exhaustion, a lifted section isometry must normalize \(C\).
For single rotation the extra involution normalizes \(C\) exactly if
\(2q=0\bmod p\). For a homogeneous section the generator in unitary
coordinates has eigenvalues \((\zeta,\zeta^{-q})\). Coincidence of
these eigenvalues makes \(C\) central. Otherwise a normalizer must
permute the two eigenlines, and the swap normalizes \(C\) exactly
under the stated congruence. Dividing by deck transformations removes
precisely the ambiguity in the lift.

Every member of \(\mathcal A\) fixes \(G\) and pushes \(e\) to
itself. This follows from the intrinsic norm identity for \(h\) and
the formula for \(e\) above. In particular \(R_u\) is central in
\(\mathcal A\). Let \(J\) negate **both** phase angles. It descends
on every quotient and is an isometry of \(\gamma\) preserving \(G\)
and sending \(e\) to \(-e\). All isometries of \(\gamma\) preserving
\(G\) and sending \(e\) to \(-e\) are precisely \(J\mathcal A\).

## 3. All global maps of the unextended chart

Take the entire chart \(B\times S\) with \(B=\mathbb R^2\) in
coordinates \(v,r\). Using \(r\) in place of the Gaussian null
radius \(G r\) is a global change since \(G>0\). Put
\[
 b_t=2\,dv\,dr-t r^2\,dv^2,\qquad \alpha=r\,dv .
\]
The metric evaluated on a tangent vector \((X,Y)\) is
\[
        G b_t(X,X)+\gamma(Y+\alpha(X)e,Y+\alpha(X)e).
\]
This formula also makes sense at the axes, including a zero of \(e\).
**Every global isometry** has the form
\[
       (z,y)\longmapsto\big(Fz,\ R_{\chi_F(z)}\Phi(y)\big),
       \qquad \Phi\in
       \begin{cases}\mathcal A&\epsilon=1,\\
                     J\mathcal A&\epsilon=-1.\end{cases}
\]
Here \(\epsilon=\det dF\), and \(\chi_F\) is fixed to vanish at
the origin. The complete list for \(a\ne0,\ b,d\in\mathbb R\) is

| Case | \(F(v,r)\) | \(\epsilon\) | \(\chi_F(v,r)\) |
|---|---|---:|---|
| \(t\ne0\) | \((av+b,r/a)\) | \(1\) | \(0\) |
| \(t=0\) | \((av+b,r/a+d)\) | \(1\) | \(-ad\,v\) |
| \(t=0\) | \((ar+b,v/a+d)\) | \(-1\) | \(-vr-ad\,r\) |

**Reduction to a base map.** The [curvature proof](LENS_SPACES.md#3-why-moving-the-horizon-gives-no-further-identifications)
identifies the vertical tangent bundle intrinsically. At single
rotation \(dh\ne0\) throughout the interior suffices by continuity.
It follows that the isometry and its inverse map leaves to leaves.
Write the map initially as \((Fz,\Phi_z(y))\), where each \(\Phi_z\)
is a diffeomorphism preserving \(\gamma\). The horizontal metric
identity forces \(G\circ\Phi_z\) to be a positive constant times
\(G\) on the leaf. Taking maxima forces the multiplier to equal
one, so \(F^*b_t=b_t\). As \(d\alpha=-dv\wedge dr\), the vertical
brackets of horizontal lifts give \((\Phi_z)_* e=\epsilon e\).
Evaluating the isometry on these lifts then gives the exact equation
\[
 d_z\Phi_z(y)(X)=\big(\epsilon\alpha-F^*\alpha\big)(X)
                     e_{\Phi_z(y)}.
\]
The one-form on the right is closed since \(F\) has area sign
\(\epsilon\). It has a primitive \(\chi_F\) on \(\mathbb R^2\).
Differentiation now shows that \(R_{-\chi_F(z)}\Phi_z\) is independent
of \(z\). Conversely substitution in the metric proves that all
the displayed maps are isometries. This argument permits even a
nonperiodic angular flow.

**Why the base list is exhaustive.** For \(t=0\) the coordinate
connection is flat with zero Christoffel symbols, so the isometries
are affine, and the linear part preserves or exchanges the two null
lines. This yields the last two rows. For \(t\ne0\) the null line
fields are spanned by
\(\partial_r\) and \(\partial_v+(tr^2/2)\partial_r\).
The first family comprises complete null geodesics with affine
parameter \(r\). In the second family the generator \(r=0\) is
complete with affine parameter \(v\). For any other affinely
parametrized member, the Killing integral
\(\dot r-tr^2\dot v=-\dot r\) is a nonzero constant and
\(v+2/(tr)\) is constant. Thus \(r\) tends to zero in finite affine
time at one end while \(v\) becomes unbounded. The curve has no
continuation in this chart.

An isometry must either preserve the two line fields everywhere
or exchange them everywhere by connectedness. Completeness rules out
exchange. It must also preserve \(r=0\). Therefore its first component
is \(f(v)\), and the mixed metric coefficient and zero generator
force the second component to be \(r/f'(v)\). The coefficient
of \(dv^2\) now changes by \(-2r f''/f'\), so \(f\) is affine.
The primitives in the table follow directly from
\(d\chi_F=\epsilon\alpha-F^*\alpha\).

In particular for \(t\ne0\) the group on this chart is the direct
product of the real affine group with \(\mathcal A\). The local
boost argument used to recover the leaf distribution does not need
those local symmetries to act globally on this chart.

## 4. Flat base at a triple root

At \(t=0\) lifts of translations in \(v,r\) have a nontrivial
commutator. Let \(V_b,D_d\) be the lifts in the second row with
\(\Phi=\mathrm{id}\) of the shifts by \(b\) in \(v\) and by \(d\)
in \(r\). Direct composition gives
\[
                    D_d V_b=R_{-bd}\, V_b D_d .
\]
No choices of a constant section isometry for each translation can
make the entire translation group commute upstairs. For \(s>0\)
at \(t=0\) the group \(\mathcal A\) is abelian, so corrections
cannot affect the commutator. For \(s=0\), the two \(L_\pm\) agree,
so \(R_u\) is a nonzero-speed scalar circle in unitary coordinates.
The determinant, taken modulo \(\det C\), is a character of
\(\mathcal A=N_{U(2)}(C)/C\) nontrivial on this circle. Every
commutator in \(\mathcal A\) has trivial character, so the correction
cannot cancel \(R_{-bd}\) for all \(b,d\).

For the canonical lifts the commutation condition on a specific lens
space is explicit. The ratio of absolute components of \(e\), left
over right, is
\[
 \xi=L_+/L_-=\sqrt{\frac{1+s}{1-s}}\frac{3-s}{3+s},\qquad
 (\log\xi)'=\frac{3+5s^2}{(1-s^2)(9-s^2)} .
\]
This follows by substituting \(t=0\) in \(P,A\). When \(\xi\) is
irrational, the flow has trivial period group on any finite quotient.
When \(\xi=u/v_0\) in lowest positive terms, put
\(e=\lambda_0(u v_- - v_0 v_+)\) with \(\lambda_0>0\).
Its least positive period as a transformation of the entire section is
\[
 \mathcal P=\frac{2\pi}{\lambda_0\gcd(p,qu+v_0)}
\]
with gcd equal to one on the sphere. Indeed \(\tau e/(2\pi)\)
must be in \(\mathbb Z^2+\mathbb Z(1,q)/p\) in the primitive frame.
With \(w=\lambda_0\tau/(2\pi)\), both \(puw,pv_0w\) must be integers,
so \(pw\) is an integer. The remaining condition is
\((qu+v_0)w\in\mathbb Z\), giving the claimed period. Thus the
canonical lifts commute precisely for \(bd\in\mathcal P\mathbb Z\)
in the rational case and \(bd=0\) in the irrational case.

## 5. Rotating Nariai and the extent of the chart

For \(t=-k^2<0\) the displayed chart has a concrete embedding into
the de Sitter base \(2UW+X^2=1/k^2\) in the ambient metric
\(2\,dU\,dW+dX^2\). It is
\[
 U=kr,\qquad X=1/k-Uv,\qquad W=v/k-Uv^2/2 .
\]
The induced metric is \(b_t\). For \(U\ne0\) the inverse uses
\(v=(1/k-X)/U\), while near \(U=0,\ X=1/k\) it uses
\(v=2W/(1/k+X)\). The chart omits precisely the null generator
\(U=0,\ X=-1/k\). This explains the global restriction in §3.

On the **untwisted complete de Sitter base** take the product with
the section and the potential
\[
 b=k^{-2}(-d\tau^2+\cosh^2\tau\,d\vartheta^2),\qquad
 \alpha_0=-k^{-2}\sinh\tau\,d\vartheta,
 \quad \vartheta\in\mathbb R/(2\pi\mathbb Z).
\]
Choose the orientation agreeing with the chart. Then \(d\alpha_0\)
is minus the area form, so its restriction differs from \(r\,dv\)
by an exact form. The corresponding flow translation identifies
the two constructions on the chart. Every isometry \(F\) of this
larger base lifts by the formula of §3 with
\(d\chi_F=\epsilon\alpha_0-F^*\alpha_0\), where \(\epsilon\)
is the orientation sign.

One can choose the primitives globally **and compatibly with
composition**, even around the spatial circle. Use the global
orthonormal frame
\[
 u=k\partial_\tau,\quad w=k\operatorname{sech}\tau\,\partial_\vartheta.
\]
The Christoffel symbols give \(\nabla u=\Omega\otimes w\),
\(\nabla w=\Omega\otimes u\), where
\(\Omega=\sinh\tau\,d\vartheta=-k^2\alpha_0\).
For a base isometry write
\[
 F_*u=\rho(\cosh\beta_F\,u'+\sinh\beta_F\,w'),\quad
 F_*w=\rho\epsilon(\sinh\beta_F\,u'+\cosh\beta_F\,w')
\]
in the frame at the image, with \(\rho=\pm1\) the time sign.
The real rapidity \(\beta_F\) is a unique smooth function by the
inverse hyperbolic sine. Covariantly differentiating the first
equation gives \(d\beta_F+F^*\Omega=\epsilon\Omega\).
Hence \(\chi_F=-\beta_F/k^2\) is the required primitive. Multiplying
the frame matrices gives
\[
 \chi_{F_2F_1}=\chi_{F_2}\circ F_1+\epsilon_2\chi_{F_1}.
\]
With this choice take \(\Phi=\mathrm{id}\) for positive orientation
and \(\Phi=J\) for negative orientation. These lifts compose exactly,
since \(J R_u J=R_{-u}\). Conversely the argument of §3 recovers all
isometries from a base map and a constant section isometry. Thus the
full group is a semidirect product of \(\mathcal A\) by the base
isometry group, with negative orientation acting by conjugation by
\(J\). The same frame proof applies on the simply connected cover.
Enlarging the base in these ways gives no additional lens-label
equivalences.

The base extension here fixes the given connection up to gauge.
No independent time identifications, additional holonomy around the
base circle or quotients mixing the base with the section are part
of the section classification.

## Checks

Run `python3 -B check_positive_audit.py` with SymPy. The
[checker](check_positive_audit.py) verifies the metric and potential
identities, the Nariai chart, the flat rotation ratio independently in
two angular frames, and sample congruences through \(p=128\).
See [the replay](positive_audit_replay.txt). The general group,
completeness and descent arguments are mathematical proofs outside
Lean.
