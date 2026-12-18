# A scalar Jacobi criterion on a finite profile, independent of order

Use ordered axes, negative cosmological constant in units
\(\Lambda=-1,\ c=1\), free slope ratio, and \(K>0\).
Let \(Q,G,P\) be any regular **non-affine** matched profile on a
volume interval \([a,b]\), with inward slopes \(k_L,k_R>0\).
This criterion takes no nodal count as input. It does not require
absence of zeros of the logarithmic volume derivative.

The first test concerns the angular projection. The
[single-field formula (5)](#all-three-derivatives-from-one-opposite-end-field)
also treats the three independent axis derivatives, including
the test for a maximum of the first warp.

## Three solutions of one equation

Put
\[
 U=\log(G^2P),\qquad h=-\tfrac12\log P,\qquad u=U',\quad v=h',
 \quad w=v/u,
\]
where primes denote derivatives in the same increasing volume coordinate
on both halves. Define
\[
 D(U,h)=6e^{U/2+h}+e^{-U/2-3h}+Ke^{-U/2+3h}-4,
 \qquad
 \mathcal L e=(Qe')'+V e,\quad
 V=D_{hh}/6-6(Qvw)' .
\]
At either axis \(i=L,R\), shoot the regular infinitesimal variations
\(v_i=\partial_{h_i}\), \(z_i=\partial_{U_i}\), keeping the other
axis parameter **at that same end**, the initial slope and \(K\) fixed.
One need only propagate them to a common interior cut. Write
\[
 e(X)=\delta_X h-w\,\delta_X U,\quad e_i=e(v_i),\quad E_i=e(z_i),
 \qquad f=E_L/k_L+E_R/k_R .
\]
Then \(e_L,e_R,f\) all solve the **same homogeneous scalar equation**
\(\mathcal L e=0\) off \(u=0\). Form the matrix
\[
 B(x)=
 \begin{pmatrix}
 e_L & e_R & f\\
 Qe_L' & Qe_R' & Qf'
 \end{pmatrix}.
\]

**Theorem.** The three maximal minors of \(B\) are constant in \(x\).
At any cut with \(u\ne0\), the following are equivalent.

1. The differential of the divided matching angle on the plane of
   fixed \(K\) vanishes at one axis.
2. It vanishes at both axes.
3. \(B\) has rank one, or equivalently \(\det(BB^{\mathsf T})=0\).

Thus one nonzero minor anywhere suffices. Failure requires collinearity
of three scalar Cauchy data in a two-dimensional plane. All minor
identities below have a nonsingular expression even at \(u=0\).

This extends the [half-line reduction](../../../ADS_JACOBI.md)
to finite profiles. In particular the two ends cannot disagree about
*actual* criticality. Interval enclosures at one end can of course be
inconclusive while the other end certifies regularity.

## Derivation

The [volume equations](../../../ADS_JACOBI.md#1-reduction-at-fixed-u) are
\[
 u'=-u^2/4-3v^2,\quad (Qu)'=D,\quad (Qv)'=-D_h/6,\quad Q''=6G-2.
\]
At fixed \(K\) the conserved [first variation](../../../ADS_VARIATION.md)
is the one-form
\[
 C=u\,dQ+2Q\,du-(Q'-Qu/2)\,dU+6Qv\,dh.
\]
Use all local energy-zero orbits, including variable slope. Then
\(\Omega=dC\) is also conserved. We can add a multiple of the
flow direction to either argument at the cut, since \(C\) annihilates
the flow by the equations and is invariant, so \(\iota_{\rm flow}\Omega=0\).

On \(u\ne0\) write \(T=\delta U/u,\ e=\delta h-vT,\ c=C(X)\).
Solving for \(\delta Q\), then linearizing \(u'\), gives
\[
 \delta Q=Q'T-2QT'-6Qwe+c/u,\qquad T''=-6w e'.
\]
The variation of \(Qv\) becomes
\[
 -D_hT/6-QvT'+Qe'-6Qvwe+c w .
\]
Differentiate this expression and linearize the source \(-D_h/6\).
After cancellation the result is
\[
                   \mathcal L e=-c w'.
\]
Since \(C(v_i)=0,\ C(z_L)=-k_L,\ C(z_R)=k_R\), the three asserted
homogeneous equations follow.

The quotient introduces at most one interior singularity. Indeed
\(u\) is strictly decreasing by the equations and analyticity, with
a constant interval excluded by non-affineness. At a zero where
\(v\ne0\) it has a simple zero. If \(v=0\) there, \(v'\ne0\) by
interior uniqueness since otherwise \(D=D_h=0\) and both fields
stay constant. Thus \(u\) has a cubic zero. In either case
\[
 V=6-8G+2\big(Q(u+u'/u)\big)'
\]
by the equations. The indicial roots are \((-1,2)\) and \((-2,3)\)
respectively. The particular fields used here are meromorphic
through the zero because the original variations are analytic
there. Abel's identity on either side and meromorphic continuation
therefore give one common constant for each minor. None of the
arguments divide by \(u\) at an axis. In particular \(e_i\) cannot
vanish identically. Its limit at its starting cap is \(1\) when
\(u_i\ne0\) and \(-1\) when \(u_i=0\). In the latter case
\(v\ne0\) by regular jet uniqueness, \(u'=-3v^2\) and
\(\partial_{h_i}u=D_h/Q'=-6v\) at the fixed cap, so \(\lim T=2/v\).

For \(C(X)=C(Y)=0\) use the alternating bracket
\[
 [e(X),e(Y)]=Q\big(e(X)'e(Y)-e(X)e(Y)'\big).
\]
Then
\[
                    \Omega(X,Y)=6[e(X),e(Y)] .                 \tag{1}
\]
To check this, subtract the two flow components to impose
\(\delta U=0\) at the cut. In this gauge
\(\delta h=e,\ \delta u=uT',\ \delta v=e'+vT'\) and
\(\delta Q=-2QT'-6Qwe\). Substitution in
\(dQ\wedge du+6d(Qv)\wedge dh\) proves (1).
Alternatively compute the original two-form directly, even at a
turn or a stationary warp. In the proper coordinate
\(dx/ds=q=\sqrt Q\), use \(r=Q'/q,\ p=U_s,\ y=h_s\). For zero-flux
arguments it is simply
\[
         \Omega=q\big[6\,dy\wedge dh-(dr-dp/2)\wedge dU\big].     \tag{2}
\]
This second formula follows directly from
\(C=q[2dp+6y\,dh-(r-p/2)dU]\). It avoids \(w\) altogether.
In (1) and (2) take the three arguments
\(v_L,v_R,Z=z_L/k_L+z_R/k_R\).

At the right cap the [singular cap identity](../../../ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface)
gives
\[
 C=k_R\big[\cos\tau_R\,dU_R-\sin\tau_R\,d(2\sqrt3 h_R+4\tau_R)\big].
\]
Here \(\tau_R\) is its exponent angle and \(U_R,h_R\) are the
constant terms in the cap normalization. Taking the exterior
derivative **before** putting \(\tau_R=0\) gives
\(\Omega(v_R,X)=2\sqrt3\,k_R\,d\tau_R(X)\). At the left cap the
corresponding sign is reversed. As \(v_i,z_i\) are regular at
their own cap, their own angle derivatives vanish. Thus (1) gives
\[
 \begin{aligned}
 2\sqrt3\,k_R\,\partial_{h_L}\tau_R &= 6[e_R,e_L],&
 2\sqrt3\,k_R\,\partial_{U_L}\tau_R &= 6k_L[e_R,f],\\
 -2\sqrt3\,k_L\,\partial_{h_R}\tau_L &= 6[e_L,e_R],&
 -2\sqrt3\,k_L\,\partial_{U_R}\tau_L &= 6k_R[e_L,f].
 \end{aligned}                                                   \tag{3}
\]
For non-affine matches the singular angle and the divided angle
have proportional differentials by the
[regular cap comparison](../zero_sturm.md#why-this-is-the-angular-test).
Both \(e_L,e_R\) have nonzero scalar Cauchy data wherever \(u\ne0\).
Hence the two minors for either axis vanish if and only if all
three vanish. The last determinant is the sum of squares of the
three minors. This proves the theorem.

## Consequences

**A moment in place of the third column.** Suppose \(u\ne0\) at
both axes. Let \(e=e_L\), the unique regular solution with initial
value one. The first condition is that \(e\) also be regular at the
opposite cap, equivalently \(e_L,e_R\) are proportional. Indeed
the regular Frobenius solution at a simple cap spans a line.
Under that condition the second test for criticality is exactly
\[
                         \operatorname{Fp}\int_a^b w'e\,dx=0 .    \tag{4}
\]
Here the integral is ordinary when \(u\) has no interior zero.
To see this, \([E_L/k_L,e]'=w'e\) and
\([E_R/k_R,e]'=-w'e\). Each primitive vanishes at its own cap
by regularity. Summing the two primitives at a common cut gives
\([f,e]\). Any interior pole is handled by taking the constant part
of each truncated integral as the distance to that pole tends to
zero. The same meromorphic primitive continues through the pole,
so these finite parts add and no residue occurs. When one endpoint
has \(u=0\), use (2) or (3) directly instead of (4).

**Reflection.** For a reflection-fixed non-affine profile, \(u=v=0\)
at the midpoint, \(w\) is even and the cubic case applies. Here
\(e_R\) is the reflection of \(e_L\), and \(f\) is even. Criticality
is equivalent to one of the following alternatives.

* \(e_L\) is even. Its central behavior is a nonzero multiple of
  the branch with leading power \(-2\).
* \(e_L\) is odd, with central leading power \(3\), and \(f\)
  vanishes identically.

Indeed proportionality with the reflection implies definite parity.
Two nonzero even meromorphic solutions are proportional, since their
constant bracket is odd. An even and an odd nonzero solution cannot
be proportional. The leading powers follow from the indicial roots.
In the odd case the moment can be an ordinary integral even with the
central pole of \(w\), since \(w'e_L=O(1)\) there.

**Uniform target.** For a general order \(n\), sufficient for the
lower angular diagram is rank two on all non-affine matches below
the already proved [upper collar](../../../FINITE_PROGRESS.md).
The [transport argument](../README.md#only-one-end-needs-to-pass-the-test)
then applies. This criterion has no dependence on the number of
zeros or the position of the cut. A proof that the determinant is
strictly positive on that whole region is still missing. It must
vanish at the known odd-order non-affine angular maxima. The present
argument is outside Lean.

## An exact rule at all homogeneous profiles

There is a useful calibration independent of any bifurcation
construction. At a homogeneous background, \(U'=h'=0\) everywhere,
so use (2) directly. Put
\[
 0<m<1/3,\quad b=1-3m,\quad G=m,\quad P=2m(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\quad Q=x(1-bx).
\]
Here \(k_L=k_R=1,\ 0\le x\le1/b\). Define
\(\lambda=(6-8m)/b,\ \nu(\nu+1)=\lambda,\ \nu>2\).
Allowing \(K\) to vary, the **undivided** cap angle obeys
\[
 \boxed{\displaystyle
 d\tau_R=\frac{\sqrt3}{\pi}\sin(\pi\nu)
       \left(dh_L+\frac{m}{4-2m}\,dU_L+
 \frac{(1-m)(1-2m)}{(2-m)(3-4m)}\,d\log K\right).}
\]
The zeros of this covector are simple in the homogeneous parameter
and occur exactly at \(\nu=n+3\), or
\(m=(n^2+7n+6)/(3n^2+21n+28)\), for \(n=0,1,\ldots\).
This diagnoses the degeneracy at the affine family itself.
The derivative of the divided residual there requires a separate calculation.

To prove the formula set \(t=bx,\ z=1-2t\).
The field \(v_L\) has \(\delta U=0\) since \(\delta U''=0\)
and \(D_h=0\). Its \(\delta h=A(t)\) solves
\[
   (t(1-t)A_t)_t+\lambda A=0,\qquad A(0)=1
\]
with regular left endpoint. For \(v_R\) use \(A(1-t)\).
The field \(z_L\) has \(\delta U=z\) because \(D_U=-2b\)
there. Its \(\delta h\) equation has right hand side \(-mz/b\)
since \(D_{hU}/6=m\). This gives
\(\delta h=m(A(t)-z)/(4-2m)\). For \(z_R\) replace \(t\)
by \(1-t\). Consequently \(Z=z_L+z_R\) has zero \(\delta U\)
and its \(\delta h\) is \(m/(4-2m)\) times the sum for \(v_L,v_R\).
Formula (2) on pairs with \(\delta U=0\) is the ordinary sixfold
scalar bracket in these \(\delta h\)'s. Hence the ratio of the
two derivatives follows without division by a possibly zero factor.

For the signed multiplier write \(A(t)=\sum a_j t^j\).
The equation gives \(a_1=-\lambda\) and
\[
 (j+1)a_{j+1}=
    (1-\nu/j)(1+\nu/(j+1))j a_j,\quad j\ge1.
\]
Thus \(j a_j\to-\sin(\pi\nu)/\pi\) by Euler's sine product,
including the terminating cases. Indeed the product through
\(j=N\) is
\((1+\nu/(N+1))(1+\nu)^{-1}\prod_{j=1}^N(1-\nu^2/j^2)\).
Abel averaging gives the same limit for \((1-t)A_t\) at \(1\),
and \(A\) grows at most logarithmically there. Thus
\([A(1-t),A(t)]\to\sin(\pi\nu)/\pi\) as \(t\downarrow0\).
The cap evaluation of \(\Omega\) now proves the two fixed-\(K\)
terms. The remaining term follows because \(\tau_R\) is identically
zero along the homogeneous family. Differentiate its displayed
\(P,K\) as functions of \(m\), using \(dK/dm>0\) in this range.
Simplicity uses \(d\lambda/dm=10/b^2>0\).

Run the [symbolic checks](variation.py) from the project root
with SymPy installed.

~~~sh
python3 -B research/detached/general/variation.py
~~~

## All three derivatives from one opposite-end field

This formulation also allows \(K\) to vary. Use the independent left
jets \(g=G(a),\ p=P(a),\ d=K/(2gp)\), denoting the third jet by
\(d\) here to avoid confusion with the potential \(D\). Define
\[
 I_L=\int_a^b (P/G)\,dx,\qquad I_J=\int_a^b K/(GP^2)\,dx.
\]
The subscript on \(I_L\) names the density \(L=P/G\).
Write a dot for the single field \(v_R\) above, fixing the right
slope, right endpoint, \(U_R\) and \(K\). This is the opposite
inward variation \((\dot g_R,\dot p_R,\dot d_R)=(g_R,-2p_R,d_R)\).
The varied left endpoint may move and the left cap may be singular.
The integrals are over the **moving** interval.

At every regular non-affine match,
\[
 \boxed{\displaystyle
 2\sqrt3\,k_R
   (\partial_{\log g},\partial_{\log p},\partial_{\log d})\tau_R
  =(\dot I_J-2\dot k_L,\ \dot I_L-\dot I_J,\ \dot I_J).}            \tag{5}
\]
In particular the simultaneous test \(F_p=F_d=0\) on the divided
shot in these three independent coordinates is exactly
\[
 \boxed{\quad \dot I_L=\dot I_J=0
   \quad\Longleftrightarrow\quad
   2\dot\ell+\dot k_L=0,\qquad
   \dot k_L+\sqrt3\,k_L\dot\tau_L=0 .\quad}                          \tag{6}
\]
Here \(\ell=b-a\). Thus for the maximum-of-\(g\) obstruction one
can shoot just one field from the opposite axis and test simultaneous
stationarity of two integrals. See the [supporting-plane test](support.md)
for the corresponding necessary condition for detachment.

**Proof.** Retain both cap angles locally, and put
\(\alpha_i=-\cos\tau_i\,dU_i+\sin\tau_i\,d(2\sqrt3 h_i+4\tau_i)\).
The [two-cap variation](../../../ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface)
with arbitrary common scale gives
\(-k_R\alpha_R-k_L\alpha_L=I_J\,d\log K\).
Indeed with inward exponents \(A=1-\cos\tau+\sin\tau/\sqrt3\),
\(B=-2\sin\tau/\sqrt3\), the limiting inward fluxes for
\(\log G,\log(GP)\) are \(kA,k(A+B)\). A scale variation in the
unit cap coordinate contributes to \(C\) the coefficient
\(k[2(2A+B)-(2A+B)^2/2-3B^2/2]\) times \(d\log k\), zero by
the cap ellipse. A change of axis location just adds a flow vector.
Taking the exterior derivative on \((v_R,X)\) for a regular left
input \(X\) at fixed \(k_L\), then evaluating at the match, gives
\[
  2\sqrt3\,k_R\,d\tau_R(X)=
   -\dot k_L\,dU_L(X)+2\sqrt3\,k_L\dot\tau_L\,dh_L(X)
           +\dot I_J\,d\log K(X).
\]
To evaluate the coefficients, integrate \(Q''=6G-2\) and the
[two log equations](../../../ADS_SPHERE.md#2-singular-cap-coordinates).
For a singular left cap and regular right cap this gives
\[
 I_L=\frac{4\ell+k_L+k_R}{3}
          - k_L(1-\cos\tau_L+\sin\tau_L/\sqrt3),\qquad
 I_J=\frac{2\ell+2k_L+2k_R}{3}
          - k_L(1-\cos\tau_L-\sin\tau_L/\sqrt3).
\]
These formulas also prove differentiability of the full integrals.
Thus \(2\dot I_J-\dot I_L=\dot k_L+\sqrt3\,k_L\dot\tau_L\).
Use \(U_L=2\log g+\log p,\ h_L=-\tfrac12\log p,\ K=2gpd\)
to obtain (5) and (6). The proportionality of the two angle
differentials holds with \(K\) varied by the same regular-cap
comparison used in (3). Whether the two dots can vanish together
at an eligible maximum of \(g\) remains open.

**Interior-cut version.** For variable \(K\) take the common absolute
volume cut \(x\) fixed when differentiating. Set
\[
 \mathcal P=Q(\log GP)'-\tfrac23(Q'-x),\qquad
 \widetilde\Omega=dC-d\mathcal P\wedge d\log K .
\]
Then \(\mathcal P'=J\) and \(C'=J\,d\log K\), so
\(\widetilde\Omega\) is conserved. At the right cap the limit of
\(\mathcal P\) depends only on that slope, angle and position.
All three are fixed by \(v_R\). Evaluating the conserved one-form
\(C-\mathcal P\,d\log K\) on the cap data before taking its exterior
derivative therefore gives
\(\widetilde\Omega(v_R,X)=2\sqrt3\,k_R\,d\tau_R(X)\) for **every**
input, including changes of \(K\). Thus (5) can also be tested at an
interior cut without differentiating through singular endpoints.

## A necessary oscillation at a stationary first warp

Condition (6) forces **at least six combined sign changes** in the two
variations below, even if \(\dot k_L\ne0\). Reverse the interval, so
the fixed right axis now starts at \(x=0\) and the variable left
one is at \(x=\ell\). In this paragraph use
\[
 L=P/G,\quad J=K/(GP^2),\quad t=\int_0^x L\,dx,\quad t_*=I_L,\quad
 f=6G/L,\quad j=J/L.
\]
Dots on \(f,j\) hold \(t\) fixed. Write \(c=\dot k_L\). The key
modification of the [six-change argument](../../../ADS_ISOLAS.md#3-a-six-sign-change-condition)
is to add an endpoint mass to the first variation.

Indeed the [cubic pencil](../../../ADS_ANGULAR.md#1-the-six-fixed-integrals)
has \(u_t=f u_1,\ (u_1)_t=u_2,\ (u_2)_t=j\).
At \(x=\ell\), put \(R=Q',\ F=Q(\log G)',\ B=Q(\log(GP))'\).
By (6) and the singular exponents,
\[
 (\dot\ell,\dot R,\dot F,\dot B)=(-c/2,-c,c/3,-c/3).
\]
Hence for \(H_1=(4R+2x)/3-F,\ H_2=(R+2x)/3+F-B,\
H_3=(-2R+2x)/3+B\), the final variations are \((-2c,0,0)\).
Thus \(\dot u_2=\dot u_1=0,\ \dot u=-2c\,u_1\) at the final
boundary, since \(QL,QJ\) tend to zero there on every nearby shot.
All three initial variations vanish, and \(\dot t_*=0\).
Put
\[
          d\mu=\dot f\,dt+2c\,\delta_{t_*},\qquad
          d\eta=\dot j\,dt .
\]
The added atom cancels the entire final polynomial variation.
Integrating the three triangular equations successively and comparing
coefficients gives zero mass and first moment for both measures, and
\[
 \int C_j\,d\mu+\int C_f\,d\eta=0,\qquad
 C_j(t)=\int_0^t(t-s)j(s)\,ds,\quad
 C_f(t)=\int_t^{t_*}(s-t)f(s)\,ds .                           \tag{7}
\]
More explicitly, after the first two equations give both moments
of \(\eta\), the last polynomial identity is
\(\int u_1\,d\mu+\int C_f\,d\eta=0\), where
\(u_1=u_1(0)+t u_2(0)+C_j\). The highest two coefficients give the
moments of \(\mu\). Differentiation of the integrals is justified
as in the cited six-change argument by first fixing \(t/t_*\);
the logarithms from exponent differentiation are integrable.

Both variations start positive. For \(c\ne0\), the end powers of
\(f,j\) in the inward distance are \(2A-B_{\rm exp},-3B_{\rm exp}\)
for cap exponents \(A,B_{\rm exp}\) of \(G,P\). Their derivatives are
\(-4c/(3k_L),-2c/k_L\). Passing to \(t_*-t\) divides the powers by
\(1+B_{\rm exp}-A\), leaving their derivatives unchanged at a
regular cap. Thus the terminal signs are both the sign of \(c\),
also the sign of the added atom. When \(c=0\), (6) fixes the angle,
slope and length to first order, so the original six-change theorem
applies directly.

The zero moments imply at least two changes of each density since the
atom agrees with its adjacent sign. For \(c<0\) parity gives three
each. For \(c>0\), if both had just two, subtract the line joining the
values of \(C_j\) at the changes of \(\dot f\), and likewise for
\(C_f,\dot j\). Strict convexity makes both integrals in (7) positive,
a contradiction. Hence one has at least four changes in this case.

## Numerical checks

The optional [floating-point check](variation_numerical.py) evaluates
(2) and the variable-\(K\) correction independently from the two
axes, at three cuts. Thirty homogeneous
tests at \(\nu=n+3\) and \(\nu=n+3\pm1/4\) for
\(n=0,1,2,3,4,5,7,9,11,15\) gave a maximum absolute discrepancy below
\(2.6\cdot10^{-11}\). On [census profiles](../../census.md) with
\(K=.024,\ g=.21\), both signs at orders 0 through 5, all sampled
fixed-\(K\) gradients were nonzero. The three logarithmic jet
derivatives in (5) shared a sign at each sample, alternating
with order for each sign of the profile on that slice. The maximum
absolute discrepancy across cuts in the raw pairings and slope ratio
was below
\(3\cdot10^{-7}\). These are diagnostics without error bounds.

~~~sh
python3 -B research/detached/general/variation_numerical.py
~~~
