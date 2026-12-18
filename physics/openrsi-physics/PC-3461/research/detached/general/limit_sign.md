# The proposed integral sign changes at high orders

**The universal sign is false.** This is an asymptotic counterexample
on the Kerr-attached family, with ordered axes, \(K>0\) and free
slope ratio. It comes from the oscillation at a long central
passage. It does not give any detached component. The order
threshold in this argument is existential.

Use the conventions of the [response test](README.md).
The projection below is in the **left** data \(g,p,D=K/(2gp)\).
The response \(\dot I_L,\dot I_J\) is taken **from the right**,
with that initial slope one and the final cap allowed to move
and become singular. The subscript \(L\) on the integral means
the density \(P/G\), irrespective of orientation.

Fix any \(K_0\in(0,32/729)\). In the following results one may
prescribe **either sign** of the non-affine mode at the left axis.
The two choices give both right signs since
\(\operatorname{sgn}W_R=(-1)^{n+1}\operatorname{sgn}W_L\).

1. For every sufficiently large \(n\), at **exactly** \(K=K_0\),
   the function \(W_R\dot I_L\) has at least \(n-C(K_0)\)
   distinct simple zeros along that sign of the order-\(n\) curve.
   It takes both strict signs. At each of the indicated zeros
   \(\dot I_J\ne0\), so \(\dot I_J/\dot I_L\) has a simple pole.
   All these profiles are regular points of angular projection.
2. At those orders there is also an **open set of rays**, each
   prescribing \(g\) and \(q=D/(p+D)\), with at least
   \(n-C(K_0)\) distinct hits on that same sign.
   Here \(K\) varies on each ray, within an exponentially small
   distance of \(K_0\) for the indicated hits. There are ordinary
   quadratic folds of this projection. The rays depend on \(n\).
3. Changing to a different **constant direction in the three
   logarithmic jets** does not rescue an all-orders strict sign.
   Every such nonzero direction has sign reversals on the regular
   matched surfaces, even on each of the two signs.
4. There is a positive result with **a choice of axis**. In the
   high-order interior of the log slope range on compact angular
   bands, choose the larger-slope axis as the start of the integral
   variation. The sign rule holds there, including either orientation
   in a tie. The ratio tends to \(2m/(1+m)\) under the limit in §5.
   Section 6 reduces the remaining extreme slopes on each compact
   band to a derivative test away from the two stable endpoints.
   The global selected-axis question remains open.

Sections 1–4 give the counterexamples without needing §5. They use
the established central passage and scattering proofs in this folder.
These are written arguments outside Lean. [Algebra checks](limit_sign.py)
cover the projection and sign formulas.

## 1. The two independent jet coordinates

Use \(K=8m^3(1-m)^2(1-2m)\) with \(1/3<m<1/2\),
\(\gamma=\sqrt{3m-1}\), \(\omega=\sqrt{25-35m}/2\), and
\(k=\omega/\gamma\). In the left jets let
\[
 L=p/g,\quad J=K/(gp^2)=2D/p,\quad T=\log K,\quad
 X=-\log(LJ)=\log(g^2p)-T,\qquad H=\tfrac16\log(J/L).
\]
Here \(T\) is a log constant. \(T_L,T_R\) below are lengths.
In particular \(H=-\tfrac12\log p+T/6\).
The older [multiplicity proof](../../../ADS_RAY_MULTIPLICITY.md)
concerns fixed \(L,J\), which would also vary \(g\). To fix
\(g,q\), take the following two coordinates instead:
\[
 Y=X+\tfrac12 T=\tfrac32\log g-\tfrac12\log J,\qquad
 Z=H-X/6=\tfrac13\log J .
\]
These are invertible coordinates on the target since
\(q=J/(2+J)\). Along a ray \(w=p+D\) increases strictly with \(K\).
The value at the limiting affine double end has subscript \(d\):
\[
 g_d=1-2m,\qquad p_d=(1-m)^2,\qquad
 X_d=\log\frac{1-2m}{8m^3},\qquad
 \alpha=\frac{dX_d}{dT}=\frac{1-m}{3m-1}>1.
\]
Consequently \(dY_d/dT=\alpha+1/2>0\). It is this transversality
that permits the earlier oscillation to survive the change of rays.

### The input from central scattering

Let \(j_L+j_R=n+1\) be the two lifted angle integers in the
[central charts](../../../ADS_RAY_MULTIPLICITY.md#1-central-phase-as-a-free-parameter),
and \(\sigma=(-1)^{j_L}=-\operatorname{sgn}W_L\).
First use the regime
\[
 j_R\longrightarrow\infty,\qquad j_L-j_R\longrightarrow\infty,
 \qquad e=\exp[-\pi(n+1)/(2k(K_0))],\qquad K=K_0+e s .       \tag{1}
\]
Hold \(\sigma\) fixed. On \(|s|\le 1,\ 0\le\theta\le 2\pi\)
the profiles form analytic charts in \(s,\theta\).
Here \(\theta\) is the angle at the central crossing. On the open
angle interval the profiles are distinct across these charts, and
lie on the Kerr-attached component by the cited construction.
One has, with primes on the double-end curve denoting \(K\) derivatives,
\[
 \left(\frac{X-X_d(K_0)}e,\frac{H-H_d(K_0)}e,
                         \frac{T-\log K_0}e\right)
   =s(X'_d,H'_d,1/K_0)+(0,\sigma B(\theta),0)+o_{C^2}(1).     \tag{2}
\]
This is [the two-coordinate expansion](../../../ADS_RAY_MULTIPLICITY.md#5-intersections-and-their-count)
with the [uniform derivative estimates](../../../ADS_FOLDS.md#3-uniform-derivatives-after-magnification).
Here \(B=M_{K_0}/c_d(K_0)>0\) in those proofs. By the
[scattering formula](../../../ADS_FOLDS.md#2-shape-of-the-limiting-periodic-factor)
it is \(\pi\)-periodic, with one simple maximum and one simple
minimum per period, and \(B'(0)\ne0\). In particular the
oscillation is small but strictly nonconstant. Its source is the
nonzero normalized column product of magnitude
\(\operatorname{sech}(\pi k)\) in the central mode transfer.

## 2. The cap angle is a regular equation on these charts

Use \(\tau_R\) for the exponent angle of the outgoing cap when the
shot starts on the left. In the coordinates \(z=(X,H,T)\) we need
\(d\tau_R\ne0\), even at a fold. Smoothness of a geometric sheet
alone would not establish this property.

At fixed \(K\), take the central section \(r=0\). Use the energy
coordinates of the [two-sided matching proof](../../../FIXED_K_TAIL.md#5-the-two-sided-matching-equations).
The central mode has positive radius \(\delta\) and angles
\(-\theta,\theta\) in the two outward orientations. Let \(p_i^c\)
be the two outward central velocities of \(U=\log(G^2P)\).
Treat them temporarily as independent. The three equations in
\((T_L,T_R,\delta,\theta)\) are the two regular end angle
residuals and \(p_L^c+p_R^c=0\). Their derivative with respect to
the first three variables is invertible by the triangular inverse
argument of the central charts. The positive scalings used in that
argument preserve rank at the zero.

One can exchange \(T_i\) for \(p_i^c\) with the central mode fixed.
Indeed \(p_i(T_i;p_i^c,\Gamma_i)=-p_0\) at the transverse outer
section. Differentiating in \(T_i\) gives
\[
     \partial_t p_i(T_i)+
       \partial_{p_i^c}p_i(T_i)\,\partial_{T_i}p_i^c=0.
\]
The first term is nonzero by transversality. Thus both factors in
the product are nonzero. Eliminating \(p_L^c+p_R^c=0\) now leaves
independent end equations on the common three-dimensional section.

Each lifted angle residual is a submersion on its own outer
section by [the end surface](../../../FIXED_K_TAIL.md#the-end-surface),
since its mode radius is nonzero. The cap angle is also a
submersion there by the [analytic cap coordinates](../../../ADS_SPHERE.md#2-singular-cap-coordinates)
and finite transverse flow. Both equations cut out exactly the
same regular end, so their differentials are nonzero multiples.
The central section is transverse as \(r_s\to 2\gamma^2>0\).
Consequently on the regular-left initial data \(d\tau_R\) at
**fixed \(K\)** is nonzero. The map from such data to the
regular-left section is a local analytic diffeomorphism by the
regular cap and the same transverse flow. This argument works
whenever both lengths diverge in the central charts.

In particular, for a nonzero analytic multiplier \(a\) on each
chart one has, at a match and for any direction \(v\) in \(z\),
\[
              d\tau_R(v)=a\det[z_s,z_\theta,v].                \tag{3}
\]
The two displayed tangents are independent because \(K_s=e>0\)
and the central angle is a local inverse coordinate. The multiplier
can depend on all the chart parameters, and no estimate of its
size or absolute sign is needed for a reversal.

## 3. Folds, poles and multiple hits for the proposed rays

An increment \(v=(v_g,v_p,v_D)\) in the logarithmic jets gives
\(v_X=v_g-v_D,\ v_T=v_g+v_p+v_D\). Use these transformed components
in (3). Expansion (2) at **\(s=0\)** gives
\[
 \frac{K_0}{e^2}\det[z_s,z_\theta,v]
       = \sigma B'(\theta)(\alpha v_T-v_X)+o_{C^1}(1).          \tag{4}
\]
For the radial direction \(v_w=(0,1,1)\) the coefficient is
\(2\alpha+1>0\). The [opposite-end identity](variation.md#all-three-derivatives-from-one-opposite-end-field)
gives \(2\sqrt3\,\kappa_R\,d\tau_R(v_w)=\dot I_L\) and
\(2\sqrt3\,\kappa_R\,d\tau_R(0,0,1)=\dot I_J\) in a common
volume normalization of right slope \(\kappa_R\), which one may
take equal to one. Thus there are four simple zeros of the first
response along the open angle interval for each eligible pair
of integers. Multiplication by \(W_R\ne0\) preserves their
simplicity and the strict sign changes.

The map to the ray base has coordinates \(Y,Z\). Its Jacobian
is a nonzero constant multiple of the determinant in (4) for
\(v_w\). The scaled coordinates in (2) give
\[
 \left(\frac{Y-Y_d(K_0)}e,\frac{Z-Z_d(K_0)}e\right)
  = (s Y'_d,\ s Z'_d+\sigma B(\theta))+o_{C^2}(1).              \tag{5}
\]
Using the first coordinate instead of \(s\), the angle derivative
of the second vanishes simply at each of the four critical points
just found, since \(Y'_d>0\) and \(B''\ne0\) at each limiting
turn. More explicitly the kernel direction is
\(\partial_\theta-(Y_\theta/Y_s)\partial_s\) and
\(Y_\theta/Y_s=o(1)\). Its derivative of the scaled Jacobian
has nonzero limit. This is the ordinary quadratic fold condition.

If \(\dot I_J\) also vanished at one of these points, the normal
would vanish on both pure \(p,D\) directions. It would be a nonzero
multiple of \(d\log g\), impossible since
\(\partial_s\log g/e\to g'_d/g_d>0\) by (2). This proves the
simple poles. Away from the limiting critical angles (4) gives
\[
             \frac{\dot I_J}{\dot I_L}
                   \longrightarrow\frac{\alpha+1}{2\alpha+1}
                   =\frac{2m}{1+m}.                            \tag{6}
\]
In particular the stronger ratio test can appear very accurate
while failing arbitrarily badly close to the turns.

For multiple hits fix \(Y=Y_d(K_0)\) exactly in (5), solving
uniquely for \(s=o_{C^2}(1)\) on the angle interval. Fix
\(Z=Z_d(K_0)+e\sigma c\), where \(\min B<c<\max B\) and
\(c\ne B(0)\). This gives four distinct transverse hits in the
open interval by \(C^1\) convergence. Their \(K\)'s are distinct
because \(g,q,K\) determine the jets uniquely. The conclusion
persists under small variations of the common target.

All these estimates hold for every sufficiently large
\(\min(j_R,j_L-j_R)\) by the sequential form of (2). For fixed
\(j_L+j_R=n+1\) and either parity of \(j_L\) there are
\(n/4+O(1)\) such pairs. Their chart interiors are disjoint on
these solutions by the unique central crossing and lift convention.
Thus both counts are at least \(n-C(K_0)\), after enlarging the
constant if necessary. For any one \(n\) intersect the finitely
many target neighborhoods for the open-set assertion. The order
threshold and the constants need not be uniform in \(K_0\).

## 4. A general obstruction for constant logarithmic directions

For any fixed nonzero log-jet direction \(v\) with
\((v_X,v_T)\ne(0,0)\), (4) proves strict sign reversals and the
same simple-zero lower bound for \(W_R\, d\tau_R(v)\) at each
\(K_0\) with \(\alpha v_T\ne v_X\). At most one level is excepted
since \(\alpha\) is strictly increasing in \(K\).
In fact the same obstruction applies to any smooth vector field
with this inequality at even one double-end jet, by continuity
and the \(C^2\) expansion there.

The remaining constant direction is a multiple of
\((1,-2,1)\), so that \(v_X=v_T=0\). At fixed \(K\) its
determinant is proportional to \(X_\theta\). By the
[two endpoint expansion](../../../ADS_ENDPOINTS.md#2-the-two-endpoints),
with \(E_i=\exp(-\gamma T_i)\) and \(b=\rho\sin 2t(\theta)\)
as in the scattering formula,
\[
 X-X_d=C E_L[ E_R+b(E_L+E_R)+o(E_L+E_R)],\qquad C>0 .
\]
In regime (1), \(E_L/E_R\to0\), and
\(E_LE_R/e^2=\exp((\psi(\theta)+\psi(-\theta))/k)+o(1)\).
All errors here converge with two angle derivatives. Thus
\((X-X_d)/e^2\) tends to a **positive multiple of \(B^2\)**
by the [formula for the periodic factor](../../../ADS_FOLDS.md#2-shape-of-the-limiting-periodic-factor).
Its derivative again has four simple zeros. This proves the
remaining assertion. It concerns fixed directions, and does
not rule out adaptive tests using the state or both orientations.

## 5. A positive sign after selecting the larger-slope axis

Here is a restriction that retains the original inequality.
Keep \(K\) in any compact subinterval of \((0,32/729)\) and take
any sequence of regular non-affine profiles satisfying
\[
 n\longrightarrow\infty,\qquad
 \frac{\pi n}{k}-|\log(\kappa_R/\kappa_L)|\longrightarrow+\infty ,
                    \qquad \kappa_R\ge\kappa_L.              \tag{7}
\]
Then eventually \(W_R\dot I_L<0\), and (6) holds in the sense
that the difference tends to zero. Equivalently there are constants
\(N,C\) on each compact band giving the strict sign and
\(0<\dot I_J/\dot I_L<1\) when \(n\ge N\) and the slope deficit in
(7) exceeds \(C\). This follows from the sequential assertion by
contradiction. No effective \(N,C\) are supplied. In (1) the right
slope is the **smaller** one, which explains why §3 is consistent
with this result.

### 5.1. Orientation of the right return

By the [interior classification](../../../FIXED_K_TAIL.md#existence-and-uniqueness-away-from-the-extremes)
both passage lengths in (7) diverge and the central charts apply.
Take subsequences with \(K\) tending to an interior value, and
bounded \(\theta\) by the lift convention. The upper index on a
velocity \(p_i^c\) distinguishes it from the axis pressure \(p\).
Write
\[
 E_i=e^{-\gamma T_i},\qquad
 \varepsilon=(e^{-j_L\pi/k}+e^{-j_R\pi/k})^{1/2},
 \qquad z_0=\delta/\varepsilon.
\]
By the [matched amplitude and scale formulas](../../../ADS_ENDPOINTS.md#2-the-two-endpoints),
\(E_R/E_L=\kappa_L/\kappa_R+o(1)\le1+o(1)\),
\(E_L\asymp\varepsilon^2\), and \(z_0\) stays bounded above and
away from zero.

At fixed \(K\), first impose the left end equation only, solving
for \(T_L\). Regard \((\theta,z_0)\) as coordinates on the
regular-left data. This indeed gives local coordinates by the
section argument of §2 and the nonzero length derivative of the
left end equation. Let \(A\) be the right lifted angle residual,
actual minus required, with the orientation-preserving angle
change of [the phase formulas](../../../FIXED_K_TAIL.md#4-phase-and-scale-at-the-outer-axis).
Let \(P_c=p_L^c+p_R^c\). At a match
\[
       A_{T_R}>0,\qquad (P_c)_{T_R}>0,\qquad
                      (\partial_{z_0}P_c)|_{A=0}>0.           \tag{8}
\]
The first derivative tends to \(\omega>0\).
For the second, \(\partial_{T_R}p_R^c\) is nonzero by §2.
This holds throughout the variation of \(\delta\) down to zero
at fixed \(T_R,\theta\), since the cut stays transverse by
uniform convergence to its affine end. At zero amplitude this
derivative equals \(A_0\gamma E_R+o(E_R)>0\) by
[the central velocity expansion](../../../FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities).
Thus it is positive even when \(E_R\ll\delta^2\).
For the last assertion solve both angle equations and differentiate
\[
 P_c=-A_0(E_L+E_R)+\delta^2\big(I(\theta)+I(-\theta)\big)
                         +o(\varepsilon^2).
\]
Both \(T_{i,z_0}=o(1)\) on these two angle equations, and the error
has the same bound after differentiation, by the derivative
estimates in the cited proofs. This yields the last strict sign.
Eliminating \(T_R\) using \(P_c=0\) gives
\[
 (\partial_{z_0}A)|_{P_c=0}
    =-\frac{A_{T_R}}{(P_c)_{T_R}}
                      (\partial_{z_0}P_c)|_{A=0}<0 .           \tag{9}
\]

The sign convention needed below is
\[
          \operatorname{sgn}(dA)=-\operatorname{sgn}(W_R\,d\tau_R)
                                                                  \tag{10}
\]
on transverse directions at the match, using the left-to-right
shot with \(P_c=0\). To verify it, take the clockwise polar angle
on the right outer section at fixed radius and \(r\). The
corresponding \(A\) derivative is positive. The section vectors
tend to zero, so consider first the linear mode at the affine
reference end. A clockwise unit vector and its angular derivative
have determinant \(-1\). Passing from \(\Gamma\) to
\((Y,Y_s)=Q^{1/4}(\Gamma_2,-10G\Gamma_1-5r\Gamma_2/4)\)
preserves this sign. Thus the Wronskian of the regular outer
mode and its clockwise variation is negative. At the final axis,
in remaining proper distance \(u\), their leading terms are
\(a u^{7/2}\) and \(b_1 u^{-5/2}\) with \(6a b_1<0\).
Here the regular outward mode has sign \(-\operatorname{sgn}W_R\)
for a nearby actual end of this polarity. The singular coefficient
has sign \(-\operatorname{sgn}\delta\tau_R\) by the differentiated
[logarithmic cap term](support.md#three-weights-for-a-single-potential-variation),
since the derivative of \(G_{xxx}/G\) has term
\(-2\delta\tau_R/(\sqrt3\,(\ell-x)^3)\) in the outward coordinate.
At the affine reference \(W=0\), so motion of the endpoint or
coordinate contributes no mode term. The derivative in angle for
nonzero vector radius, divided by that radius, tends to this
linear derivative by analytic end dependence. The signs thus
persist, proving (10). The equality of the two regular end
hypersurfaces from §2 extends this check to all transverse
directions.

### 5.2. Orientation in the left jet plane

Use the increasing angle \(t=t(\theta)\) in the scattering
calculation, \(b=\rho\sin 2t,\ d=\sqrt{1-\rho^2}/k\).
Set \(D_\theta=|D_c e_{-\theta}|^2=N(1+b)>0\), with \(D_c\)
the central transfer, distinct from the jet \(D\). Hold \(K\)
fixed, impose only the left end phase as in §5.1, and set
\[
           u=E_L/\varepsilon^2,\qquad v=z_0\sqrt{uD_\theta}.
\]
Use positive constants \(c_1,c_2,C\) depending on \(K\).
The [one-wing formulas (1)–(3)](../../../ADS_ENDPOINTS.md#1-flux-on-an-outward-segment)
and the [terminal mode transfer](../../../ADS_RAY_MULTIPLICITY.md#2-the-first-mode-amplitude)
give
\[
 \frac{X-X_d}{\varepsilon^4}=-C u^2+c_1 v^2+o(1),\qquad
 \frac{H-H_d}{\varepsilon^2}=\sigma c_2 v+o(1).                \tag{11}
\]
The errors tend to zero with first derivatives in \(t,z_0\).
Indeed the mixed coefficient \(2I(-\theta)+3X_0Y_0\) in the first
formula is a positive multiple of \(D_\theta\). Also the axis
\(G_{xx}\) in unit inward normalization equals
\(\sigma\delta\sqrt{E_L D_\theta}\) times a positive factor
tending to a constant, by the nonzero regular end tangent.
At fixed \(X,K\) its \(H\)-derivative at the double end is
\(c_d>0\). This gives the second formula. The derivative control
comes from the same transfer, smooth inverse end map and the
positive lower bounds on \(u,z_0,D_\theta\).

In this chart \(u_t/u=-d/(1+b)+o(1)\) at fixed \(z_0\),
and \(u_{z_0}=o(1)\) by the left phase equation. Thus (11) gives
\[
 \operatorname{sgn}\det\frac{\partial(X,H)}{\partial(t,z_0)}
                  =\sigma .                                  \tag{12}
\]
Indeed the \(v^2\) term drops out of the determinant and
\(-2C u u_t\,c_2 v_{z_0}\) is positive uniformly in the limit.

Now evaluate along the **matched** curve at fixed \(K\). In the
following lines a total \(t\)-derivative along that curve is denoted
by a prime. Set \(z=E_R/E_L\). The matched amplitude satisfies
\[
 v^2=c_3\varepsilon^{-4}E_L(E_L+E_R)(1+b)(1+o(1))
\]
for \(c_3>0\) since \(I(\theta)+I(-\theta)\) is a constant times
\(N\). By [the logarithmic derivatives (6)](../../../ADS_ENDPOINTS.md#2-the-two-endpoints),
\[
 (\log v)'=\frac{1}{1+b}\left[
       \rho\cos 2t-d+\frac{d z}{(1-b)(1+z)}\right]+o(1)<0 .      \tag{13}
\]
For the strict bound use \(z\le1+o(1)\),
\(|\rho|/d=k/\sinh(\pi k)<1/\pi\), and
\(|\rho|<1/10\) since \(k\ge\sqrt{15}/2\).
The upper bound in brackets divided by \(d\) is at most
\(1/\pi-1+5/9+o(1)<0\). Hence \(H'\) has sign \(-\sigma\)
and magnitude comparable to \(\varepsilon^2\), whereas
\(X'=O(\varepsilon^4)\).

### 5.3. Allowing \(K\) to vary

We need one more estimate on the matched chart, at fixed lifted
indices and fixed \(\theta\):
\[
        \partial_T(X,H)=(\alpha,\partial_T H_d)+o(1),
                      \qquad T=\log K .                        \tag{14}
\]
The two lengths need not be comparable. Here are details to avoid
differentiating a real error bound or losing a factor \(j_R\).

Use the rotating time \(\omega s\) on both wings and length
variables \(\ell_i=\omega T_i\), as in the
[compact-band argument](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
At a real matched base point use its fixed \(\varepsilon\) and
allow complex changes of size \(c/(1+j_L)\) in \(T\), with small
fixed \(c>0\). Allow also small fixed complex disks about the
solved values of \(\ell_i,z_0\). Write \(a=\gamma/\omega\) and
\(a_0\) for its real base value. We have \(j_R\ge j_L-O(1)\)
by (7) and the phase estimates, so
\[
 e^{-\Re(a)\Re\ell_R}\lesssim e^{-a_0 j_L\pi}\asymp\varepsilon^2,
 \qquad e^{-\Re(a)\Re\ell_L}\asymp\varepsilon^2 .
\]
These bounds do not require \(|a-a_0|j_R\) to be bounded.

In more detail, on real reference intervals rescaled linearly
to these rotating lengths, the kernels in the
[central boundary problem](../../../FIXED_K_TAIL.md#the-central-boundary-problem)
have rates \(-2\Re(a),\Re(a),-\Re(a)/2\) for forward \(r\),
backward \(p\), forward mode, up to common multiplicative constants.
Indeed \(\cosh(a t)\) is comparable in modulus to
\(\exp(\Re(a t))\) there, by compactness on bounded initial pieces
and the positive real growth afterwards. The limiting mode matrix
has the constant rotation frequency one. Its free rotation and
inverse remain bounded since imaginary rotating times are bounded.
The perturbation away from the constant matrix along the central
reference has uniformly integrable exponential tails. Thus all
kernel bounds for (9) of that proof hold with these real decay
rates, including the weighted estimates, by the same contraction.
In particular the scaled terminal mode
\(\exp(a\ell_i/2)\Gamma_i(T_i)/\delta\) is bounded holomorphically,
even when the imaginary part of \(a\ell_R\) is large. The scalar
exponential cancels before taking the ratio of the mode entries
for the angle equation. The local angle of the scaled vector is
analytic on smaller disks because its real base vector is bounded
away from zero by invertibility of the limiting transfer. This is
the same argument as in the [complex wing bounds](../../../ADS_FOLDS.md#complex-parameter-bounds-for-the-two-wings)
using rotating time to remove the large frequency variation.

The two local lifted angle residuals and \(P_c/\varepsilon^2\)
are therefore bounded analytic functions of the scaled variables,
the latter by the bound on the central velocities. Their
solved-variable derivative at the real base has uniformly bounded
inverse by the triangular system of §2. Applying the analytic
implicit function theorem on smaller disks, uniformly by Cauchy
bounds, preserves those estimates for the matched chart.
On the left \(E_L\) is still comparable in modulus to
\(\varepsilon^2\). The terminal mode there is \(O(\varepsilon^2)\),
and the terminal \(r\)-difference from the affine end is
\(O(\varepsilon^2)\) by the
[weighted terminal estimate](../../../ADS_FOLDS.md#size-at-the-left-terminal-section)
with the analogous rotating-time weights. Indeed the two terms
at the left terminal time are \(O(\varepsilon^3)\) and
\(O(\varepsilon^2)\). The inverse regular end map gives
\((X-X_d,H-H_d)=O(\varepsilon^2)\) throughout the smaller
complex disk. Cauchy estimates give derivative error
\(O((1+j_L)\varepsilon^2)=o(1)\), proving (14).

### 5.4. The selected sign

Subtract from the radial direction \(v_w\) twice the matched
\(T\)-tangent at fixed \(\theta\). This changes no return angle
derivative, and the remaining direction \(V\) has \(V_T=0\) and
\[
                 V_X=-1-2\alpha+o(1)<0,\qquad V_H=O(1).
\]
In the \((X,H)\) plane the determinant of the matched \(t\)-tangent
and \(V\) has sign \(-\sigma\) by (13), since its leading term
is \(-H' V_X\). By (12) the component of \(V\) in the direction
of increasing \(z_0\), modulo the matched tangent, is **negative**.
It now follows from (9) that \(dA(V)>0\) and from (10) that
\(W_R d\tau_R(v_w)<0\). This proves the selected-axis inequality
by (3) and the opposite-end identity. Repeating the determinant
comparison for \(v_D=(0,0,1)\) gives
\(V_X=-1-\alpha+o(1)\) after subtracting one matched \(T\)-tangent.
The ratio of the two determinants yields (6) in regime (7).

These arguments use only a fixed compact angular band. In
particular they give no sign test for the entire finite-order
surface, no explicit order at which reversals begin and no
implication of nonexistence of detached components at low orders.

## 6. Reduction at extreme slopes to a stable-section derivative

The selected-axis question on a compact angular band has a separate
limiting test at the remaining slopes. Let \(\Phi\) be the stable
shot residual, oriented as **actual minus stable** \(U_s\) at a
late incoming cut in the [stable graph construction](../../../TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
Use the same left jets, and let
\[
             \mathcal D_w=d\Phi(v_w)
                  =(p\partial_p+D\partial_D)\Phi .
\]
This varies the angular constant. The [proved signed-direction test](../../../FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section)
instead keeps \(K\) fixed, so does not settle this sign.

* Positivity of \(\mathcal D_w\) at all regular stable shots on a
  compact angular band suffices for the selected-axis inequality
  there at all sufficiently high orders.
* A strict negative value at a nonconstant regular stable shot
  gives selected-axis reversals at that same \(K\) at all
  sufficiently high orders.
* On each compact angular band, \(\mathcal D_w>0\) near **both**
  ends of the stable section, so the unresolved strict test is on
  a compact part away from those ends. No order threshold or
  explicit size of these neighborhoods is asserted.

Indeed any selected-axis failure sequence on the band with
\(n\to\infty\) has bounded slope deficit after taking a subsequence,
by §5 and the [slope bound](../../../FIXED_K_TAIL.md). In the
orientation \(\kappa_R\ge\kappa_L\) its left data thus tend along
a subsequence to a stable shot, excluding the affine double end.
For the [extreme matching equation](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
\[
                 F_n=\Phi+\exp(-(n+1)\pi/k)c_n
\]
the \(C^1\) convergence \(F_n\to\Phi\) includes \(K\). At those
non-affine roots the sign of \(dF_n(v_w)\) is the sign of
\(-W_R\dot I_L\). To verify the orientation, before eliminating
length \(l\) in proper distance write
\[
  P_*=\Phi+e^{-\gamma l}c(l),\qquad A_*=\text{actual minus required angle}.
\]
Here the inputs are suppressed. See
[the finite passage and length tests](../../../TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme).
The positive limit of \(c\), \(\partial_l c=o(1)\) and
\(\partial_l A_*\to\omega>0\) imply \(\partial_l P_*<0\).
On actual shots \(P_*=0\). On \(A_*=0\) the first equation becomes
\(F_n\). Therefore at a match
\[
 d(A_*|_{P_*=0})=-\frac{\partial_l A_*}{\partial_l P_*}\,dF_n .
\]
The angle change after dividing the mode differs at most by
a locally constant half-turn before the increasing end-angle
change, so (10) gives the asserted sign. This proves sufficiency.

Conversely near a nonconstant stable shot the same finite passage
construction applies locally. One takes the incoming cut on the
given shot sufficiently late, where the stable contraction applies.
The terminal section is the regular affine end used in that
construction. The initial finite segment and the terminal analytic
germ persist and the estimates are local, so the same tests and
derivative convergence hold on a small box about that shot, as in
[the local limits](../../../FIXED_AXIS.md#3-isolating-the-limits-and-counting-the-sequences).
The fixed-\(K\) initial gradient is nonzero by
[stable transversality](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness).
The implicit function theorem gives finite profiles at that \(K\)
converging to the shot with \(dF_n\to d\Phi\). They are non-affine
and \(\log(\kappa_R/\kappa_L)=(n+1)\pi/k+O(1)\).
This proves the second assertion.

At the constant shot \(g=m,\ p=2m(1-m)\) the
[constant-shot derivative](../../../FIXED_AXIS.md#4-where-there-is-one-graph)
is a positive multiple of
\[
                (6m-2)\,d\log(g^2p)+dK/(gp^2).
\]
This is positive on \(v_w\), and also separately on the two pure
logarithmic \(p,D\) directions. The limiting ratio of the latter
\(D\)-response to the radial one here is \((1-2m)/(1-m)\).

For the other end take any sequence of nonconstant stable shots
approaching the double-end jet at varying \(K\) in the compact band.
Approximate each by the finite profiles just constructed, retaining
its own \(K\). Take the orders tending to infinity fast enough that
the errors in jets and in **unit normals** tend to zero. Here use the
Euclidean norm of covectors in the common \((X,H,T)\) coordinates,
with orientation fixed by \(F_n,\Phi\). The finite profiles have
\(\kappa_R\ge\kappa_L\). Their slope deficits must diverge, since
otherwise the [compactness at a positive extreme](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
would exclude the double end as a left limit. Hence §5 applies.
Its oriented finite normals approach
\[
               \frac{(-1,0,\alpha)}{\sqrt{1+\alpha^2}} .
\]
Indeed the two tangents are \((X',H',0)\) with \(X'/H'\to0\)
and \((\alpha,\partial_T H_d,1)+o(1)\), by (13)–(14). The sign
is fixed because \(dF_n(v_w)>0\) by the orientation already
proved and §5. The same limit law now holds for the oriented stable
normals. It gives strictly positive evaluations on \(v_w\) and on
the two pure logarithmic directions near this end too, with ratio
(6). Together with compactness of the stable section with the
double end adjoined, this proves the third assertion. A zero of
the remaining limiting derivative alone need not establish a
finite-order failure.
