# Which two moments can detect detachment?

Work in the ordered negative cosmological constant problem, with
\(K\in(0,K_*),\ K_*=32/729\), free axis slopes and non-affine regular
profiles. All results below are written proofs, outside Lean.

* The [original two moments](support.md) **do vanish together**.
  For every sufficiently large order there are at least \(n/2-O(1)\)
  distinct nondegenerate local **maxima** of \(K/P_L^3\) with
  \(P_L<P_R\) on the Kerr-attached family, and as many saddles.
  Thus even testing the second derivative at the original stationary
  points will encounter genuine local maxima.
* A modified pair uses the signed coordinate of the
  [stable section](../../../FULL_PROJECTION.md) on the two **finite**
  axes. It gives an adaptive endpoint test at every order. The choice
  uses the larger absolute signed coordinate, which need not be
  assumed to agree with either ordering of the slopes.
* On each compact interior angular band we prove the new pair
  cannot vanish on the selected profiles at all sufficiently high
  orders. The proof includes extreme slope ratios. At a zero of the
  first expression the second has a strict sign given in (6).
  No effective order threshold or conclusion for all finite orders
  follows.

## 1. Two necessary equations with an adaptive choice of axis

Set \(T=\log K,\ L_*=\log(K_*/K)\). Use the upper root
\[
 K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,
 \qquad U_A=\log(2m^3(1-m)).
\]
For **each** axis use \(g=G_i,\ p=P_i,\ U=\log(g^2p),\ h=-\log p/2\).
Let \(\widehat g\) be the unique affine jet with this \(U,T\), as in
[the signed coordinates](../../../D_TURNS.md). Equivalently,
\[
 K\widehat g^3=4(1-\widehat g)e^U(e^U-\widehat g^3),
 \qquad 0<\widehat g<\min(1,e^{U/3}) .
\]
Use
\[
 h_f=\log\widehat g-U/2,\quad w=h_f-h,\quad V=U_A-U,\quad c=w/V .
\]
Here \(c\) is an axis coordinate. The normalization of the geometry
is unchanged. The sign of \(c\) is the inward sign of \(W=G'''/G\)
by the affine jet equation.

**Finite-axis bounds.** We have \(V>0\). In fact on the entire profile
the potential
\[
 D(U,h)=6e^{U/2+h}+e^{-U/2-3h}+K e^{-U/2+3h}-4
       \ \ge\ (6m-2)(U-U_A)
\]
is strictly convex and the right side is its tangent plane at the
upper homogeneous state. At a maximum of \(U\), even at a regular
axis, \(D=(QU_x)_x\le0\). Equality with \(U=U_A\) forces the
homogeneous jet. For an interior maximum the energy equation also
forces \(h_x=0\). Interior uniqueness or regular germ uniqueness at
an axis then gives a constant solution, excluded here.

On a hypothetical detached component approaching \(K=0\), the
[boundary exclusion](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant)
gives \(p\asymp 1,\ g\asymp K\) at each end. Thus \(e^U\asymp K^2\),
\(V=2L_*+O(1)\), and \(\widehat g\asymp K\). Indeed
\[
 \widehat g^3/e^U=4(1-\widehat g)e^U/(K+4(1-\widehat g)e^U)
\]
and \(\widehat g\to0\). It follows that \(|c|=O(1/L_*)\).

**The test.** Select the left presentation by
\(|c_L|\ge|c_R|\), allowing ties. In the following quantities
\(U,h,V,w,c\) refer to the left. Define
\[
 \lambda=h_{f,U}+c,\qquad \mu=h_{f,T}-c U_A'(T).
\]
For computation set \(B_0=e^U,\ Z=\widehat g^3\),
\(D_0=3B_0+\widehat g(B_0-Z)/(1-\widehat g)\). Then
\[
 h_{f,U}=(2B_0-Z)/D_0-1/2,\quad
 h_{f,T}=-(B_0-Z)/D_0,\quad U_A'=-(1-2m)/(3m-1).
\]

Take the [opposite-end field](support.md#the-test) from the right,
keeping \(K,U_R\) and the right slope fixed, with \(\dot h_R=1\).
Use the same convention as that note, with right slope one. The
left return can be singular under variation. Put
\[
 A=\dot k_L,\quad B=\dot\ell,\quad C=\sqrt3\,k_L\dot\tau_L.
\]
The two volume moments determine \(A,B\) by
\(k_L B=6(\ell M_0-M_1),\ A=-6M_0-(6g-2)B\).
For **each real \(\alpha<1\)**, any detached component together
with its reflection must contain a selected profile satisfying
\[
 \boxed{\begin{aligned}
  A-2C\lambda&=0,\\
  2B+2A+C+6 C\left(\mu-\alpha w/L_*\right)&=0.
 \end{aligned}}                                                   \tag{1}
\]
These are still just two linear constraints on the same three
measurements. Only the coefficients depend on the profile.

Indeed maximize \(|c_L|L_*^\alpha\) on the component and its
reflection. It tends to zero at \(K=0\), so the maximum exists
by [fixed-order compactness](../../../COMPACTNESS.md) and the
closedness argument in [the support proof](support.md#a-supporting-plane-in-the-initial-jets).
It is positive and the selected inequality holds there. At this
maximum either the matching differential vanishes, or the objective
is stationary on the matching surface. In left shooting coordinates
the [cap variation](variation.md#all-three-derivatives-from-one-opposite-end-field)
and the objective differential read
\[
 \begin{aligned}
 2\sqrt3\,k_R\,d\tau_R &=-A\,dU+2C\,dh+(2B+2A+C)\,dT/3,\\
 w\,d\log(|c_L|L_*^\alpha)
    &=\lambda\,dU-dh+(\mu-\alpha w/L_*)\,dT .
 \end{aligned}                                                    \tag{2}
\]
The first covector must be \(-2C\) times the second. This proves
(1), including the case \(C=0\), which would force \(A=B=0\)
and a zero full matching differential.

Where \(C\ne0\) the matched sheet is a graph in \(U,T\). The
first row of (1) is stationarity of \(|c_L|\) at fixed \(K\).
At such points set
\[
 R_* = L_*\,\partial_T\log|c_L|
     = \frac{L_*}{6Cw}\left(2B+2A+C+6C\mu\right).                 \tag{3}
\]
The derivative can use **any** matched tangent with \(dT=1\).
Thus in the absence of a zero full gradient, a detached component
and its reflection must realize **every** value \(R_*<1\) on
the selected fixed-level stationary set. In particular, it suffices
to show \(R_*\le0\) there and exclude zero full gradients there.
One may also target a single value, for example \(\alpha=1/2\).
The tangent in the first row of (1) varies \(U\) holding \(K,c_L\)
fixed. This is exactly the derivative already certified on the
nonconstant limiting stable section.

## 2. Why the unmodified moments cannot be excluded

Write \(H_i=h_i+T/6\). The two original conditions are
\(A=B=0\), equivalent where \(d\tau_R\ne0\) to stationarity
of \(H_L\) on the sheet by (2). Indeed \(6H_L=\log(K/P_L^3)\).
At such a point \(C\ne0\).

Use the central charts of [the multiplicity proof](../../../ADS_RAY_MULTIPLICITY.md#1-central-phase-as-a-free-parameter)
with lifted indices \(j_L+j_R=n+1\), angle \(0\le\theta\le2\pi\)
and both \(j_R, j_L-j_R\) tending to infinity. On a small closed
angular band about
\[
      m_0=3/7,\qquad K_0=3456/117649,\qquad T_0=\log K_0,
\]
the double end has
\[
 H_d(T)=T/6-\log(1-m),\qquad
 H_d'(T)=\frac{7m-3}{6(3-4m)(3m-1)} .
\]
Since \(dT/dm<0\), the stationary point at \(T_0\) is a strict
nondegenerate maximum.

Set \(d=\pi\gamma/\omega,\ \gamma=\sqrt{3m-1},
\omega=\sqrt{25-35m}/2,\ e=e_n(T)=\exp(-(n+1)d/2)\).
The [central expansion](limit_sign.md#1-the-two-independent-jet-coordinates)
and [periodic factor](../../../ADS_FOLDS.md#2-shape-of-the-limiting-periodic-factor)
give uniformly on the band
\[
 H_L=H_d(T)+\sigma e\big(\mathcal B_T(\theta)+o_{C^2_\theta}(1)\big),
 \qquad \sigma=(-1)^{j_L}.                                      \tag{4}
\]
The positive factor \(\mathcal B_T\) has four simple critical
points on the open angle interval and none at its ends. The
matching differential is nonzero by the [section argument](limit_sign.md#2-the-cap-angle-is-a-regular-equation-on-these-charts).

For clarity, the mixed derivative estimates we use are
\[
 \partial_T^i\partial_\theta^j(H_L-H_d)=O(n^i e),
              \qquad i+j\le2.                                  \tag{5}
\]
To obtain them center at each real \(T\) and use the
[complex wing estimates](../../../ADS_FOLDS.md#complex-parameter-bounds-for-the-two-wings)
with a complex \(T\) disk of radius \(b/(n+1)\), \(b>0\) small,
and fixed small disks for the phase and solved variables.
Indeed the real reference times are \(O(n+1)\), so the changes
in \(\gamma,\omega\) times those times are \(O(b)\). This
preserves the comparisons of scalar weights, bounded imaginary
rotation angles, contraction bounds and uniform implicit inverse
in that proof. Its [terminal estimate](../../../ADS_FOLDS.md#size-at-the-left-terminal-section)
then gives \(H_L-H_d(T)=O(e)\) on the disks, with the size \(e\)
frozen at the real center. Here one must subtract the **varying**
double end, since it changes by much more than \(e\). Cauchy
estimates give (5). Uniformity of (4) also follows by taking
convergent subsequences of the real centers and using the compact
band estimates of the multiplicity proof.

At each angle the equation \(\partial_T H_L=0\) has a unique
solution in the band by (5) and \(H_d''<0\) there, after shrinking
the band once. Its displacement is \(O(ne_n(T_0))\), by applying
the mean value theorem at \(T_0\). On this graph
\(e/e_n(T_0)\to1\) uniformly. The first angle derivative is
\(H_{L,\theta}\) and the second is
\[
 H_{L,\theta\theta}-H_{L,T\theta}^2/H_{L,TT}.
\]
The correction is \(O(n^2e^2)=o(e)\). Therefore the reduced first
and second derivatives divided by \(e_n(T_0)\) tend to the first
and second derivatives of \(\sigma\mathcal B_{T_0}\). There are
two nondegenerate maxima and two nondegenerate saddles of the
full two-variable function on each such chart.

To enforce \(P_L<P_R\), take \(j_R\) odd. Put
\(E_i=\exp(-\gamma T_i)\) with \(T_i\) the passage lengths.
The [axis amplitude formula](../../../ADS_RAY_MULTIPLICITY.md#2-the-first-mode-amplitude)
applied to the right end gives
\(\lambda_R=G_{xx,R}\asymp -E_R\) in the sense of a negative
quantity of magnitude comparable to \(E_R\), since
\(\delta\asymp\sqrt{E_R}\) and the regular mode transfer is invertible.
The [endpoint expansion](../../../ADS_ENDPOINTS.md#2-the-two-endpoints)
gives \(U_R-U_d=O(E_R^2)\).
The derivative of \(\lambda\) in \(h\) at fixed \(U,K\) is strictly
positive at the double end by the affine jet formula. Hence
\(H_R-H_d\) is negative of size \(E_R\), whereas
\(H_L-H_d=O(e)=o(E_R)\). Thus \(H_L>H_R\), as required.

One sufficiently large constant lower bound on both \(j_R\) and
\(j_L-j_R\) suffices by the sequential estimates. There are
\(n/4+O(1)\) such pairs with odd \(j_R\). Their open charts are
disjoint on profiles and lie on the Kerr-attached component by
[the central construction](../../../ADS_RAY_MULTIPLICITY.md#1-central-phase-as-a-free-parameter).
The count is on the sign with positive right mode. If the pressure
ordering is dropped, the same count holds on the other sign using
even \(j_R\). This proves the first assertion of the note. In
particular a criterion involving only the local two-moment and
second-derivative tests at the old objective encounters examples on
the known family. The adaptive choice in §1 discards these examples
since \(|c_L|/|c_R|\to0\).

## 3. The adaptive obstruction at high orders

**Theorem.** On any fixed compact subinterval of \((0,K_*)\), at
all sufficiently high orders, the first equation of (1) and
\(|c_L|\ge|c_R|\) imply \(C\ne0\) and
\[
 \boxed{\displaystyle
  \partial_T\log|c_L|=\tfrac12(n+1)d'(T)+O(1)<0 .}              \tag{6}
\]
Here \(d'\) denotes the derivative with respect to \(T\) of
\(d=\pi\gamma/\omega\), strictly negative and bounded away from
zero on the band. This excludes (1) for every \(0\le\alpha<1\).
In particular the unweighted choice \(\alpha=0\) already works
in this regime. The estimate concerns the new objective and does
not give the sign of either original integral response.

To prove the result consider any sequence of selected profiles
satisfying the first equation with \(n\to\infty\). Pass to a
convergent subsequence of \(K\). Write \(r=\log(k_R/k_L)\) and
\(a_n=(n+1)d\). By [the slope bound](../../../FIXED_K_TAIL.md)
and the compact-band charts there are three cases after passing
to a further subsequence.

### Both passage lengths diverge

If \(a_n-|r|\to+\infty\), both axes tend to the affine double
end. In particular \(V_i\to U_A-U_d>0\) up to the small change in
\(K\). The inward second derivatives \(\lambda_i=G_{xx,i}\) at
unit slope satisfy
\[
 c_i=-(1+o(1))\lambda_i/(c_d(U_A-U_d)),
 \qquad c_d=\partial_h\lambda|_{U,K,\mathrm{double}}>0 .
\]
This follows by factoring out \(h_i-h_f\) in the jet equation.
Use the notation of [the central derivative computation](limit_sign.md#52-orientation-in-the-left-jet-plane).
In particular \(t\) denotes the increasing scattering angle,
\(b=\rho\sin 2t\), \(k=\omega/\gamma\),
\(d_0=\sqrt{1-\rho^2}/k\), and \(z=E_R/E_L\).
The amplitude formula and the ratio of the two central column
norms give
\[
 \frac{|c_L|^2}{|c_R|^2}
   =(1+o(1))\frac{1+b}{z(1-b)} .
\]
The selection thus gives \(z\le(1+b)/(1-b)+o(1)\), in particular
\(E_L\asymp E_L+E_R\). The estimates in (11)–(13) of that
computation apply with this bounded ratio. Specifically,
for the positive amplitude factor \(v\) in that calculation,
\[
 (\log v)'=\frac{1}{1+b}
       \left(\rho\cos 2t-d_0+\frac{d_0 z}{(1-b)(1+z)}\right)+o(1).
\]
Here the prime holds \(K\) fixed. The parentheses divided by
\(d_0\) are at most
\[
 \frac1\pi-1+\frac{11}{18}+o(1)<0,
\]
using \(|\rho|<1/10\), \(|\rho|/d_0<1/\pi\) and
\(z/(1+z)\le(1+b)/2+o(1)\). Consequently \(|H_L'|\) is comparable
to \(E_L\), whereas \(U_L'=O(E_L^2)\). Since
\[
 V_L c_L'=(h_{f,U}+c_L) U_L'-H_L',
\]
the derivative of \(c_L\) is nonzero along this fixed-\(K\) curve.
The fixed-\(K\) angle differential is nonzero by
[the section argument](limit_sign.md#2-the-cap-angle-is-a-regular-equation-on-these-charts).
Thus its kernel line cannot be the line of fixed \(c_L\), in
contradiction to the first equation of (1).

### Only the left slope is exponentially larger

Suppose \(-r=a_n+O(1)\). The right axis approaches a stable
shot different from the affine double end and the left axis
approaches the double end, by
[the extreme charts](../../../TAIL_STABILIZATION.md#1-limit-data-at-the-smaller-axis).
The comparison remains strong even when the right stable shot is
the homogeneous one. Namely,
\[
      |\lambda_L|\le C_0 e^{-a_n/2}|\lambda_R| .
\]
To see this, on a fixed incoming cut from the right the mode
vector is bounded by a constant times \(|\lambda_R|\) by
the regular germ and linear mode transport. The long central
transfer has norm \(O(e^{-a_n/2})\) by the
[divided phase estimate](../../../TAIL_STABILIZATION.md#a-phase-test-valid-on-the-affine-locus)
and the length formula. At the left outer section the regular end
vector has a nonzero linear coefficient in \(\lambda_L\). All
constants are uniform along the chosen subsequence. Now
\(|c_L|\le C_1|\lambda_L|\) since \(V_L\) stays bounded below.
Also \(|\lambda_R|\le C_2|c_R|\) by the affine factorization
and boundedness of \(V_R\) on the compact incoming data. Thus the
selection is impossible for large orders.

### Only the right slope is exponentially larger

Suppose \(r=a_n+O(1)\). At the left end the exact finite tests
of [the band theorem](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
are
\[
  F_n=\Phi+\varepsilon_n b_n=0,\qquad
  \varepsilon_n=e^{-a_n},\qquad b_n\to b_\infty>0
               \quad\text{in }C^1 .
\]
The tests include the \(T\)-derivative. Here \(b_n\) denotes the
coefficient called \(c_n\) in that theorem. On non-affine matches
\(dF_n\) and \(d\tau_R\) are proportional with nonzero multiplier
by [elimination of the passage length](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
If the limiting stable shot is nonconstant,
\(\Phi_U+(h_{f,U}+c_L)\Phi_h\ne0\) by
[stable transversality](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness).
The first row of (1) is then impossible by convergence.
The double end is excluded as a limit at the incoming axis.

There remains the homogeneous stable shot. The first row of (1)
can vanish nearby, so we need both first derivatives.
Use \((V,w,T)\) as coordinates. At that shot
\(\Phi_V=-\Phi_U<0\), and the limiting graph has the form
\[
 V_\infty(w,T)=\beta(T)w^2+O(w^3),\qquad \beta>0,
\]
by [strict quadratic contact](../../../D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
Indeed \(w=-(h-h_A)+O((h-h_A)^2)\) on this graph.
The exact graph is
\[
 V_n(w,T)=V_\infty(w,T)+\varepsilon_n b_n^*(w,T),
             \qquad b_n^*\longrightarrow b_\infty^*>0
                   \quad\text{in }C^1.                          \tag{7}
\]
For detail, \(F_n\to\Phi\) in \(C^1\) because
\(\varepsilon_n'=O(n\varepsilon_n)\) and the band is compact.
The simple graph converges in \(C^1\). Dividing the equation
by the mean \(-\Phi_V\) between the two graph values gives
(7) with \(b_n^*\) the quotient of \(b_n(V_n,w,T)\) by this
positive mean. No estimate on derivatives of an unspecified
small remainder is needed.

At a fixed-level stationary point of \(c_L=w/V_n\),
\(w V_{n,w}=V_n\). This follows from the first row of (1)
since the fixed-level test is a submersion. In particular
\(V_{n,w}=V_n/w\ne0\), and therefore the angle derivative
in \(h\) at fixed \(U,T\) is nonzero, giving \(C\ne0\).
Substitution of (7) gives
\[
  \beta w^2=\varepsilon_n b_n^*+O(|w|^3+\varepsilon_n|w|),
  \quad |w|\asymp\sqrt{\varepsilon_n},
  \quad V_n=2\varepsilon_n b_n^*+O(\varepsilon_n^{3/2}).
\]
On the graph take the \(T\) derivative at fixed \(w\). The limiting
graph is analytic with a double zero at every \(T\), so
\(\partial_T V_\infty=O(w^2)\). Therefore
\[
 \partial_T\log |c_L|=
  -\frac{\partial_T V_n}{V_n}
  =\frac{(n+1)d'\varepsilon_n b_n^*+O(\varepsilon_n)}
         {2\varepsilon_n b_n^*+O(\varepsilon_n^{3/2})}.
\]
This proves (6). The compactness arguments are sequential on a
fixed compact interior band, with uniform estimates on the local
boxes. The same reasoning thus supplies the uniform \(O(1)\)
there. It gives no uniform bound as \(K\) tends to either endpoint.

## 4. A local curvature formula for the original objective

For completeness an exact integral can evaluate the curvature at
any zero of the original pair \(A=B=0\), without second-order
shooting. Rescale to left-to-right volume on \([0,1]\), with slopes
\(a,b\). Keep the notation \(\chi\) for the field from the right
with \(\dot h_R=1\). Here it can have a logarithm at the left.
Write \(C_0=\sqrt3 a\,\partial_\chi\tau_L\) in this normalization.
For variations \(v\), write \((Q_v,U_v,h_v,T_v)\) for their
fields, \(g_v,l_v,j_v\) for their variations of
\(\log G,\log(P/G),\log(K/(GP^2))\), respectively, and
\(E(v,w)=U_v'U_w'/2+6h_v'h_w'\), with primes in volume. Define
\[
 \mathcal C(\chi,v,v)=\int_0^1
 \left[6Gg_\chi g_v^2+(P/G)l_\chi l_v^2+
 \frac{K}{GP^2} j_\chi j_v^2-Q_\chi E(v,v)-2Q_v E(\chi,v)\right]dx.
\]
For \(C_0\ne0\) on the matched graph in \(U_L,T\) one has
\[
       \operatorname{Hess} H_L[v,v]=-\mathcal C(\chi,v,v)/(2C_0).
\]
For \(C_0=0\), on the full left shooting space \((U_L,h_L,T)\)
one has \(2\sqrt3 b\,\operatorname{Hess}\tau_R[v,v]
=\mathcal C(\chi,v,v)\). All first variations \(v\) in these
formulas are regular to first order at both ends.

Here are the endpoint details adapting the
[third action differential](../../../INTERIOR_SUPPORT.md#2-the-cubic-integral).
Since \(A=B=0\), both normalized slopes have zero \(\chi\)
variation. Also \(U_\chi\) has zero endpoint values by the
[two-cap identity](../../../ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface)
since \(T_\chi=U_{R,\chi}=0\). At the left cap
\(h_\chi=(C_0/(3a))\log x+O(1)\). The differentiated
[cap bounds](support.md#three-weights-for-a-single-potential-variation)
give \(xU_\chi'\to0,\ Q h_\chi'\to C_0/3\).
Thus the integral is convergent, using \(Q_v=O(x)\) there.

Take a curve affine in \(U_L,T\) on the matched graph for
\(C_0\ne0\), or a line in the full shooting space if \(C_0=0\).
In the second case all first variations are regular because (2)
gives \(d\tau_R=0\). Use the fixed test field \(\chi\) in the
action variation on a truncated interval and differentiate twice.
Exactly as in the cited calculation the integral plus the boundary
difference of
\[
 U_\chi' Q_{vv}
 +(Q_\chi'-(Q_\chi U'+Q U_\chi')/2)U_{vv}
 -6(Q_\chi h'+Q h_\chi') h_{vv}
\]
equals the boundary difference of
\[
 U_{vv}'Q_\chi+\big(Q'-Q U'/2\big)_{vv}U_\chi-6(Q h')_{vv} h_\chi .
\]
Here \(T_{vv}=0\) in both cases. The first difference is
\(2 C_0 h_{L,vv}\) from subtracting the left endpoint.
The second difference is \(2\sqrt3 b\,\tau_{R,vv}\)
from the right endpoint. Indeed on the left the regular curve has
\((Qh')_{vv}=O(x)\), even with the logarithmic test,
while on the right \(h_\chi(1)=1\).
At the right endpoint the only possible logarithm in a second
field is in \(h_{vv}\), with coefficient \(\tau_{R,vv}/\sqrt3\),
and its multiplier in the first difference vanishes linearly.
This proves both formulas since \(h_{L,vv}=H_{L,vv}\) and the
matched curve has \(\tau_{R,vv}=0\).

## Checks and limits

Run the algebra checks with Python and SymPy from the project root.

~~~sh
python3 -B research/detached/general/moment_obstruction.py
~~~

The checks cover the algebra of the weights, angular derivatives,
bounds in the scattering comparison and third action differential.
The asymptotics and compactness arguments are written proofs.

An optional floating-point test uses the stored census, SciPy
and Clang C++17.

~~~sh
python3 -B research/detached/general/moment_obstruction.py --probe
~~~

The test seeks one fixed-level maximum of \(|c_L|\) on each
sign at orders 4 and 5 for
\(K=.0001,.001,.004,.010,.016,.024,.032,.036,.040\).
It starts from the largest sampled \(|c_L|\) on the larger-pressure
candidate of that sign at each \(g\). It refines \(g\) by solving
for zero derivative with respect to \(\log g\) at fixed \(K\),
bracketing from positive to negative. For each trial it solves for
\(P_L\) again by nodal shooting and two-double phase refinement.
The [three jet derivatives](../rays.cpp) of the return are taken
at a different stopping section. The angular derivative uses
fixed \(g\) on the match, permitted by (3) at stationarity.

All 36 estimated stationary points had \(|c_L|>|c_R|\) and a
negative angular derivative, ranging from about \(-7.539\) to
\(-0.004873\). For example at \(K=.024\) the estimates are

| Order | \(c_L\) | \(c_R\) | \(\partial_T\log\lvert c_L\rvert\) |
|---:|---:|---:|---:|
| 4 | −3.841330 | 0.001278 | −1.447040 |
| 4 | 3.717840 | −0.001289 | −1.455097 |
| 5 | −6.903743 | −0.000394 | −1.688471 |
| 5 | 6.782231 | 0.000395 | −1.697870 |

The search has no interval error enclosures and could miss other
stationary points or a whole detached component. A finite-order
exclusion of (1) over the unresolved angular range is open.
