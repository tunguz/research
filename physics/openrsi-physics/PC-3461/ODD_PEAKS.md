# Thirteen angular maxima on odd-order surfaces

Use the normalization of [the local classification](BIFURCATION.md)
and order the axes. Write \(K_n\) for the homogeneous resonance
and \(M_n\) for the supremum over **all** non-affine profiles of order \(n\).

**Theorem.** For every odd \(n\) from 1 through 25 there is a
reflection-fixed non-affine profile of negative sign at a value \(C_n\)
with
\[
                   K_n<C_n<K_{n+1},\qquad C_n\le M_n .
\]
It is a nondegenerate strict local maximum of \(K\) on the full
two-dimensional solution surface. On that surface a small neighborhood
contains one circle of the fiber just below \(C_n\), one point at \(C_n\)
and nothing just above it. Each such circle is a whole connected
component of the ordered fiber. Reflection fixes exactly two points
on it. The local argument alone leaves other components possible.

The numbers below approximate \(C_n\) to within \(2\cdot10^{-19}\).
The last columns give approximate second derivatives in the two
tangent directions defined in §2, with each left amplitude derivative
normalized to one. The signs use interval enclosures.

| \(n\) | \(C_n\) | Symmetric | Antisymmetric |
|---:|---:|---:|---:|
| 1 | 0.0384916351357525703 | -1.3108e-5 | -0.0022499 |
| 3 | 0.0427656803818467404 | -6.8131e-8 | -5.9979e-5 |
| 5 | 0.0435243652327894866 | -1.7401e-9 | -5.4878e-6 |
| 7 | 0.0437393847008362702 | -1.0232e-10 | -9.0054e-7 |
| 9 | 0.0438187673067775402 | -1.0108e-11 | -2.0921e-7 |
| 11 | 0.0438535262956886775 | -1.4252e-12 | -6.1330e-8 |
| 13 | 0.0438706822485878771 | -2.6057e-13 | -2.1253e-8 |
| 15 | 0.0438799374272804670 | -5.8095e-14 | -8.3572e-9 |
| 17 | 0.0438852858080236867 | -1.5148e-14 | -3.6287e-9 |
| 19 | 0.0438885507276987657 | -4.4838e-15 | -1.7065e-9 |
| 21 | 0.0438906350572499105 | -1.4739e-15 | -8.5708e-10 |
| 23 | 0.0438920162186234271 | -5.2911e-16 | -4.5484e-10 |
| 25 | 0.0438929607321120145 | -2.0477e-16 | -2.5297e-10 |

This supplies specific angular transitions at finite odd orders.
The [subsequent global proofs](FINITE_PROGRESS.md) identify
\(C_n=M_n\) in all thirteen cases and exclude competing components
near these peaks. They also give a unique maximum at every higher
odd order. The calculation below supplies the local input.

## 1. Matching at a regular interior point

Let \(t\) be distance in the volume coordinate from the chosen end,
increasing inward from 0 to 1 on either half of \([-1,1]\).
Choose four numbers \(z=(g,u,a,e)\), where \(e\) is the initial inward
value of \(G'''/G\). Use the divided variables
\(w=G'''/(eG)\), \(Y=G''/e\), retained as unknowns also at \(e=0\).
The [original equations](MATCHING.md) give
\[
 Q''=6G-2,\qquad G''=eY,\qquad Y'=Gw,\qquad
 Qw'+3Q'w=-10Y .
\]
The initial data \((G,G',Q,Q',w,Y)\) are
\((g,u,0,a,1,-3a/10)\) with \(a>0\).
The regular series is unique by the recursion in §3.
In this gauge the initial \(P\) and conserved quantity are
\[
 P_0=au+2g(1-g),\qquad
 K=2gP_0[-3a^3e/10+2(1-g)(P_0-g)] .
\]
This follows by passing to unit slope \(t/a\), \(Q/a^2\), which
replaces \(G''(0)\) by \(a^2G''(0)\). On a regular solution \(P\)
stays positive if \(P_0>0\) and \(K>0\). At any interior zero
the expanded conservation law would give \(K=-GQ(P')^2\le0\).

At \(t=1\) take the two vectors
\[
 E=(Q',G',w),\qquad T=(Q,G,eY).
\]
For nonzero amplitudes let \(S=(E_1,E_2,eE_3)\).
Gluing requires exactly \(S_L+S_R=0\), \(T_L-T_R=0\).
Indeed the first vector changes sign under reversal and the second
does not. Together they match the six interior ODE data. Ordinary
uniqueness at \(Q>0\) gives a smooth profile with the same \(K\) on
both halves. At identical left and right data the gluing condition
is \(E=0\), which continues through the divided problem at zero
amplitude. For odd \(n\) the seed there has
\[
 b=10/(3(n+3)(n+4)-8),\qquad z=((1-b)/3,0,2b,0)
\]
by the regular Jacobi mode with odd parity.

## 2. Certifying a maximum in both directions

Gradients of scalar functions are columns. Split \(DE=[A\mid b_E]\),
where \(A\) consists of the first three columns, and put
\[
 d=(-A^{-1} b_E,1),\quad A^\top\mu=\nabla_{1:3}K,\qquad
 H=D^2K-\sum_{i=1}^3\mu_iD^2E_i .
\]
Use the following four equations in four unknowns
\[
 F=(E,\nabla K\cdot d)=0,\qquad
 DF=\begin{pmatrix}DE\\ (Hd)^\top\end{pmatrix}.
\]
The last row follows by differentiating \(DE\,d=0,\ d_4=1\).
The computed intervals make \(A\) invertible throughout the box.
At a root, \(\nabla K=DE^\top\mu\).
The first three columns of \(DT\) also form an invertible matrix.
Let \(v\) span its full four-column kernel with \(v_4=1\).

At the matched pair the two constraints have independent rank three
on the equal and opposite variations respectively. The local surface
is smooth with basis \((d,d),(v,-v)\). For its objective use
\((K_L+K_R)/2\), equal to \(K\) on that surface. A multiplier for
\((S_L+S_R)/2\) is \((\mu_1,\mu_2,\mu_3/e)\) and that for \(T_L-T_R\)
is zero. Hence the restricted gradient vanishes and the Hessian is
diagonal by reflection. Its entries are
\[
 d^\top H d,\qquad
 v^\top H v-2\mu_3\,DE_3 v/e .
\]
The correction comes from the product \(ew\). It vanishes on the
first vector since \(DE\,d=0\). Testing just the first entry would
not exclude a saddle.

Working on the fixed interval removes the affine coordinate freedom.
One can also use the unit-slope triples of [the geometric classification](NEGATIVE.md).
A tangent fixing \((g,P_0,K)\) fixes the regular left germ in that
gauge and then the whole interior by linearized uniqueness. The
other axis is a simple zero at length \(2/a\), so its length is
stationary too, and both sets of initial data are stationary.
Compactness at fixed order and \(K\) bounded below identifies the
profile topology with the triple topology locally. Thus no extra
directions are lost in the shooting coordinates.

The Morse lemma gives the stated local fibers. A small surrounding
boundary is strictly below \(C_n\), so sufficiently close levels
cannot leave the neighborhood. This proves the component assertion.
The reflection-fixed curve through the maximum has nonzero negative
second derivative. It meets each small circle twice, with the two
complementary arcs exchanged, giving a closed interval on the
spherical cover after reflection.

## 3. Validated evolution, including second derivatives

[The verifier](verify_odd_peaks.py) divides the distance into
successive steps of length \(s\), expanding in a variable \(\xi\)
from 0 to 1 on each. The initial linear coefficients of \(G,Q\)
are \(sG',sQ'\). Subscripts below denote ordinary power series
coefficients. With \(\epsilon=1\) on the initial step and 0 elsewhere,
and \(m=j+1+\epsilon\), use
\[
\begin{aligned}
 G_{j+2}&=s^2eY_j/((j+1)(j+2)),\\
 Q_{j+2}&=s^2(6G_j-2\mathbf1_{j=0})/((j+1)(j+2)),\\
 Y_{j+1}&=s(Gw)_j/(j+1),\\
 w_{j+1}&=-\frac{10sY_{j+\epsilon}
             +\sum_{k=1+\epsilon}^{m}(m+2k)Q_kw_{m-k}}
             {(m+2\epsilon)Q_\epsilon}.
\end{aligned}
\]
All denominators are separated from zero. Retain \(Y,w\) through
degree \(N\), \(G\) through \(N+2\), \(Q\) through \(N+4\).
All coefficients are jets through second order in the four initial
data. Use the submultiplicative norm
\[
 |v|+\sigma\sum_i|v_i|+\tfrac12\sigma^2\sum_{i,j}|v_{ij}|,
                      \qquad \sigma=2^{-16}.
\]
Submultiplicativity follows by the product rule. Bounds for the
value, gradient and Hessian from a norm error \(D\) are
\(D,D/\sigma,2D/\sigma^2\), respectively.

Here are the tail tests explicitly. Use the same letters for arrays
of upper bounds for the norms of retained coefficients in the next
display. Write \(|A|_1=\sum A_i\) and
\([AB]_{\ge k}=\sum_{i+j\ge k}A_iB_j\), using only those arrays.
Seek strict upper bounds \(d_y,d_w\) on the two missing sums. Put
\[
 d_{g'}=s\|e\|d_y/(N+2),\quad d_g=sd_{g'}/(N+3),\quad
 d_{q'}=6sd_g/(N+4),\quad d_q=sd_{q'}/(N+5).
\]
The primes are derivatives in the original inward variable.
With \(p=N+1+3\epsilon\), put
\(A_k=Q_k(1+2(k-\epsilon)/p)\) for \(k>\epsilon\), zero otherwise,
and \(c=\|1/Q_\epsilon\|\) using the actual reciprocal jet.
The two strict tests are
\[
\begin{aligned}
 d_y&>\frac{s}{N+1}
 \left([Gw]_{\ge N}+|G|_1d_w+d_g(|w|_1+d_w)\right),\\
 d_w&>c\left\{\frac{10s}p\left((1-\epsilon)Y_N+d_y\right)
       +[Aw]_{\ge N+1+\epsilon}+|A|_1d_w
       +(d_q+2sd_{q'}/p)(|w|_1+d_w)\right\}.
\end{aligned}
\]
These follow by summing the recursion and taking absolute values.
For every new \(i>N\) the right hand side for \(Y_i\) uses only
lower indices of \(w\). The \(w_i\) recursion uses at most \(Y_i\)
and lower indices of \(w\). Thus induction on finite partial sums,
first \(Y\) then \(w\), proves the bounds without assuming convergence.
Use suprema over the argument box in these sums. The bounds give
absolute uniform convergence and justify the parameter derivatives.
The ODE holds inside each step by termwise differentiation, with
continuation through a regular step endpoint by uniqueness. The same
argument with complex scalar norms gives holomorphic dependence on
complex parameter boxes on which the tests pass.

For positivity and order, subdivide each unit step and evaluate the
polynomials with their tails by interval Horner evaluation. On the
first step test \(Q/\xi\), whose omitted coefficient sum is unchanged.
Verify \(G>0\) and interior \(Q>0\). Count simple zeros of \(Y\)
by excluding zero or certifying strict monotonicity via \(Y'=Gw\)
and testing both endpoint signs. Each half has \(c_0\) such zeros,
none at the middle. On the full solution \(Y\) is even and \(w\)
is odd. Rolle's theorem applied to \(Y\) and
\((Q^3w)'=-10Q^2Y\), using both axis zeros of \(Q^3w\), gives
exactly \(2c_0-1=n\) interior zeros of \(w\).

## 4. Existence and isolation of each root

The [saved centers](odd_peak_centres.txt) are untrusted Newton
approximations. Take their binary midpoints \(x\) at 448 bits, and
use \(X=x+[-r,r]^4\) with the exact dyadic radii in the verifier.
For the inverse \(C\) of the midpoint matrix of an enclosure of
\(DF(x)\), the tests include
\[
 \det C\ne0,\qquad
       \|CF(x)\|_\infty/r+\|I-C\,DF(X)\|_\infty<1 .
\]
The second norm is the maximum absolute row sum. The map
\(z\mapsto z-CF(z)\) contracts the cube into its interior.
All enclosures of \(K\) on the resulting cubes are strictly between
the respective adjacent resonances. The internal radii are below
\(10^{-26}\). The printed balls include extra rounding for display.

## 5. Connecting two peaks to Kerr

**Additional theorem.** For \(n=1,3\) the negative component attached
to the homogeneous resonance contains the certified peak. It realizes
every \(0<K\le C_n\). At **every** \(K_n<K<C_n\) a connected component
of its ordered fiber contains a cycle and at least two distinct
reflection-fixed profiles. These remain distinct after reflection.
This replaces the unspecified upper neighborhood in the
[earlier two-profile result](BRANCH_TOPOLOGY.md#two-even-solutions-just-above-every-odd-threshold)
by an explicit interval at these orders.

### A continuous family of contraction proofs

[The path verifier](verify_odd_paths.py) interpolates **shooting data**
and checks exact residuals and their derivatives. Set
\(e=e_*(1+t)/2,\ -1\le t\le1\). Two untrusted polynomials \(p(t)\)
in Chebyshev coordinates give predicted \((g,u,a)\).
All their coefficients are read as binary midpoints at 180 bits.

| Order | \(e_*\) | Coefficients | Radius \(r\) | Pieces \(m\) | Nodes per piece \(p_0\) | Maximum test |
|---:|---:|---|---:|---:|---:|---:|
| 1 | \(-3/2\) | [file](odd_path_1.txt) | \(10^{-14}\) | 8 | 26 | \(<0.031\) |
| 3 | \(-15/4\) | [file](odd_path_3.txt) | \(10^{-15}\) | 36 | 31 | \(<0.009\) |

Fix the center \(t_i\) of a piece and put \(t=t_i+s/m\).
For \(Z\in\mathbb C^3\) define
\[
 B(s,Z)=E(p(t)+Z,e(t)).
\]
The complex version of §3 certifies a bound \(M\) for every component
on \(|s|\le4,\ \|Z\|_\infty\le h=0.0005\). It uses rectangular
enclosures containing the specified disks. In particular \(B\)
is holomorphic in this domain. At the real zeros of \(T_{p_0}(s)\)
the real jet solver encloses \(B(s,0)\) and \(D_Z B(s,0)\).
The discrete cosine transform gives interval coefficients of the
respective interpolation polynomials.

The monic nodal polynomial is \(2^{1-p_0}T_{p_0}\).
For \(-1\le s\le1\), the radius available for Cauchy's derivative
estimate is at least 3. Thus the real interpolation remainder is
at most \(2M/6^{p_0}\). For each partial with respect to \(Z\)
the same argument gives \(2M/(h6^{p_0})\). On the real \(r\)-cube
a second derivative in \(Z\) is bounded by \(2M/(h-r)^2\), so each
entry of \(D_Z B\) changes by at most \(6Mr/(h-r)^2\).
The coefficient sums and these errors bound the value and Jacobian
everywhere on the piece.

Let \(C\) be the inverse of the midpoint of the constant Chebyshev
coefficient for the Jacobian. The table bounds
\[
 \|C\|_\infty\sup_s\|B(s,0)\|_\infty/r
   +\sup_{s,\|Z\|_\infty\le r}\|I-CD_ZB(s,Z)\|_\infty .
\]
As this is strictly below one, with \(C\) invertible, there is a unique
solution in each real cube, with invertible first three columns of
\(DE\). It depends analytically on \(t\). Adjacent pieces use the
same predictor and cube on their shared face, so their solutions
coincide. The exact homogeneous seed and the previously certified
peak box both fit strictly inside the prescribed cubes at their
corresponding amplitudes. The two certificates must therefore give
points on the same analytic path.

Regularity persists along the path. The initial quantities
\(g,a,P_0,K\) are positive throughout by interval evaluation on 64
subintervals, with \(K>0.03\). The subset of the path giving regular
profiles of the stated order is open by positivity, simplicity of the
axes and stability of the divided mode count. It contains the seed
and is relatively closed by [compactness](COMPACTNESS.md) at this
order and lower bound on \(K\), since the initial data vary continuously
and uniquely determine each shot. The divided seed is included in this
argument. For negative \(e\) the whole path is non-affine. Together
with [the attached profiles at lower levels](BRANCH_TOPOLOGY.md#components-when-k-varies)
and the non-affine point at \(K_n\) in the same component as the
resonance in the compactified fixed-level graph, this gives the
range assertion. At equality the graph has no other affine vertex,
and both edges at the seed are negative, so the other profiles in
this component are indeed attached.

### Why the second symmetric profile persists

The first three columns of \(DT\) are invertible at the peak.
Their determinant on the path is analytic, hence has only finitely
many zeros on this closed parameter interval. The same holds for
the derivative of the nonconstant \(K\) along the path. At every
intermediate level outside the corresponding finite set, the path
therefore supplies a regular reflection-fixed point. Its fiber is
locally a smooth arc, and its two halves are exchanged by reflection.
The [even-valence argument](BRANCH_TOPOLOGY.md#the-component-and-its-reflection)
gives a second fixed point on that connected component. There are no
affine points at these levels.

For an exceptional intermediate value choose a crossing along the
path from the seed to the peak where \(K\) changes sides. Analyticity
makes the germ strictly monotone there, even if its derivative
vanishes. The invertible first three columns of \(DE\) imply that
all nearby fixed points must lie on this same path. Consequently
the two fixed points for nearby generic levels cannot both approach
the crossing. Take a converging subsequence of the corresponding
compact connected components in Hausdorff distance, using compactness
at positive \(K\). Its limit is a connected subset of the specified
fiber containing the crossing and a distinct second fixed point.
The containing graph has an edge and all valences even, hence has a
cycle. This reasoning asserts no uniqueness of that cycle.

## 6. Reproduction

Use Python 3 with python-flint 0.6.0 and assertions enabled. The
arithmetic relies on Arb real and complex ball enclosures. The
analytic arguments above are outside Lean.

~~~sh
python3 -B verify_odd_peaks.py
python3 -B verify_odd_paths.py
~~~

Both scripts can take a list of the relevant orders. Optional
search commands such as `python3 -B verify_odd_peaks.py --generate 3`
and `python3 -B verify_odd_paths.py --generate 3` print new trial
inputs. The verifiers require no accuracy assumption on the saved
approximations. Changing an input requires replaying the certificate.
