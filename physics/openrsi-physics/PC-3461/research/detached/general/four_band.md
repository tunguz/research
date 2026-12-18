# A wider order-four strip without critical points

Take the ordered interval \([-1,1]\) and
\(n=4,\ \ell=7,\ b=1/16,\ q=15/16,\ m=q/3,\ K_4=45375/1048576\).
Write \(h_s=k_R/(k_R+k_L)\) for the slope fraction and let
\[
 J_{\gamma,c}=\log K-\gamma\log K_{\rm aff}-c\log(h_s(1-h_s)),
 \qquad J=J_{\sqrt2,1}=3F_1/2.
\]
These are the [modified comparisons](tilt_direct.md).

**Theorem.** On the order-four surface at
\[
 K\ \ge\ L=K_4(1-b^2/200)=\frac{92926185}{2147483648}
\]
there is no non-affine stationary point of \(F_1\). There is no
interior local maximum of \(J_{\gamma,c}\) for
\(1\le\gamma\le2,\ c\ge1/2\). The [order-four angular disk and
signed slope counts](../../../EVEN_DISK.md) also hold down to \(L\).
All derivatives here are on the surface, including at the cutoff.

This increases the previous angular width fivefold. The strip still
covers only the upper \(1/51200\) of the angular range. The argument
makes no exclusion below \(L\). A [subsequent extension](four_capture.md)
covers the upper \(1/16384\), including the fixed-level counts.

## 1. From the angular level to a bound on the warp

Use the notation and inequalities of
[ALL_ATTACHMENT §6](../../../ALL_ATTACHMENT.md#6-wider-angular-intervals-at-orders-four-and-six).
In the volume coordinate let \(A=1-x^2,\ G=m(1+bE)\),
\(h=\langle E\rangle,\ N=E-h\), with averages in \(dx/2\).
The [verifier](four_band.py) sets \(w=1/200\) in the bound
\(0\le1-K/K_4\le b^2w\). It repeats the polynomial tests at \(L\),
including \(j_*<220\), and the phase and inverse-mean estimates.
In the [retained entropy matrices](../../../DETACH_FINITE.md)
subtract \(d(3,2,1)\) from the three multipliers as follows.

| \(d\) | Extra phase restriction | Drift bound | Interval visits |
|---:|---|---:|---:|
| 4 | All three original blocks | 10 | 607,332 |
| 28 | \(B_{\rm ph}-b\ge-15/1024\) | \(5/4\) | 472,408 |

In detail put \(c_b=(5+4b)/((2+b)(1+2b))\),
\(D_d=1.001\cdot220w/d,\ Y_d=\sqrt{5D_d/12}\). Equations (7)–(8)
of the cited estimate give
\[
 \langle S_0\rangle/b^2\le\min(D_d,3c_b h+1.001w),\qquad
 |h|\le D_d/(3c_b),\qquad \|N\|\le\|E\|\le Y_d .
\]
The first row permits the second by substituting
\(D=q(D_4/(3c_b)+Y_4/\sqrt3)\) and \(\xi=\sqrt{(1+D)/(1-D)}\)
into \(bD<15/1024\) and
\((\xi-1)(\xi+11/7)+qY_4/(\sqrt3(1-D))<5/4\).
This uses only the final phase block for the second test.

Use the [Legendre coordinates and operators](../../../ALL_ATTACHMENT.md#2-volume-coordinate-operators-with-linear-growth)
\[
 N=s p_1+z p_7+X,\quad X\perp1,p_1,p_7,\quad
 \rho^2=|s|^2+|z|^2,\qquad p=p_{73},\quad W=p+v,\quad v\perp_3 p.
\]
The [entropy projection](../../../EVEN_DISK.md#1-first-reduction-by-projection)
gives
\[
 3\rho^2 \le (1+bY_{28}\sqrt{18})\,\langle S_0\rangle/b^2,
 \qquad \rho<.117,\quad |h|<.0058.                              \tag{1}
\]
Once \(h\le0\) is established, the same estimate gives \(\rho<.042\).

## 2. Sharper operator bounds

For unit inputs, with the second input measured at weight 3, use
the following bounds for the maps in (4) of ALL_ATTACHMENT.

| Inputs | \(F\) | \(T\) | \(\mathcal D\) |
|---|---:|---:|---:|
| \(N,p\) | 1.666 | 1.389 | .354 |
| \(X,p\) | .804 | .776 | .354 |
| \(p_1,v\) | 1.270 | 1.692 | .398 |
| \(p_7,v\) | .507 | .476 | .063 |

For \(|s|\le S,\ |z|\le Z\), the first input \(s p_1+z p_7\) paired
with \(p\) gives zero for \(\mathcal D\) by parity. Its other two
outputs have norms at most
\[
 a=\sqrt{(1.467S)^2+.470SZ+(.193Z)^2},\quad
 t=\sqrt{(1.192S)^2+.328SZ+(.580Z)^2}.
\]
These bounds include the absolute inner product of the two columns.
The two columns have the same parity.

Here is the verification following the
[order-one column calculation](../../../ONE_CAPTURE.md#2-sharper-columns-of-the-volume-operators).
For \((p_j,p_{k3})\), the output \(i\) vanishes unless
\(|j-k|\le i\le j+k\) and \(i+j+k\) is even. This follows by polynomial
degree and parity in (4), integrating the derivative off \(\nu\) in
the \(M_i\) term when testing the first input. At \(i=2\) the
\(T_2\) row uses the separate weight-2 formula. Integrate the exact
polynomials through output 36 with first input through 43 for \(k=7\),
or second input through \(36+j\) for \(j=1,7\). Omit \(k=7\) in the
\(v\) columns. Use
\(\|U\|^{128}\le\operatorname{tr}((UU^\top)^{64})\) for each finite matrix.
The scalar rows and two fixed vectors require only indices through 14.

For higher outputs set \(d=37\cdot38-6,\ g=d-50,\ k_{ij}^2=(i+j)!/(i-j)!\).
Add in quadrature the bound
\[
 \frac{\gamma}{g}\left(d a_0+4q\sqrt{d/3}+b c_0 S_0'\right),
 \quad (\gamma,c_0)=(1,50)\ \text{or}\ 
 (\sqrt{151200}/k_{37,3},d)
\]
for \(F,T\), respectively. The multipliers in the bound decrease
from 37 onward. Here \(S_0'\) bounds the weight-3 norm of the input
product and \(a_0\) the norm with the first input replaced by \(\nu\).
For \(k=7\) take \(S_0'=\sqrt{15/2},\,a_0=2qS_0'/k_{30,2}\) since only
\(j\ge30\) contributes. For \(j=1,7\) take \(S_0'=\sqrt{2j+1}\),
and \(a_0=q/\sqrt3,\ 2qS_0'/(\sqrt2\,k_{7,2})\), respectively.
These are the associated Legendre and Dirichlet bounds in the cited
column proof. Square roots and finite matrix comparisons use Arb at 180 bits.

## 3. A holomorphic chart through radius .134

Use the fixed point equations (5) of ALL_ATTACHMENT, including
\(h=-\mathcal D(N,W)\) and \(z=\alpha\delta\). On the real profiles,
\(3.5Y_{28}+4.13\cdot.0058<1\) implies the seventh coefficient of
the mode is nonzero, since otherwise \(W=F(E,W)\) forces \(W=0\).
After normalization,
\[
 \|v\|_3\le\frac{1.666Y_{28}}{1-3.5Y_{28}-4.13\cdot.0058}<.406.
\]
Thus \(|\delta|\ge1-.2Y_{28}\sqrt{1+.406^2}>0\).
Using the \(N,p\) bound for \(T\), \(|z|\le Y_{28}\) and
\(\|T(N,v)\|\le4.48\|N\|\|v\|_3\) now gives \(\|X\|<.057\).

Set \(R=.134,\ R'=R+10^{-6}\). For \(i=0,\ldots,63\) take
\(S=R\sqrt{1-(i/64)^2}+10^{-6},\ Z=R(i+1)/64+10^{-6}\).
The convex parameter sets \(\rho<R', |s|<S, |z|<Z\)
cover the closed ball \(\rho\le R\). For bounds \(v_*,x_*\) on
\(\|v\|_3,\|X\|\) set
\[
 \begin{aligned}
 H_* &=.354x_*+(.398S+.063Z+.8x_*)v_*,\\
 \Delta&=1-.2\sqrt{R'^2+x_*^2}\sqrt{1+v_*^2},\\
 v_+&=a+.804x_*+(1.27S+.507Z+3.5x_*+4.13H_*)v_*,\\
 x_+&=\frac{Z}{\Delta}
 (t+.776x_*+(1.692S+.476Z+4.48x_*+4.13H_*)v_*).
 \end{aligned}
\]
These follow directly from the table and the global order-seven
Legendre bounds in ALL_ATTACHMENT. For real capture only, replace
\(H_*\) by \(\min(H_*,.0058)\). Starting at \((.406,.057)\),
20 real steps give bounds for every profile in the parameter set.
For each set the verifier then finds and checks a pair strictly
larger than these bounds with
\[
 \Delta>0,\quad v_+<v_*\le.36,\quad x_+<x_*\le.035,\quad H_*<.040
\]
using the unrestricted \(H_*\). Only the final strict inequalities
are used from the search for the pair.

The [holomorphic fixed point argument](../../../ALL_ATTACHMENT.md#3-a-holomorphic-chart-at-each-order)
now applies separately on each set. The fixed points agree near zero
by local uniqueness and hence throughout the convex intersections.
This gives one chart with \(|h|<.040\) and containing all the
real profiles in (1).

To check warp positivity and the complex angular bound, set
\(V=.36,\ B=.035,\ H=.040,\ N_*=\sqrt{R^2+B^2}\) and
\(\delta_*=1-.2N_*\sqrt{1+V^2}\). Project \(E'''\) off \(p\)
to get \(X'''\), removing the leading mode. Then \(M=\|E\|_\infty\)
satisfies
\[
 M\le H+\sqrt{18}R+\sqrt5 B+
 \frac{\sqrt{151200}R}{\sqrt{80}\delta_*}
        (V+bM\sqrt{1+V^2}).
\]
The right side is below \(.45/b\) at \(M=.45/b\), hence \(bM<.45\).
For \(\|E'''\|_3\) itself use
\(\sqrt{151200}R(1+bM)\sqrt{1+V^2}/\delta_*\).
The [common-point bound](../../../EVEN_DISK.md#2-complex-bounds)
with these constants gives
\[
 \left|\Phi\right|<200000,\qquad
 \left|\mathcal J\right|<1,\qquad
 \Phi=(K/K_4-1)/b^2,\quad \mathcal J=\log(k_R/k_L).
\]
This also verifies the nonvanishing conditions for the regular
chart and its continuation from the seed as in ALL_ATTACHMENT.

## 4. Curvatures and the stationary equation

Use the [even-order exact recurrence](../../../even_disk_jets.py)
on 29 rays through degree 28. For \(\Phi,\mathcal J,h\) in that
order the sums of absolute normalized coefficients at \(R\) are
below \(1,1,.007\). Their omitted tails at radius \(r\le R\)
are at most \(M_f(r/R)^{p_f}\) with
\[
 (M_f)=(200001,2,.047),\qquad (p_f)=(30,29,30)
\]
by reflection and Schwarz's lemma. The quadratic tests give
\(h_2\le-.1\rho^2,\ 4\rho^2\le-\Phi_2\le17\rho^2\).
The higher terms of \(h\) cost less than \(.08\rho^2\) through
\(.117\), giving \(h\le0\) and the second reduction in (1).
Through \(.042\) the corresponding cost for \(\Phi\) is below
\(.1\rho^2\). In particular \(3.9(.042)^2>w\).

On the smaller ball bound the polynomial Hessian variation entry
by entry using \(|sz|\le\rho^2/2\) whenever both variables remain
after differentiation. Take the maximum absolute row sum, and add
\(2M_f((.042+.003)/R)^{p_f}/.003^2\) for the tail by Cauchy on
complex lines. The result is below .4 for both \(\Phi,\mathcal J\).
Thus \(7I<-D^2\Phi<35I,\ \|\nabla\mathcal J\|>.98\), and
\(7/(35\cdot.042)>.4/.98\). These give the angular disk and
the same signed slope counts by the
[even-order winding and transverse sign proof](../../../EVEN_DISK.md#4-curvature-and-counts).

Finally substitute the exact jets of \(h\) and \(I=s/\sqrt3\)
in the [two-moment curvature calculation](tilt_direct.md#2-checking-the-low-orders).
All its bounds hold with the new radii and \(d=28\). Direct interval
evaluation gives
\[
 J_{ss}>.594,\qquad (J_{\gamma,c})_{ss}>.288,\qquad
 -60<J_{zz}/b^2<-20 .
\]
The first derivatives of \(J\) vanish at the origin by simultaneous
reflection. For every other point in the smaller disk,
\[
 sJ_s-zJ_z=\int_0^1
 \left(s^2J_{ss}(us,uz)-z^2J_{zz}(us,uz)\right)\,du>0.
\]
This excludes all non-affine critical points of \(F_1\). Positivity
along the tilt direction alone excludes local maxima of the whole
comparison family.

## Replay

From the project root, with Python, python-flint, SymPy and a C++17
compiler using IEEE binary64, run

~~~sh
python3 -B research/detached/general/four_band.py
~~~

The [recorded replay](four_band_replay.txt) covers the new inequalities
and the two interval runs. The proof uses the existing operator,
entropy and angular disk arguments cited above. It is external to Lean.
