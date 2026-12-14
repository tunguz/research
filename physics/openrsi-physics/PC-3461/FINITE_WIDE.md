# Wider angular and prescribed-slope counts at 187 finite orders

Use the ordered negative-\(\Lambda\) normalization on \([-1,1]\),
\(\Lambda=-1,\ c=1\). Set
\[
 l=n+3,\quad b=10/(3l(l+1)-8),\quad m=(1-b)/3,\quad
 K_n=8m^3(1-m)^2(1-2m),\quad w=10^{-5}.
\]

**Theorem.** At \(n=7,9,11\) and \(13\le n\le196\), both the
[angular and prescribed-slope tables](PHASE_COUNTS.md) hold throughout
\(K\ge K_n\exp(-b^2w)\). The completed superlevel is a disk with
the same unique nondegenerate maximum. This multiplies each of
these 187 logarithmic widths by 10,000.

Together with [the other finite orders](FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
and [the high orders](OVERLAP_SLOPE.md), this proves the same
lower bound on the width at **every** order. The width in \(\log K\)
decays like \(n^{-4}\). There is no uniform positive width in this
statement without the \(b^2\) factor.

## 1. Spend only part of the angular deficit on the mean

Use the notation of [the finite proof](ODD_EXTEND.md#1-bounds-on-all-competitors),
including \(k=\log(K/K_n),\ \Gamma=k/b^2,\ e=G/m-1,\ T=\langle e\rangle_x\),
\(\alpha=2(1-m),\ \beta=2(1-2m)\). Put
\[
 \varepsilon=b^2 w,\quad a_*=\begin{cases}.3 w&l=10,12,14,\\
 2w/7&16\le l\le199,\end{cases}\qquad
 \sigma^2=T/b+a_*,\qquad c_b=\frac{4b+5}{(2+b)(1+2b)} .
\]
The shift \(a_*\) is distinct from the phase coefficient \(a\).
Take \(\omega=2.38\) at \(l=10\) and \(2.5\) otherwise.
For any competitor, including an affine resonance of this order,
the integrated entropy identity gives
\(\langle S\rangle_x=3bc_b T-k\), so \(T/b\ge-w/(3c_b)\).
At the three smaller degrees \(c_b>2.375,\ \sigma^2>.53 a_*\).
At the other degrees \(c_b>2.4,\ \sigma^2>.51 a_*\).
In particular \(|T|\le b\sigma^2\) and \(w<3c_b\sigma^2\).
Since \(w<3c_b a_*\),
\[
 |k|,\ \langle S\rangle_x\le 3\omega b^2\sigma^2 .
\]
The inverse mean is at most
\(\exp(\varepsilon/3)(1-(1-bc_b)T)<1.001\). Expanding just the
linear term in \(T\) gives
\[
 \left\langle\frac{e^2}{1+e}\right\rangle_x
 \le bc_b T+\frac{1+b a_*}{3-\varepsilon}\varepsilon
 \le bc_b T+.34\varepsilon\le c_b b^2\sigma^2.
\]
For the unshifted entropy (replace \(j\) by \(j-k\)) use
\[
 \langle S_0\rangle_x
 =3bc_bT+(e^{-k}-1)(1-4mT/\beta)
 \le3bc_bT+1.01\varepsilon\le3\omega b^2\sigma^2 .
\]
Indeed the factor multiplying the exponential difference is positive
and at most \(1+2ba_*\). These estimates use \(e^u\le1/(1-u)\)
for \(0\le u<1\). Finally
\[
 \|D_u\|_{1,x}\le(6-4m/\alpha)bT+2\beta\varepsilon
 \le6b^2\sigma^2
\]
because \(2\beta w<5a_*\) and \(5\le6-4m/\alpha<6\).

Consequently the original mean-square, absolute mean and flux
bounds apply unchanged at [seven](SEVEN_BOUND.md), [nine](NINE_BOUND.md),
[eleven](ELEVEN_BOUND.md) and [the larger orders](ODD_EXTEND.md).
For the negative-part estimates of \(v,j,u\) the added error after
division by \(b\sigma\) is bounded by \(bw/\sqrt{.51a_*}\)
(use .53 at the smaller degrees). The code checks this against the
original margins, checks each absolute phase cutoff against
\(K_n(1-\varepsilon)\), and checks the length inequalities with
\(T/b=\sigma^2-a_*\). They imply \(\sigma<.60,.54,.60,.54\),
respectively, in the four cases above.

## 2. Keep the additive error when eliminating the two projections

Write \(s,Z\) for the degree-one and degree-\(l\) projections of
\(F=\log(1+e)/b\) in phase measure, \(\rho^2=s^2+Z^2\). For
\(\sigma<\sqrt{a_*}\) the elementary Green estimate at .002 gives
\(\rho\le\|F\|_2\le1.6\sigma\). Otherwise \(T\ge0\).
Cover the remaining interval by closed slabs \(y\le\sigma\le z\),
starting with the downward rounding of \(\sqrt{a_*}\) and always
intersecting with \(\sigma\ge\sqrt{a_*}\). Use hundredths through
the upper endpoint, adding .006 at \(l=16\) and all thousandths
from .002 through .050 at \(l=10,12,14\).

Use the [finite comparison](ODD_EXTEND.md#2-finite-comparison-with-one-projection-retained)
with the degree-specific tests linked in §1. Replace every mean shift
by \(a_*\), the bound \(4\cdot10^{-6}\) for shift divided by
\(\sigma\) by \(a_*/y\), and the shift divided by \(.0004^2\) in
the signed mean test at seven by \(a_*/y^2\). At \(l=16\) also
use the [weighted Gram estimate](NINE_BOUND.md#the-weighted-gram-matrix)
on the last column. Thus the last term of \(J_*\) there is
\[
 \frac{h_+(M/k_2)^2P}{1-MzS_g},\quad
 P^2=\sum_{i,j<n}\frac{\langle e_n^2 e_i e_j\rangle^2}
 {(G+E_n-E_i)(G+E_n-E_j)} .
\]
Here \(e_i\) are the normalized trial functions. The two denominators
are positive even when the lower shift \(G\) is negative. In the sorted
[fourth-moment sums](verify_quartic.py) the terms \(i,j,n,n\)
have multiplicity 6 for \(i=j\) and 12 otherwise. Division by 6
gives both ordered indices as required.

The resulting [diagonal inequality](ODD_EXTEND.md#the-diagonal) and
[entropy projection](ODD_EXTEND.md#3-bounding-the-tilt-and-resonant-coefficient-together)
have the form
\[
 \mathcal A\sigma^2\le C_l Z+D,\qquad D=(1+b_m/E_n)a_*,
 \qquad 3\rho^2+12 Z^2\le H_*\sigma^2 .
\]
Here \(\mathcal A>0\), and we may use an upper bound for \(C_l\ge0\)
with \(|Z|\) on the right. First discard the slab if
\(\mathcal A y>C_l\sqrt{\omega/t_-}+D/y\) by the first inequality.
Only on surviving slabs do we need the entropy projection.
At \(l\ge16\) it uses the original \(H_*=8.2\).
At the three smaller degrees sharpen the
[slab estimate](ELEVEN_BOUND.md#3-projection-estimate-on-each-slab)
as follows. For \(|q|\le q_*<1\), the power series gives
\[
 (1+q)\log(1+q)-q\le q^2/2+|q|^3/(6(1-q_*)).
\]
Indeed every coefficient from degree three on has absolute value at
most \(1/6\). Thus the retained entropy factor is now
\(c=1-q_*/(3(1-q_*))\), and
\(H_*=3\omega/(t_- c)+12\sqrt{\omega/t_-}\,z u_*\), with
\(|U_l|\le u_*\sigma^2\) as in the respective proofs.

Since \(|Z|\le\sqrt{H_*/15}\,\sigma\), solve the quadratic directly.
For the radius maximize \(H_*C_l |Z|/\mathcal A-12Z^2\).
With \(p=C_l\sqrt{H_*/15}/2\) we obtain
\[
 \sigma\le\frac{p+\sqrt{p^2+\mathcal A D}}{\mathcal A},\qquad
 \rho^2\le\frac{H_*D}{3\mathcal A}
           +\left(\frac{H_*C_l}{12\mathcal A}\right)^2.
\]
Discard if the first bound is below \(y\). The resulting bounds,
including the small-\(\sigma\) case, are rounded outward here.

| \(n\) | Slabs | \(\sigma\) below | \(\rho\) below | Complex \(R\) |
|---|---:|---:|---:|---:|
| 7 | 104 | .018142 | .016252 | .034 |
| 9 | 98 | .014084 | .012938 | .030 |
| 11 | 104 | .010512 | .009805 | .023 |
| 13 through 196 | 9,937 | .005780 | .005821 | .019 |

The original capture arguments use the estimates of §1 and
\(\sigma\le .0182,.015,.01071,.0058\), respectively. See
[seven](SEVEN_CAPTURE.md), [nine](NINE_PEAK.md),
[eleven](ELEVEN_CAPTURE.md) and [the finite proof, §5](ODD_EXTEND.md#5-capture-of-every-competitor).
They locate every candidate inside the uniqueness ball. The projection
bounds above replace the final bounds on the two retained coordinates.

## 3. Curvature at the three smaller orders

On the disks of radii .018, .014 and .0108, respectively, the
existing angular checks at [seven](SEVEN_PEAK.md), [nine](NINE_PEAK.md)
and [eleven](ELEVEN_PEAK.md) give
\[
 \operatorname{diag}(8,31)<-D^2\Gamma<35 I,\qquad
 \Gamma_s(0)=0,\qquad |\Gamma_Z(0)|<g=.094,.061,.0432
\]
in that order. The table above excludes every boundary point.
For \(\Gamma\ge-w\),
\(4\rho^2\le w+g|Z|-11.5Z^2\le w+g^2/46\).
This puts every candidate strictly inside radius \(r=.0072,.0049,.0036\)
respectively. Reuse the original Cauchy bound for the Hessian of
\(J=\log(k_R/k_L)\) at \(r_0=.007,.0049,.0032\), multiplying by
\(((R-r_0)/(R-r))^2\) to account for the new Cauchy radius.
The new bounds \(H_J\) pass
\[
 d_J=2(1-b)/\sqrt3-H_J r>.95,\qquad
 (g+35r)H_J<8d_J.
\]
Thus the angular normal rotates faster than the ratio gradient.

## 4. Curvature at degrees 16 through 199

Here \(R=.019\). The [analytic chart](ODD_EXTEND.md) supplies
\(|\Gamma|\le100R^2\) on the complex ball. Use the exact homogeneous
Taylor terms \(P_j\) in \(s,Z\) from [the two-variable calculation](odd_extend_jets.py).

| \(l\) | Last exact degree \(d\) | Target radius \(r\) |
|---|---:|---:|
| 16 | 8 | .0028 |
| 17 through 23 | 6 | .0022 |
| 24 through 39 | 5 | .0019 |
| 40 through 199 | 4 | .0019 |

The verifier obtains \(P_1=\Gamma_Z(0)Z,\ g=|\Gamma_Z(0)|\)
(using an upper enclosure for \(g\)) and
\[
 4.6\rho^2+11.6Z^2\le-P_2\le16.3\rho^2 .
\]
It bounds \(|sZ|\) by \(\rho^2/2\) for the mixed term. Write \(m_j\)
for the absolute coefficient sum of \(P_j\), rounded up after the
change of variables. For \(\rho\le u<R\) the error after the quadratic
is at most \(e(u)\rho^2\), where
\[
 e(u)=\sum_{j=3}^d m_j u^{j-2}
           +100\frac{(u/R)^{d-1}}{1-u/R}.
\]
The tail follows by Cauchy's estimate along a complex line through the
origin. Hence any point above the cutoff satisfies
\[
 (4.6-e(u))\rho^2\le w+g^2/(4\cdot11.6).
\]
Starting with the individual outer bounds from §2, at most three
successive applications with upward rounding suffice for strict
inclusion in the target disks.

For clarity, the same Cauchy coefficient bound controls **all**
real second derivatives without a polarization loss. If \(B_j\)
is the real symmetric \(j\)-linear form of \(P_j\), its norm
equals the maximum of \(|P_j|\) on the real unit circle. To see
this, among unit tuples attaining the multilinear norm choose one
maximizing the norm of the sum of its entries. If two entries
\(u,v\) are nonparallel, fix the others, obtaining a symmetric
bilinear form \(L\). Equality in the two linear maximizations gives
\(L(u,\cdot)=L(u,v)v^\top,\ L(v,\cdot)=L(u,v)u^\top\).
For \(e=(u+v)/\|u+v\|\) this implies \(L(e,e)=L(u,v)\).
Replace both entries by \(e\) or both by \(-e\), choosing the sign
to have nonnegative dot product with the sum of the other entries.
This strictly increases the norm of the total sum, since
\(\|u+v\|<2\). The contradiction proves the assertion up to
irrelevant signs. Thus \(\|B_j\|\le100R^{2-j}\).

With \(t=r/R\), the Hessian variation from zero on the target disk
is bounded by
\[
 D=\sum_{j=3}^d j(j-1)m_j r^{j-2}
        +100\sum_{j>d} j(j-1)t^{j-2}<2.35 .
\]
The first sum uses the product rule. The second is a differentiated
geometric series. The verifier checks the last inequality and
\[
 9.2-D>20\big(g+(32.6+D)r\big).
\]
The left side bounds the smallest eigenvalue of \(-D^2\Gamma\)
from below. The expression in parentheses bounds \(\|\nabla\Gamma\|\).
The [ratio estimates](ODD_EXTEND.md#ratio-levels) give
\(\|D^2J\|<20,\ \|\nabla J\|>1\) through radius .0054,
which contains all the target disks.

## 5. Counts and verification

The origin is above the lower cutoff, every boundary point is below
it and strict concavity holds throughout the smaller disk. The
completed superlevel is therefore a disk with a unique maximum and
regular circular levels below it. The normal speed estimates of
§§3–4 give exactly two simple slope extrema on each such oval by
[the rotation argument](PHASE_COUNTS.md). The affine marks and
[their transverse signs](AFFINE_SIGN.md) give the stated tables,
including the resonance and maximum cases.

Run `python3 -B finite_wide.py` with the dependencies in
[the report](FINITE_PROGRESS.md). The [replay](finite_wide_replay.txt)
uses exact rational arithmetic with outward rounding. The optional
shift in the existing slab routines leaves their previous checks
unchanged. The existing chart, kernel and curvature proofs are inputs.
This extension is outside Lean. It gives no count below the stated
cutoff.
