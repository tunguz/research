# Complete upper transition intervals at orders four and six

Use \(\Lambda=-1, c=1\) and ordered axes on \([-1,1]\).
Write \(j=n+3,\ b=10/(3j(j+1)-8),\ q=1-b,\ m=q/3\)
and \(K_n=8m^3(1-m)^2(1-2m)\). Set \(L_n=K_n(1-w b^2)\).

| Order | \(w\) | Exact \(L_n\) | Increase in width over [the earlier intervals](LOW_EVEN.md) |
|---:|---:|---:|---:|
| 4 | .001 | \(92927637/2147483648\) | \(>100000\) times |
| 6 | .0004 | \(94666882682444688/2168255086725156025\) | \(>40000\) times |

**Theorem.** At either order the completed space over \(K\ge L_n\)
is a closed disk. The only angular critical point is the homogeneous
maximum. Each \(L_n\le K<K_n\) gives a circle with two affine marks.
Removing them leaves one open arc per sign of \(G'''(-1)\).
At and above \(K_n\) there are no non-affine profiles of the given order.

The [prescribed slope table](TWO_DISK.md) holds throughout the interval.
In particular, let \(J=\log(k_R/k_L)\), with \(J_a>0\) its positive
affine value on the circle and \(J_*>J_a\) its maximum. There is one profile
of each sign for \(|J|<J_a\), one profile at either threshold
\(|J|=J_a,J_*\), two for \(J_a<|J|<J_*\), and none above \(J_*\).
For \(J_a\le |J|\le J_*\) the sign is \(-\operatorname{sgn}J\).

The proof combines [variance capture](ALL_ATTACHMENT.md) with
the negativity of the quadratic form for the **mean** of the warp.
This gives a second reduction of the radius without requiring
a high-degree expansion of the angular function on the larger disk.

## 1. First reduction by projection

Use averages in \(dx/2\). Put \(A=1-x^2,\ G=m(1+bE),\ Q=bA(1+\nu)\),
and write \(p_i=\sqrt{2i+1}P_i\) for the orthonormal Legendre basis.
Use the [chart in the warp coordinates](ALL_ATTACHMENT.md#3-a-holomorphic-chart-at-each-order)
\[
 E=h+s p_1+z p_j+X,\quad h=\langle E\rangle,\quad
 X\perp 1,p_1,p_j,\qquad \rho^2=|s|^2+|z|^2.
\]
For \(K\ge L_n\), [the strengthened entropy bounds (7)–(8)](ALL_ATTACHMENT.md#6-wider-angular-intervals-at-orders-four-and-six)
place every non-affine profile of the indicated order inside this
chart. Use the notation \(S_0,c_b\) there and put
\(D=1.001 C w/d_1\). Then
\[
 \|E\|\le Y=\sqrt{5D/12},\quad
 \langle S_0\rangle/b^2\le D,\quad
 \langle S_0\rangle/b^2\le3c_b h+1.001w .
\]
For a nonzero radius and real coordinates put
\(p=(s p_1+z p_j)/\rho\). Then \(\|p\|=1\) and
\(\|p^2\|\le\|p\|_\infty\le\sqrt{2j+4}\).
As in [the order-zero comparison](ZERO_DISK.md#1-capturing-the-entire-level-in-two-coordinates),
the elementary bound \(S_0\ge3b^2 E^2/(1+bE)\) gives
\[
 \rho^2\le\langle E^2/(1+bE)\rangle
       \langle(1+bE)p^2\rangle
 \le (1+bY\sqrt{2j+4})\langle S_0\rangle/(3b^2).             \tag{1}
\]
At zero radius the final inequality is immediate. Substituting the
first entropy bound gives \(\rho<r_0\) in this table. These
uniform bounds also cover the affine marks by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
and compactness of the closed parameter ball inside the chart.

| \(n\) | \(C\) | \(d_1\) | Complex radius \(R\) | Bound \(H\) on \(|h|\) | \(r_0\) | \(r_1\) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 220 | 24 | .074 | .08 | .0565 | .022 |
| 6 | 573 | 32 | .060 | .06 | .0494 | .014 |

## 2. Complex bounds

Set \(\Phi=(K/K_n-1)/b^2\). Throughout the complex ball of radius
\(R\), we use \(|h|<H,\ |\Phi|<10^8,\ |J|<1\).
Here are details of the [rational checks](even_disk.py).
With \(r,d,e,V,B\) from the chart table of [the variance proof](ALL_ATTACHMENT.md)
for the actual order, put
\[
 N_*=\sqrt{(r+.001)^2+B^2}/j,\quad
 A_*=N_*\sqrt{1+V^2},\quad H_*=d A_*,\quad d_*=1-e A_*.
\]
We have \(R<(r+.001)/j\). By that construction
\(\|E-h\|\le N_*,\ |h|\le H_*<H\), and its amplitude
denominator has modulus at least \(d_*>0\). The Dirichlet estimate
gives \(\|\nu\|_\infty\le P_*=q(H_*+N_*/\sqrt3)\) and
\(2P_* /(1-P_*)<1\), proving the bound on the difference of the log
series at the ends.

For \(M=\|E\|_\infty\) use the [same derivative estimates as at
order two](TWO_DISK.md#3-jet-and-curvature-verification), now with
\(k=\sqrt{(j+3)!/(j-3)!}\). In particular
\[
 M\le H_*+\sqrt8 N_*+\frac{k R\sqrt{1+V^2}}{\sqrt{80}d_*}(1+bM).
\]
The right side is strictly below \(.34/b\) at \(M=.34/b\).
Thus \(.66m<|G|<1.34m\). Use the bound on the third derivative
from this display before division by \(\sqrt{80}\). The same
weighted derivative and common-point argument applies. There
\[
 |Q|\le b(1+P_*),\quad |Q'|\le b(1+4q\sqrt{H_*^2+N_*^2}),\quad
 |Q''|\le2b(1+.34q/b).
\]
Substitution into the pointwise conserved expression proves the
claimed bound on \(\Phi\).

## 3. Negative mean and second reduction

The [Taylor check](even_disk_jets.py) uses the
[order-two recurrence](TWO_DISK.md#3-jet-and-curvature-verification)
with \(c=j(j+1)-6\) replacing 24, \(c-6\) replacing 18 and
\(W_0=P_j'''\). Specifically on
\(s=t\lambda/\sqrt3,\ z=\lambda/\sqrt{2j+1}\), set
\(G'''/G=b\lambda W,\ D_Q=A\nu\). Solve
\[
 \begin{aligned}
 E'''&=\lambda(1+bE)W,\qquad D_Q''=2qE,\quad D_Q(\pm1)=0,\\
 c E''&=-\lambda[(A+D_Q)W'+3(A+D_Q)'W],\\
 0&=(A+D_Q)W''+4(A+D_Q)'W'+(c-6+28mE)W .
 \end{aligned}
\]
The mean correction \(a\) at each degree adds \(caW_0\) to the
forcing since \(q(c-6)+28m=c\). The normalization is
\(\langle A^3W_0(1+bE)W\rangle=\langle A^3W_0^2\rangle\).
Interpolation on 29 integer rays through degree 28 checks the
two undivided identities and agreement of the two axis evaluations.
The means of the solved polynomials give the coefficients of \(h\).

Write \(a_i(f)\) for an upper bound on the sum of the absolute
normalized coefficients in degree \(i\) of \(f\). The determinant
tests and linear coefficient give
\[
 4\rho^2\le-\Phi_2\le17\rho^2,\qquad
 h_2\le-.1\rho^2,\qquad J_1=-2qs/\sqrt3,\quad |\nabla J_1|>1 .
\]
For \(f=\Phi,J,h\), respectively, the sums of \(a_i(f)R^i\)
through degree 28 are below \(1,1,.002\). Schwarz on complex rays
therefore bounds the omitted terms by \(M_f(\rho/R)^{p_f}\) with
\[
 (M_\Phi,M_J,M_h)=(10^8+1,2,H+.002),\qquad
 (p_\Phi,p_J,p_h)=(30,29,30).
\]
Reflection negates both parameters and fixes the mean and angular
constant, so both even series omit degree 29.

At \(r_0\) the verifier finds
\[
 \sum_{i=3}^{28} a_i(h)r_0^{i-2}+M_h(r_0/R)^{30}/r_0^2<.08.
\]
Thus \(h\le-.02\rho^2\) throughout the captured disk. Consequently
\(\langle S_0\rangle/b^2\le1.001w\), and (1) now gives
\(\rho<r_1\) for every candidate.

## 4. Curvature and counts

On the smaller disk the same remainder test for \(\Phi\) gives
\(-\Phi\ge3.9\rho^2\) and \(3.9r_1^2>w\). For \(f=\Phi,J\),
Cauchy's estimate on each complex unit direction gives the following
bound on Hessian variation, with \(a=.001\),
\[
 \sum_{i=3}^{28} i(i-1)a_i(f)r_1^{i-2}
       +2M_f((r_1+a)/R)^{p_f}/a^2<.4.
\]
Hence \(7I<-D^2\Phi<35I,\ \|D^2J\|<.4,\ |\nabla J|>.99\).
The level normal turns at speed at least \(7/(35r_1)>.4/.99\).
As in [the winding argument](ZERO_DISK.md#4-exclusion-and-curvature),
strict concavity and exclusion of the boundary give the disk and
the ovals with two affine marks. Each oval has two simple slope
extrema. At these even orders \(P_j'''(-1)>0\), so the sign of
the first-axis mode agrees with that of \(z\). The [transverse
sign argument](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
gives the stated counts including the equalities.

## Replay and limits

Run the [variance and interval checks](ALL_ATTACHMENT.md#replay-and-scope),
then run the following with the same Python dependencies.

~~~sh
python3 -B even_disk.py
python3 -B even_disk_jets.py
~~~

The [projection replay](even_disk_replay.txt) and
[Taylor replay](even_disk_jets_replay.txt) are external to Lean.
The results leave the component counts below each \(L_n\) open.
