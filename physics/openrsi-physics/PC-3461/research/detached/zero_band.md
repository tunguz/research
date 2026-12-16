# Complete order-zero counts for the top one percent

With ordered axes, \(\Lambda=-1,\ c=1\), put
\[
 K_0=3267/117649,\qquad L=99K_0/100=323433/11764900 .
\]
**Theorem.** The completed order-zero space over \(K\ge L\) is a
closed disk with a unique angular critical point, the homogeneous
maximum. For \(L\le K<K_0\) there is one circle with two affine marks,
and one open arc of each sign on their removal. The
[one-end derivative test](README.md#only-one-end-needs-to-pass-the-test)
passes at both presentations of every non-affine point in this band.

Let \(J=\log(k_R/k_L)\) for the two inward slopes of \(Q\),
\(r_a\) its positive affine value on that circle, and \(r_*\)
its maximum. Then \(0<r_a<r_*\). The counts of ordered non-affine
profiles at fixed \(K,J\) are as follows.

| Prescribed ratio | Count | Sign of \(G'''\) |
|---|---:|---|
| \(\lvert J\rvert<r_a\) | 2 | One of each |
| \(\lvert J\rvert=r_a\) | 1 | \(-\operatorname{sgn}J\) |
| \(r_a<\lvert J\rvert<r_*\) | 2 | Both \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert=r_*\) | 1 | \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert>r_*\) | 0 | |

This widens the [previous interval](../../ZERO_SCHUR.md) by 60%.
The proof uses the mean of the warp as a separate real variable
throughout the global estimates. This retains the cancellation
between the second moment and the squared mean. The
[radial derivative bound](zero_radial.md) then excludes the whole
outer annulus without a sequence of smaller charts.

## Capturing all candidates

Use \(m=3/14,\ b=5/14,\ A=1-x^2\), the uniform probability measure
on \([-1,1]\), and
\[
 \begin{gathered}
 H=\log(Q/(bA)),\quad u=\log(G/m),\quad v=\log(P/[2m(1-m)]),
 \quad\psi=2u+v,\quad e=\exp(u)-1,\quad T=\langle e\rangle,\\
 \zeta=-u-2v,\quad t=\exp(\zeta),\quad D(y)=\exp(y)-1-y,\quad
 S=3D(u)+2D(v-u)+D(\zeta).
 \end{gathered}
\]
Set \(\epsilon=1/100\). By [order-zero rigidity](../../ORDER_ZERO.md),
\(0\le\eta=1-K/K_0\le\epsilon\). The
[flux and inverse mean estimates](../../ZERO_WIDE.md#1-three-bounds-from-one-pointwise-inequality)
give
\[
 \langle S\rangle=75T/44+\eta\langle t\rangle,\qquad
 \langle t\rangle=(1-3T/4)/(1-\eta),\qquad
 T\ge-\tau,\qquad e^H\le(1-8m/[3(1+\tau)])/b.
\]
Here \(\alpha=1-.335\epsilon\) has \(\alpha^3<1-\epsilon\)
and \(\tau=(1-\alpha)/(\alpha-19/44)\) as in the
[earlier proof](../../ZERO_SCHUR.md#1-variance-capture). This gives
\(T>-.006,\ H<49/256\).

The [verifier](zero_band.py) uses the same pointwise comparison
\(R\ge a e^2+cS+\delta D(\zeta)\), with the
[original and second multipliers](../../ZERO_WIDE.md#2-the-nine-comparisons)
in rows 1–6 and 7–14 respectively. All entries are in units of
\(1/256\), all upper bounds on \(H\) are 49 in these units, and a
dash indicates no restriction.

| Row | Lower \(H\) | Upper \(\psi\) | \(a\) | \(c\) | \(\delta\) |
|---:|---:|---:|---:|---:|---:|
| 1 | — | — | 0 | 12 | 8 |
| 2 | — | — | 20 | 0 | 20 |
| 3 | −415 | 538 | 34 | 0 | 12 |
| 4 | −300 | 538 | 50 | 0 | 12 |
| 5 | −224 | 538 | 69 | 0 | 12 |
| 6 | −185 | 538 | 90 | 0 | 12 |
| 7 | −165 | 538 | 100 | 0 | 12 |
| 8 | −148 | 538 | 111 | 0 | 12 |
| 9 | −145 | 505 | 120 | 0 | 12 |
| 10 | −140 | 490 | 126 | 0 | 12 |
| 11 | −135 | 460 | 145 | 0 | 12 |
| 12 | −130 | 420 | 179 | 0 | 12 |
| 13 | −110 | 360 | 210 | 0 | 12 |
| 14 | −100 | 300 | 246 | 0 | 12 |

Let \(j=8\cdot77(5+45x^2+15x^4-x^6)/(7\cdot1250)\),
\(j_0=\langle j\rangle=1408/875\), \(M_k=|\langle(j-j_0)^k\rangle|\).
Integrating the comparison gives an upper bound \(\eta\langle jt\rangle\).
Use the [centered logarithmic dual bound](../../ZERO_SCHUR.md#1-variance-capture),
with \(w=\eta(j-j_0)/\delta,\ |w|\le d=3\epsilon/\delta<1\).
For the series of \(-w-\log(1-w)\) retain the moment of order 32
even in the remainder, since \(|w|^{32}=w^{32}\). Thus
\[
 \begin{aligned}
 a\langle e^2\rangle+c\langle S\rangle&\le C(T)+B_\delta,\\
 C(T)&=\epsilon j_0(1-3T/4)/(1-\epsilon),\\
 B_\delta&=\delta\left[
 \sum_{k=2}^{32}(\epsilon/\delta)^k M_k/k+
 (\epsilon/\delta)^{32} M_{32}\,d/[33(1-d)]\right].
 \end{aligned}
\]
Since \(C\) decreases, row 1 and
\((C(.22)+B_\delta)/c<75(.22)/44\) give \(T<.22\).

Now keep each closed bin \([l,h]\) of width .001 between \(-.006\)
and .22 separately. Use
\[
 t_2=\max(l,-h,0)^2\le T^2,\qquad
 \langle S\rangle\le V=75h/44+C(l)/j_0 .
\]
From the [concave maximum estimate](../../ZERO_SCHUR.md#1-variance-capture),
start at \(y=2.1\) and repeat six times
\[
 y\gets\min\{y,30h/11+\sqrt{3V/(3/8-y/32)}\}
\]
to bound \(\psi\) above. Row 2 supplies \(U\ge\langle e^2\rangle\).
Test each later row in order. Use the row only when \(y\) and
\[
               e^H\ge1-(9/5)(h+\sqrt{(U-t_2)/3})
\]
certify its two input conditions. The last inequality is the centered
Green estimate. Each applicable row lowers \(U\) to at most
\((C(l)+B_\delta)/a\). A bin with \(U<t_2\) is impossible.
The [replay](zero_band_replay.txt) uses exact rational polynomial
moments, square roots rounded up and degree-12 lower polynomials for
positive exponentials. The 14 pointwise checks took 34,871,334 interval
visits. In all 226 bins the result is
\[
 \langle e^2\rangle-T^2<.019<1/49,\qquad
 \operatorname{sd}(G)<3/98 .
\]
Thus all non-affine candidates fall under the [derivative theorem](zero_radial.md).
The same capture includes the two affine marks below the maximum by
[fixed-level continuation](../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
and the strict uniform margin. The center itself is explicit.

## Angular and slope counts

Write \(\Phi=(K/K_0-1)/b^2,\ \rho=\sqrt{s^2+z^2}\) as in the
[radial proof](zero_radial.md). The degree-30 remainder of \(\Phi\)
is bounded by .000017 on the complex ball of radius .4.
On that ball the [chart](../../ZERO_BLOCKS.md#5-from-closed-boxes-to-a-path)
gives \(\|\nu_E\|_\infty<.301\), so
\(|J|\le2(.301)/(1-.301)<1\) using the analytic logarithms of
\(1+\nu_E(\pm1)\). The sum of the absolute monomial bounds for
its degree-30 polynomial is below 1 there. Hence we can use
\(M=.000017,2\) for the respective remainders.

At \(r=.164\) bound a homogeneous monomial \(s^i z^j\) of degree
\(n>0\) on the unit ball by \(\sqrt{(i/n)^i(j/n)^j}\).
The sum for \(\Phi\) above degree two with weights \(r^{n-2}\),
including the tail \(M(r/.4)^{31}/r^2\), is below .154.
Thus \(b^2(3.2-.154)r^2>.01\) excludes the boundary circle of
this radius. The strict radial derivative excludes all
\(r\le\rho\le.4\), and the preceding capture excludes other solutions.

For the Hessian apply the same monomial estimate after differentiating,
taking the maximum absolute row sum at each degree. Add the directional
Cauchy remainder \(2M((r+.01)/.4)^{31}/.01^2\). The
[exact checks](zero_radial.py) bound the variations from the origin
by 2.6 and .29 respectively. Since \(J_1=-2(9/14)s/\sqrt3\),
\[
 3.8I<-D^2\Phi<38.6I,\qquad
 |\nabla J|>.74-.29r>.69,\qquad
 3.8/(38.6r)>.29/.69 .
\]
Every regular level in the band is therefore a strictly convex oval.
The normal turns faster than the direction of \(\nabla J\), whose
winding number is zero since it is nonzero inside. Their relative
angle makes one strict turn, giving two simple extrema. The axis
\(z=0\) meets the oval at two transverse resonances. Reflection and
the [affine derivative signs](../../AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
give the stated table, as in the [previous proof](../../ZERO_SCHUR.md#3-taylor-bounds-curvature-and-counting).

## Replay and scope

Run from the problem root with assertions enabled, python-flint,
SymPy and a C++17 compiler. The new estimates are outside Lean.
Below \(L\), the [full angular proof](../../ORDER_ZERO_CONNECTIVITY.md)
extends the circle and arc counts to every positive \(K\).
The prescribed-slope bound in this proof uses \(K\ge L\).
The [subsequent continuation](slope_counts/local.md) reaches \(K_0/4\).
The [all-level theorem](zero_strip.md) counts all \(7/25\le\beta\le25/7\).
A [separate argument](zero_faces.md) treats all sufficiently small
positive \(K\).

~~~sh
python3 -B zero_attachment.py
python3 -B zero_blocks.py
python3 -B research/detached/zero_radial.py
python3 -B research/detached/zero_band.py
~~~
