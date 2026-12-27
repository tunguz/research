# Exterior comparison through the harmonic launch

[Fresh verifier](verify.py) · [Certificate](certificate.json) ·
[Signed Laurent arithmetic](laurent.py) · [Angular cover](mesh.py) ·
[Radial comparison](comparison.py) · [Controls](test_periodic.py)

Under the assumptions below, on the entire launch interval
\(1\le v\le 2\cdot10^{17}\) the physical wave is within **.000246**
of the incident first harmonic, with \(|Q|<.002770\). The energy on
the cylinder at launch satisfies \(Y_1(0)<.000159\). The calculation
also checks a more conservative set of bounds with the initial strip
used in the [mass supplement](../../../paper/stage4_mass/exterior.tex).

| Strict upper bound | Original initial strip | Narrower initial strip |
|---|---:|---:|
| Travel in \(s\) | 68.677 | 68.887 |
| Maximum prefix over all three errors | .00029589 | .00024183 |
| \(\lvert\Delta Q\rvert\) at \(\xi=8\) | .00029560 | .00024159 |
| \(\lvert q\rvert\) there | .001629 | .001575 |
| \(k\) there | .000310 | .000283 |
| \(a\) there | .000542 | .000542 |
| Incident error | .000300 | .000246 |
| Absolute incident wave | .002824 | .002770 |
| Initial cylinder energy | .000172 | .000159 |

## Scope and input data

Use the variables of the mass supplement, with
\(s=\log(R_0/R_b)\), \(\xi=\log(r/R_b)\), \(a=e^{-\xi}b/b_b\),
\(Q=rh_r,\ q=h-\psi,\ k=g/b-1\), and \(d=1/(1+k)\).
Assume regularity, the RT clock and backward foot identity, the
[matched edge and taper bounds](../../turn-reconstruction/proof.md),
and the divided exterior barrier through \(s=iT\). The latter gives
\[
 |Q-e^{-5\xi/2}Q_b|\le .35(1-e^{-5\xi/2}),\quad
 |q|,|Q|\le .35,\qquad 0\le k\le k_b .
\]
For the edge, \(.26958<k_b<.50332\),
\(|Q_b|\le.202,\ |q_b|\le.340\). Matched errors in \(Q_b,q_b,k_b\)
against RT at equal \(s\) are bounded by \(1.7\cdot10^{-7}\),
\(8.5\cdot10^{-8}\), \(1.1\cdot10^{-6}\). Each RT edge field
including \(a_b=1\) differs from its proposed trace by at most
\(2\cdot10^{-14}\). The [boundary proof](../../turn-reconstruction/boundary/README.md)
identifies the same periodic proposal by the digest of the compressed
bytes. These are external premises to this calculation. No saved
range, flow, exterior, or frequency estimate is read.

Fix **any** integer \(i=n-4\ge40\). No upper bound on \(i\) is used.
Take \(C=3000,\ V_*=2\cdot10^{17}\), and write
\(R=C R_i\) for the unit of length at launch. The generator with
launch coordinate \(v=r/R\) has \(\xi=\log(Cv)\) on \(s=iT\).
The estimate beyond \(V_*\) uses only the divided barrier
\(|Q|\le.35\). No decay assumption at infinity is needed.

## 1. Exact residual calculation

The only trial functions used here are the final four fields of the
[raw periodic polynomial](../../../plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz).
In the order \(Q,q,k,a\) each is a dyadic polynomial in
\(T_j(1-\xi/4)\), \(0\le j\le60\), with coefficient rows of the
constant, 34 cosines and 34 sines at phase \(\theta=\pi s/T\).
The scale is \(2^{-64}\). The verifier checks all dimensions,
integrality, and parity under a half-cycle shift. A tilde will
distinguish a proposed field.

The equations to be bounded have residuals
\[
\begin{aligned}
 R_q&=q_\xi+q-Q,\qquad
 R_k=k_\xi-(1+k)(2q^2-k),\qquad
 R_a=a_\xi-(k-1)a,\\
 R_Q&=\omega Q_\theta+Q_\xi-a(Q_\xi+\mathcal F),\qquad
 \mathcal F=(2k-1)Q+2(1+k)q^3-3kq,\quad\omega=\pi/T .
\end{aligned}
\]
Here all entries on the right are the proposals. For the derivative
in \(\xi\), row \(j\) contributes \(-j/2\) times itself to each
lower row of opposite parity, halved at row zero. This follows from
\(T_j'=jU_{j-1}\) and \(d(1-\xi/4)/d\xi=-1/4\).
Lift a radial mode to \(\cos(j\alpha)\) with
\(\xi=4(1-\cos\alpha)\), and expand each cosine and sine in its two
exponential modes. A nonconstant radial or temporal split costs one
binary place. The radial derivative costs up to two more. A common
denominator \(2^{68}\) therefore suffices. The derivative in
\(\theta\) multiplies mode \(\ell\) by \(\mathrm i\ell\).

For the physical frequency, the reconstructed ray file supplies
midpoint and radius at scale \(2^{-320}\) for \(T,\nu\).
Use \(\pi=8\arctan(1/3)+4\arctan(1/7)\), by the tangent addition
law on the first quadrant. Keep 48 terms of each alternating series
and use the first omitted term for the upper endpoint. Round the
lower endpoint of \(\pi/T\) down on the \(2^{-68}\) grid. The
full remaining frequency uncertainty multiplied by the absolute
coefficient sum of \(Q_\theta\) costs less than
\(3.55\cdot10^{-22}\).

### Integer product and signed decoding

For a degree-\(m\) product encode \((j,\ell)\) at digit
\(j+607\ell+m(60+607\cdot34)\) in radix \(2^{384}\), using
separate real and imaginary signed integers. The indices are
nonnegative and additive. Since \(|j|\le60m\le300\), distinct
modes cannot collide. Products have denominator \(2^{68m}\).
To align two degrees increase both the digit offset and denominator
before addition. Use three real products for complex multiplication,
\((ac-bd,(a+b)(c+d)-ac-bd)\), with the
[GMP helper](multiply.cpp) only performing unsigned multiplication.
Python applies the signs. For every product the driver checks the
transmitted result modulo \(2^{61}-1\) and \(2^{127}-1\) and verifies
the bit length. Correct GMP integer multiplication is an arithmetic
assumption.

An upper bound on the sum of absolute real and imaginary components
is propagated by addition, absolute scaling and multiplication of
the bounds. This bounds every signed coefficient before extraction.
At each series operation the code checks that the bound is below
\(2^{383}\). Thus adding a bias \(2^{383}\) in *every* digit of the
final integer puts each coefficient in the ordinary unsigned digit
interval. The digit extraction is exact, including mixed signs.
Take the sum of absolute components after subtracting these biases
and undoing the denominator. This bounds the real supremum on both
circles. The resulting strict ceilings in the displayed order are
\[
 (4.186\cdot10^{-14},\ 8.686\cdot10^{-12},\
  4.851\cdot10^{-12},\ 3.629\cdot10^{-12}) .
\]
Use \(r_0=8.686\cdot10^{-12}\) for the three radial residuals and
\(r_1=3.629\cdot10^{-12}\) for transport, with grid rounding upward.

## 2. Real phase and radial ranges

Use \(N=4096\) equal intervals of \(\alpha\) and \(M=1024\) equal
intervals of \(\theta\) on \([0,\pi]^2\). Parity of the proposed
fields covers the rest of the temporal circle. Both endpoints are
included. Denote the scalar grid denominator by
\(D=78125\cdot2^{120}\), and the matrix denominator by \(P=2^{30}\).
At the dyadic angular nodes compute cosine boxes by positive
half-angle square roots on the first quadrant, rounding out by
integer square root, then reflect. The code checks that every
rounded basis entry differs by at most \(1/P\) from the exact entry
and has magnitude at most one. Sines are shifted cosines.

For each field and \(Q_\xi\), first round its coefficients to
multiples of \(1/P\), charging the exact sum of the discarded
magnitudes. Let \(M_c\) be the sum of absolute rounded *integers*.
Replacing both bases costs at most \(2M_c/P^2\), using telescoping
and the bounds one on both the true and rounded basis values.
Multiply the radial matrix first and floor the 69 resulting
coefficients to the \(1/P\) grid, costing \(69/P\). Multiply by
the temporal basis. Both signed matrix products and all intermediate
partial sums are exact since \(P(M_c+69)<2^{62}\) is tested before
evaluation. For each radial node take the largest magnitude over
all temporal nodes. For a coefficient array \(c_{j\ell}\) including
separate cosine and sine entries, the additional chord error is
\[
 \frac{10}{8N^2}\sum j^2 |c_{j\ell}|+
 \frac{10}{8M^2}\sum \ell^2 |c_{j\ell}|.
\]
This follows by linear interpolation in each angle, the contraction
of linear interpolation in the uniform norm and \(\pi^2<10\).
The bound at the larger of two incident radial endpoints, plus
all charges, therefore covers the closed radial interval for every
phase. The four maxima for \((|Q|,|q|,|k|,|Q_\xi|)\) of the proposal are below
\((.187322,.327646,.503298,.504389)\).

In particular the trial \(k,a\) are positive on \([0,8]\). Up to a
putative first zero, \(|\widetilde k|\le.51\) and the radial residuals
give
\(\widetilde k\ge.25e^{-1.51\xi}-\xi r_0\),
\(\widetilde a\ge(1-2\cdot10^{-14})e^{-\xi}-\xi r_0\).
Both minima at 8 are checked positive.

## 3. Characteristic domain and the narrower initial strip

For actual solutions put
\(\mathcal T=\partial_s+(1-a)\partial_\xi\). The radial equation
\(a_\xi=(k-1)a\) gives
\(e^{-\xi}\le a\le e^{-(1-k_b)\xi}\le e^{-.49\xi}\).
The log lapse equation gives \(g/b_b\le1.51e^{\xi/4}\), since
\(2q^2\le.245\), and integrating \((rb)_r=g\) gives
\(a\le1.23e^{-.75\xi}\). Along incoming rays,
\((\log(e^\xi-1))'\ge1-k_b\), by concavity of
\(c\mapsto1-e^{-c\xi}\) for \(0\le c\le1\).

Set \(B(s)=\int_0^s(1-k_b)\,ds'\). At RT, the inverse foot
derivative at the edge over one period equals \(e^{2\pi\nu}\).
The corresponding variational equation has coefficient \(1-k_*\).
Thus the integrated rate over one metric period is \(2\pi\nu\).
The matched error gives
\[
 B(12T)\ge12(2\pi\nu-1.1\cdot10^{-6}T)>12.6900.
\]
With initial strip \(0\le\xi\le\xi_0\), the boundary of the controlled
region is \(s_*=0\) through \(\xi_0\), then
\(B(s_*(\xi))=\log((e^\xi-1)/(e^{\xi_0}-1))\) through 1.
Beyond 1 continue it with derivative \(1/(1-1.23 e^{-.75\xi})\).

* At \(\xi_0=6\cdot10^{-6}\), the displayed lower bound gives
  \(s_*(1)<12T\).
* At \(\xi_0=4.8\cdot10^{-6}\), the extra time .21 adds at least
  \(.49\cdot.21\) to \(B\). Thus \(s_*(1)<12T+.21\).
  The code verifies each inequality by multiplying
  \(e^{B_{\rm lower}}(e^{\xi_0}-1)>e-1\).

Integration from 1 through \(\log(CV_*)\) costs at most
\(\log(CV_*)-1-(4/3)\log(1-1.23e^{-.75})\).
Adding \(12T\) gives less than 68.677, by cubing the exponentiated
inequality with positive terms. Even after the extra .21, the sum
is below \(40T\). This verifies the entire finite range up to
\(V_*\) for either strip. Inward radial segments in
\(\{s_*(\xi)\le s\le iT\}\) stay in the region. Backward incoming
rays from above 1 have nondecreasing \(s-s_*(\xi)\) in the
backward direction, and those between \(\xi_0\) and 1 have
nondecreasing \(B(s)-\log((e^\xi-1)/(e^{\xi_0}-1))\).
Hence the only incoming data for the estimate are those on the
initial strip. All maxima can be taken for a fixed finite \(i\),
and the resulting constants are independent of \(i\).

## 4. Checking the continuous radial inequalities

Take differences of actual and proposed fields at the same clock,
and set
\[
 w=|\Delta Q|,\quad z=|\Delta q|,\quad
 p=|\Delta\log(1+k)|+|\Delta a|/(1.1a).
\]
While \(p,z\le.001\), a trial cell with caps \(Q_*,q_0,k_0,D_*\)
for \(Q,q,k,Q_\xi\) gives simultaneous caps
\(q_*=\min(.35,q_0+.001)\), \(K_*=\min(.51,k_0+.002)\).
Indeed the global caps apply first, then
\(|\Delta k|\le1.51|\Delta\log(1+k)|\). Define
\[
\begin{aligned}
 A&=\max(0,2K_*-1),\qquad B=\max(6(1+K_*)q_*^2,3K_*),\\
 G&=\max((1+K_*)(2Q_*+3q_*),
         1.1(Q_*+D_*+2(1+K_*)q_*^3+3K_*q_*)).
\end{aligned}
\]
The upper derivatives obey
\[
 z_\xi\le w+r_0-z,\qquad p_\xi\le4q_*z+r_0(1+e^\xi),\qquad
 a^{-1}\mathcal T w\le Aw+Bz+Gp+r_1 e^\xi.
\]
For the second inequality the log difference contributes
\(-|\Delta k|\), cancelling the cost from the speed ratio because
\(\widetilde a/a\le1+1.1p<1.1\). For transport use the actual
diagonal, then bound the \(q\) derivative by the larger of the
two nonnegative terms in its difference. The derivative in \(k\)
at the trial fields costs at most \(2Q_*+3q_*\), because
\(|2q^3-3q|\le3|q|\). The remaining speed term involves
\(\widetilde{\mathcal F}+\widetilde Q_\xi\). The two coefficients
in \(G\) multiply separate summands of \(p\).

On the initial strip, the divided barrier gives
\(w\le1.7\cdot10^{-7}+2\cdot10^{-14}+1.901\xi_0\)
since \(2.5(.35+.202)+.52<1.901\).
Use \(z(0)\le8.5\cdot10^{-8}+2\cdot10^{-14}\) and
\(p(0)\le1.1\cdot10^{-6}+4\cdot10^{-14}\), and integrate dropping
damping. For the narrow strip improve this last input to
\[
 p(0)\le(1.1\cdot10^{-6}+2\cdot10^{-14})/1.2695+2\cdot10^{-14}.
\]
Indeed both edge metric values exceed .2695 by the matched bounds.
The mean value theorem for \(\log(1+k)\) gives the divisor. This
improvement uses only the **edge** metric floor.

Divide the remaining interval into 16384 panels with exact nodes
\(\xi_j=\xi_0+(8-\xi_0)(j/16384)^4\). Use all angular cells
possibly meeting the closed panel \([l,r]\), including both at seams.
Set \(h=r-l\), \(D_c=\max(e^{.49l},e^{.75l}/1.23)-1>0\).
Then \(a/(1-a)\le1/D_c\). Given left caps \(W,Z,P_0\), put
\[
 Z_0=Z+hr_0,\quad P_1=P_0+h(4q_*Z_0+r_0(1+e^r)),\quad
 \delta=h[A+h(B+4q_*hG)]/D_c .
\]
A supremum on any closed prefix with the bootstrap in force satisfies
\[
 W_c\le
 \frac{W+h(B Z_0+G P_1+r_1 e^r)/D_c}{1-\delta}.
\]
This is the algebraic result of inserting
\(Z_c\le Z_0+hW_c,\ P_c\le P_1+4q_*h^2W_c\) into the transport
integral. Both integration intervals stay within the region by §3.
Use the right side for the new \(W\), the indicated bound on \(P_c\)
for the new \(P_0\), and
\(e^{-h}Z+(1-e^{-h})(W_c+r_0)\) for the new \(Z\). Every
\(\delta<.0002\). Every prefix maximum is less than .00035,
so a first bootstrap failure is excluded by continuity.
The exponentials are computed at scale \(D\), by reducing to
\([0,1]\), evaluating the degree-32 exponential sum by directed Horner
operations with upper tail \(2/33!\), then squaring outwards.
The positive reciprocal uses the appropriate opposite endpoint.

## 5. Incident harmonic and energy

At \(\xi=8\) sum the signed radial coefficients with \((-1)^j\)
before taking the temporal amplitudes. Bound each sine-cosine pair
by its Euclidean norm using integer square root rounded up.
For the first real harmonic \(G_1\) of the trial \(Q\) at this face,
the resulting bounds are
\[
 |G_1|<.002524,\qquad |G_1'|<.004603,\qquad
 |\widetilde Q-G_1|<3.090\cdot10^{-8}.
\]
Add \(z\) for the actual \(q\), use
\(1+k\le(1+\widetilde k)e^p\) and
\(a\le\widetilde a/(1-1.1p)\). This gives the face estimates
in the table.

On a prefix beyond 8 with \(|Q|\le H=.003\), the radial equations
bound \(|q|\le H,\ k\le K=.00032\) and
\(a\le a_8^+e^{-(1-K)(\xi-8)}\). Then
\[
 |\mathcal F|\le H+2(1+K)H^3+3KH=:F_+,\qquad
 \int_{s_8}^s a\,ds'\le
   \frac{a_8^+}{(1-K)(1-a_8^+)}=:\Delta .
\]
The same integral is exactly the phase lag
\(s-s_8-(\xi-8)\). The defect from \(G_1(s-\xi+8)\) costs the
face error \(w\), higher harmonics, and
\((F_++\sup|G_1'|)\Delta\). Adding the first amplitude gives
a strict bound below \(H\) in each case, closing the bootstrap.
Since \(e^8<3000\), all required labels on the launch cone lie
in this range. The phase is \(iT-\log(Cv)+8\), including scalar
sign reversal automatically.

At \(x=r/R=1\) integrate \((x(1-d))_x=2dq^2\) from \(e^8/C\).
With the computed face ceiling \(k_8^+\) take
\(\lambda=k_8^+e^8/C+2H^2<1\), so \(d_1\ge1-\lambda\).
Consequently
\(q_1^2-\log d_1/2\le H^2+\lambda/(2(1-\lambda))\).
The energy estimates follow using the actual integer bounds before
display rounding.

## Rebuild and controls

From the repository root, with the
[one-turn ray calculation](../../turn-reconstruction/README.md)
already run, use a new scratch directory.

~~~sh
set -e
d=review/positive-reconstruction/periodic
p=.venv/bin/python
w=$(mktemp -d)
trial=tmp/turn-reconstruction/all/trial/rays/rays.json
"$p" -E -B "$d/verify.py" --trial "$trial" --out "$w/default"
cmp "$d/certificate.json" "$w/default/certificate.json"
"$p" -E -B "$d/test_periodic.py" -v
"$p" -E -B "$d/verify.py" --trial "$trial" --out "$w/second" \
    --nr 8192 --nt 2048 --panels 32768
~~~

Python 3.12, NumPy, clang++ and GMP suffice. Add **--gmp PREFIX**
to the verifier for a nonstandard installation. The default rerun
matched the certificate byte for byte. Doubling all three resolutions
gives the same strict gates and a narrow defect below .00024523.
The nine tests exercise signed integer products, limiting modes and
mixed-degree cancellation, differentiated bases, interior angular
extrema, overflow rejection, direct rational exponential bounds,
parity, panel coverage, travel and failed bootstrap inputs.

In the certificate, the three transfer values at the endpoint,
prefix maxima, panel losses, all launch bounds, mesh upper bounds
and angular charges are integers in units \(1/D\). Exact fractions
are strings. The large intermediate cell and panel files have
digests in the certificate. Each panel row contains first and last
incident cell indices, updated \(W,Z,P_0\), loss and prefix bound
for \(z\), in that order. Reproduction assumes correct integer
arithmetic, parsing, GMP multiplication, bounded signed NumPy
operations and compilation. The program uses no Arb, Acb or FLINT.
