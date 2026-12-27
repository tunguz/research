# Four physical resets and the final moving section

Run from the repository root after generating the independent Stage 2
and Stage 3 certificates and the Stage 4 flow, profile and trapping
inputs.

```
.venv/bin/python -B review/escape-independent/reset/proof.py
.venv/bin/python -B review/escape-independent/reset/handoff.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/escape-independent/reset
```

The first command checks `proposal.json` and the second checks
`transfer.json`. Add `--write` to regenerate either report. Each report
pins its inputs by SHA-256. The fixed `groups.json` contains 47 positive
and 14 negative budgets in the order used by the postcut flow. The
transfer check prices each group independently before comparing to that
budget. These are conditional certificates. They need the signed small
family estimate at \(n-5\), the independently verified continuum flow
columns and the physical section identities.

## Construction from proposals

`templates.py` uses only the rational wave data and raw terminal
packets. Use \(d=.0000151\), \(U=24d\), \(m=100.15346556405219474910905\).
The shape packets at \(r=i2^{-27}\), \(-2\le i\le 2\), determine
polynomials of degree four in \(s=2^{14}r\). Each signed final family
uses nine nodes \(s=2|u|/U-1=i/4-1\), \(0\le i\le8\).
All cardinal polynomials are constructed by exact rational arithmetic.
The packet time variable is \(500\tau-257\) and the radial variable is
\(2y-1\). The two fields \(L,M\) have dyadic scales \(2^{-164}\)
on the predecessor stencil and \(2^{-104}\) on the two signed stencils.
Use the first 200-bit ray wave \(P\). Form the direction \(D\)
and quadratic profile \(Q_2\) by applying \(2+y\partial_y\)
to their respective 160-bit and 54-bit proposals.

Let \(Y=\int_0^y L\), \(E=Y(1)\), \(X=Y/E\), \(w=EM/L^2\),
and \(S=\tau-\log E\). The target wave \(G\) after sign restoration
is \(P+mrD+(mr)^2Q_2\) for a predecessor and the nine-node
interpolated cut template for either final family. At the two final
sections the proposed time \(a(s)\) interpolates the 88-bit cut times.
For a predecessor we generate a degree-nine midpoint proposal by Newton
iteration in power series on \(E(a)-\exp(a-T)\). No Newton error or
convergence rate is presumed.

## Direct signed residual over each whole interval

The new calculation substitutes \(a(s)\) *before* measuring
\[
 H=EM+L^2G(X),\qquad C=a-\log E-T.
\]
It bounds both as power series through order 9 for the predecessors and
13 for each final family. In particular it retains cancellations between
different amplitude nodes and between the terms of \(H\). The data in
`proposal.json` give final wave and clock defects below
\(2\cdot10^{-23}\) and \(1.43\cdot10^{-20}\), respectively, on
both signs. These concern polynomial fields, before transfer of flow
error.

`composition.py` substitutes the radial argument \(Z=2X-1\)
using Laurent pairs for Chebyshev modes. At each multiplication keep
all orders below \(n\) in \(s\), fixed radial span \([-N,N]\) and a
dyadic lattice. For a radial error use the absolute Laurent coefficient
sum, which bounds the real-segment supremum. For the true recurrence
\(T_{i+1}=2ZT_i-T_{i-1}\), let \(e_{i,j}\) majorize the error in
coefficient \(j\) of \(T_i\). Compare first with the recurrence in
\(Z_0\) alone. The new inhomogeneous term at step \(i+1\) costs

* twice the discarded product mass plus one rounding unit at each kept
  output position,
* twice the convolution of the argument quantization error with the
  computed \(T_i\) masses,
* \(2\sum_{k=1}^j\|Z_k\|_1 e_{i,j-k}\).

The first-order row costs the argument error itself. Since \(L>0\),
\(|Z_0|\le1\), and a recurrence impulse propagated \(l\) steps costs
\(|U_l(Z_0)|\le l+1\). Thus two cumulative sums of these charges
suffice, coefficient by coefficient. When accumulating the target,
use \(|G_{k,i}| e_{i,j}+|G_{k,i}-\widehat G_{k,i}|\,\|\widehat T_{i,j}\|_1\)
at order \(k+j\). A test isolates amplification of an input coefficient
that rounds to zero. The final multiplication by \(L^2\) also propagates
all those fees by positive convolution.

For the analytic remainder use a disk \(|s|\le d_*\), radius
\(2^{14}(.00075)\) or 64. Substitute the full time polynomials.
Write \(e=\sum_{j>0}|E_j|d_*^j<E_0\). On the disk
\[
 |X(s)-X(0)|\le b=
 \frac{\sum_{j>0}\|Y_j E_0-Y_0 E_j\|_1 d_*^j}{E_0(E_0-e)}.
\]
The sum of focal distances of \(2X-1\) is at most \(2+4b\).
Hence mode \(i\) costs at most
\((1+2b+2\sqrt{b(1+b)})^i\). This gives a disk bound on the numerator.
The log variation costs \(-\log(1-e/E_0)\). Each resulting disk
bound is multiplied by \((|s|/d_*)^n/(1-|s|/d_*)\) for its omitted
series. For the graph we divide by \(L^2\) and the minimum moving weight
*cell by cell* at the proposed section before maximizing. Its reported
coefficients already refer to powers of physical \(|r|\).

## Actual moving section

`bounds.py` uses 16384 angular cells
\(y=(1-\cos\theta)/2\). At the endpoints evaluate each low-order
Chebyshev series by complex ball DFT. The chord error is bounded by
\((\Delta\theta)^2\sum j^2|a_j|/8\). Expand in centered time powers
over the entire indicated windows, using absolute sums for combined
degree above two. This gives bounds for each field, its time derivative,
and its primitives. In every window \(L>.218, E>.298, S_\tau>3.30\).
The proposed times stay at least \(10^{-7}\) inside for predecessors
and \(9\cdot10^{-6}\) inside for final cuts. With terminal log-density
error at most \(10^{-9}\), positivity of averaging bounds the change
in \(\log E\) by the same amount. The proposed clock residual and
the speed floor therefore bracket the actual crossing strictly in the
window, with final movement below \(3.03\cdot10^{-10}\).

At a fixed label take the polynomial secant \(f_0\) of \(w+G(X)\)
with respect to \(S\) between the two crossing times. The interval
for \((w_\tau+G'X_\tau)/S_\tau\) encloses it, also in the coincident
case. Then \(w+G(X)-f_0(S-T)\) has equal nominal values at both
times. At the actual time, holding this secant fixed and differentiating
along the segment in \((\log L,M)\), the response to \((u,v)\) is
\[
 (E/L^2)v-2wu+
 \frac{w+f_0+(1-X)G'}E\int_0^y Lu+
 \frac{w+f_0-XG'}E\int_y^1 Lu .
\]
Retain both signed coefficients until taking absolute values. For
\(10^{-9}\) log error the image moves by at most
\(e^{2\cdot10^{-9}}-1<3\cdot10^{-9}\). Include all touching image
cells for \(G'\) and every polygon knot for the weight. Both outward
sums include the full radial cell containing \(y\). Divide by the
minimum weight on the entire image. Since the true \(X\) covers the
whole interval, this prices the restored wave on the full section.

## Signed recurrence

`handoff.py` uses \(B=41(2\cdot10^{-39})\),
\(\epsilon=1.85\cdot10^{-17}\), and
\(\mu_\pm=m\pm5.5\cdot10^{-14}\), with checks against the
independent spectral and profile bounds. For each group's upper
amplitude \(v\), start with \(r=v/\mu_-^4\) and
\(h=B+105\epsilon r+.015r^2\). The .015 is the required bound
for \(E_{n-5}\) supplied by the earlier family comparison.

For a predecessor the flow columns are constant, linear (per unit
amplitude), forcing (per \(r^2+\delta\), where \(\delta\) is
recorded as `d`), and weighted input. Apply them with coefficients
\((1,r,r^2+\delta,h+B)\). Check the absolute path guard, terminal
tube, amplitude cap \(3.63\cdot10^{-6}\) and weighted input cap
\(10^{-11}\). Replace \(h\) by the sum of the four physical responses,
the nominal weighted wave error and the nominal clock error times the
secant bound in weight units. Replace \(r\) by \(mr\).
Each of the four rows in `steps` gives the incoming amplitude cap,
running tube, terminal tube, nominal clock error and outgoing wave cap.
After four steps add
\[
 B+v\max((m/\mu_-)^4-1,1-(m/\mu_+)^4)
 (\|D\|_{q_w}+(v+r)\|Q_2\|_{q_w}).
\]
This covers detuning of the signed amplitude label. The final flow
columns have coefficients \((1,v/U,h)\). Check both signs on the
full allowed initial error of \(10^{-11}\). The physical gains for
these columns are below \((9.55\cdot10^{-17},1.785\cdot10^{-11},1586)\)
and \((9.55\cdot10^{-17},1.782\cdot10^{-11},1582)\).

On the positive branch, exact cardinal interpolation compares the
global wave template with the three local fits. Both are degree eight.
Bounding the cardinal sum by products of endpoint maxima on 1024
closed cells gives a factor below 12. Each weighted refit error is
below \(2.20\cdot10^{-22}\). The two adjacent groups use the
corresponding fit on their own side, both including the seam. Add
\(41\cdot10^{-14}\) to both signed launch prices. All recurrent
majorants are nondecreasing in the amplitude cap. Interval and
first-exit coverage are checked by rational arithmetic.

The eight-substep predecessor calculation gives physical gains below
1412.895 on input and \(2.949\cdot10^{-6}\) on forcing per
\(r^2+2\cdot10^{-25}\). The largest computed requirements including
the extra charge are below \(1.868\cdot10^{-9}\) on the positive
branch and \(2.295\cdot10^{-9}\) on the negative branch. Every
group uses less than 77 percent of its budget. The handoff also checks
each computed bound directly against `../flow/launches.json`, the
radii consumed by the postcut flow.
