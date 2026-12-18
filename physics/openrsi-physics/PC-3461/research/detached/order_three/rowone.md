# Flux-selected order three in the second strip of initial warp values

Consider non-affine order-three matches with ordered axes, free slope
ratio, \(\Lambda=-1,\ c=1,\ 1/256\le K\le1/128\). Choose the inward
axis using [central flux](reversal.md#flux-selected-axis), normalize
\(Q_x(0)=1\), and write
\[
g=G(0),\quad p=P(0),\quad w=p+K/(2gp),\quad q=1-p/w.
\]
[The preliminary cover](flux.md#the-remaining-derivative-problem)
left 40 unit grid squares to test on the row \(1\le128g\le2\).
Their union is \(41\le128q\le81\). In this rectangle the
[sign bound](flux.md#distinguishing-the-signs) forces positive
inward \(W=G_{xxx}/G\). We retain both signs in the integration.

**Result.** All 40 squares pass the [one-end
criterion](../README.md#only-one-end-needs-to-pass-the-test).
Every terminal box excludes a match or certifies that the fixed-\(K\)
differential of the divided shot \(F=I-4\) is nonzero on any match
in that box. Including the prior exclusions and the other squares
in that row gives
\[
 1/256\le K\le1/128,\qquad
 \text{failure of the angular derivative criterion}
 \quad\Longrightarrow\quad 128g>2 .
\]
Indeed (3) of [the parameter bounds](flux.md#order-three-bounds-for-the-entire-lower-band)
gives \(128g>4/3\), and every face at \(128g=2\) is covered.
This reduction alone does not settle connectivity on the band.

## Adaptive choices

The [driver](rowone.py) uses the [Edge solver](flux.md#additional-tests),
including its prior \(11/16<w<15/16,\ 3/32<K/g<3/8\) from the
[strip proof](flux.md#order-three-bounds-for-the-entire-lower-band).
All trajectory tests and the fixed-\(K\) direction are unchanged.
Only the initial grid, tilt heuristic, step numerator and choice of
bisection coordinate vary.

For the starting column \(j\), put \(m\) equal to the subdivision
factor. The grid denominator is \(128m\). The loops use
\(m\le i'<2m,\ mj\le j'<m(j+1)\), so the resulting \(m^2\) closed
squares cover the original square including the faces. As in the
[local pilot](orient_energy.md#local-tilt-pilot-at-four-difficult-returns),
use 40 trial bisections, centered differences with offset \(1/16384\)
and tilt coefficients rounded to multiples of \(1/65536\), clipped to
\([-128,128]\). Give each smaller square its own tilt
\[
   z=w-s_1(g-g_0)-s_2(q-q_0)
\]
at its center \((g_0,q_0)\). The total shift is bounded by
\(2\cdot128/(256m)=1/m\le1\). Hence the usual 56 intervals spanning
\([-1,49]\) still cover all admissible values, independently of the
trial results. When subdividing, choose the coordinate maximizing
\[
  (1+|s_1|)r_g,\qquad C_q(1+|s_2|)r_q,\qquad C_zr_z .
\]
The weights only decide which coordinate to bisect. The
[exact dyadic checks](middle.md#interval-cover) apply at every
split. The step numerator is at most .31, within the previous
bounds for the degree-14 integrator. At depth \(d\), the initial
coordinates \(g,q\) are multiples of \(1/(256m\,2^d)\) with
absolute value at most one. The coordinate \(z\) is a multiple of
\(1/(64\,2^d)\) with absolute value at most 49. As a second check
of exact representation the verifier requires
\(\max(256m,49\cdot64)2^d<2^{53}\) at the attained maximum depth
in every record. The tilted \(w\) itself uses interval arithmetic.

| Initial \(j\) | \(m\) | Step numerator | \(C_z\) | \(C_q\) |
|---|---:|---:|---:|---:|
| 41–54 | 1 | .31 | 5 | .875 |
| 55–64 | 2 | .31 | 12 | .625 |
| 65–68 | 4 | .308 | 32 | .625 |
| 69–71 | 8 | .305 | 92 | .625 |
| 72–75 | 8 | .29 | 180 | .625 |
| 76–80 | 16 | .285 | 348 | .625 |

## Replay

Each line of [the records](rowone.txt) starts with \(j\), step
numerator, \(C_z,C_q,m\), then the four grid limits and nine
[standard counters](middle.md#positive-sign-on-the-adjoining-band).
The verifier checks each full original square individually. The 40
squares give 1,846 smaller squares and 103,376 initial boxes. The
integrations used 533,245,484 sampled states, with 4,593,464 terminal
boxes, 1,026,305 strict derivative tests and maximum depth 31.
These counts measure solver operations. Multiple boxes can meet the
same solution.

Run the first command from PC-3461 for the saved records, the
second for fresh integrations of this row. Adding `--sample` to the
second command repeats just columns 41, 63, 67, 70, 72 and 80, one
per configuration. Fresh integrations of these six columns reproduced
the recorded counters. A second full integration of all 40 squares
was not performed. To repeat the earlier strip integrations, also
run the [prior verifier](flux.md#reproduction).
The [arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic)
are unchanged. This calculation is outside Lean.

~~~sh
python3 -B research/detached/order_three/rowone.py --records-only
python3 -B research/detached/order_three/rowone.py --jobs 8
~~~
