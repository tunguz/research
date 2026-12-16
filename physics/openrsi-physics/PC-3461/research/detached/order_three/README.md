# Order-three connectivity for negative Λ

**15 December 2026.** Use ordered axes, \(\Lambda=-1,\ c=1\), and
let the endpoint slope ratio vary. Complete the order-three space
by including its affine resonances. Write
\[
 K_3=\frac{1803860928}{42180533641},\qquad
 M_3=0.04276568038184674045188921591777\ldots .
\]
The maximum has a [rigorous rational enclosure](../../../THREE_GLOBAL.md).
For every \(0<L<K_3\), the part of the completed space with
\(K\ge L\) is a closed disk. The non-affine fibers for all positive
angular constants are as follows.

| Angular level | Positive sign | Negative sign |
|---|---|---|
| \(0<K<K_3\) | One open arc | One open arc |
| \(K=K_3\) | Empty | One open arc |
| \(K_3<K<M_3\) | Empty | One circle |
| \(K=M_3\) | Empty | One point |
| \(K>M_3\) | Empty | Empty |

Below resonance both ends of each arc limit to the two Kerr
profiles at the same \(K\). Over all \(K>0\) each signed locus is
path connected and its closure meets Kerr. **There are no detached
order-three components.** The [last comparison](next43.md) completes
the lower interval without taking a geometric limit at \(K=0\).

These are computer-assisted results outside Lean. The [prescribed
slope theorem](../../../THREE_WIDE.md) retains its earlier lower
cutoff \(L'=K_3\exp(-11/696200)\).

## Why one test per profile suffices

An order-three profile has three simple interior zeros of
\(W=G_{xxx}/G\). The sign in the table is the sign of inward
\(W\) at the first axis. Reversing the fixed coordinate exchanges
the axes and negates \(W\). The three zeros supply another minus
sign, so the inward signs **agree**. Both signs need testing, but
either end can be used within each sign.

For the [divided shot](../../../UNIFORM_SHOT.md) put \(F=I-4\).
Each interval cover proves that at every possible non-affine
match some presentation has \(dF|_{\ker dK}\ne0\). By
[analytic reversal](../README.md#only-one-end-needs-to-pass-the-test)
this gives a smooth solution surface and regular angular projection
in both presentations. The axis selection need not vary continuously.
In particular, a tie must survive the orientation tests. At the
two affine marks below \(K_3\), the [local sheet](../../../BIFURCATION.md)
has nonzero angular derivative in its tilt coordinate. The marks
are smooth sections of \(K\) there.

* For \(0<K\le1/128\) the [last 43 squares](next43.md), [lower
  refinement](lowest.md)
  and [fine cover](band.md) use the central-flux choice for both
  signs, with common levels at \(1/1024\) and \(1/256\). The [strip
  test](flux.md#order-three-bounds-for-the-entire-lower-band)
  restricts the inputs independently of the derivative estimates.
* For \(1/128\le K\le5/128\) choose \(Q_x/\sqrt Q\ge0\)
  at the **second mode zero**. This zero is carried to itself by
  reversal, which negates the quotient. The [middle-zero proof](middle.md)
  brackets it using two strict signs of the divided mode. This
  avoids locating that zero to high precision.
* From \(5/128\) to the earlier disk choose the end by
  [central flux](reversal.md). The [positive](positive.md) and
  [negative](negative.md) calculations use different tests at the
  regular return. Write \(H_+\) and \(H_-\) for their actual binary64
  upper endpoints, obtained from .0427648 and .0427646 respectively.
  Both exceed \(K_3/(1+11/696200)>L'\), and both are below \(K_3\).

For \(0<L<L'\), take a closed band from \(L\) to a level strictly
inside the earlier disk and below both upper endpoints. Choose a
smooth vector field \(X\) on the completed surface with
\(dK(X)=1\), tangent to the two marked curves there. Local choices
in surface coordinates, adapted to the marks, patch by a partition
of unity. [Compactness](../../../COMPACTNESS.md) gives the flow
throughout the band, with the fields defined also near its boundary.
The flow identifies all completed circles, their marks and the two
signed arcs. It exhausts the lower fibers since any point can flow
up to the top level. Gluing this cylinder to the [upper disk](../../../THREE_WIDE.md)
proves the claim, including attachment of the negative levels above
resonance as \(K\) varies. For \(L'\le L<K_3\) the earlier disk has
no critical point below \(K_3\), so the same flow removes a collar
from its boundary. Any two points of the same sign lie
above some common \(L>0\), giving path connectivity on the full range.

## Interval coverage

The [cover below \(1/1024\)](next43.md) completes all 43 squares
touching \(g=0\) that survived the previous tests. For columns 98
and 99 the final step allows a [sample after the second zero](second43after.md).
The [checker](negative43.py) verifies that the 429 panels in the last
refinement cover every angular level between the small-level comparison
and \(1/4096\).

The [two intervals above \(1/1024\)](lowest.md) use 371 panels.
All 185 squares pass on \([1/1024,1/512]\), and all 170 required
after angular exclusions pass on \([1/512,1/256]\).
The proof includes a [return estimate](lowhigh.md) that works
without a positive lower cutoff on \(K\).

The [fine cover](band.md) on \([1/256,1/128]\) completes the
[coarse reduction](flux.md) with 514 panels over its 154 remaining
squares. Those panels give 32,784,662 terminal boxes and 9,302,207
strict tests. The separate table below begins at \(1/128\).

Each row is a complete cover for the indicated choice of axis.
Each starting square in \((128g,128q)\) has 56 tilted starting
intervals. A strict test rules out vanishing of the fixed-\(K\)
differential on a match. Counts of terminal boxes and tests do
not count solutions. Across the eight covers there are 125,758,189
terminal boxes, including 18,248,545 strict tests. The stated bands
include both endpoints.

| Band | Sign | Starting squares | Terminal boxes | Strict tests | Maximum depth |
|---|---|---:|---:|---:|---:|
| [\(1/128\le K\le 1/64\)](octave.txt) and [corner](corner.txt) | Both | 16,384 | 47,541,403 | 5,907,607 | 29 |
| [\(1/64\le K\le 3/128\)](lower.txt) | Both | 16,384 | 23,643,908 | 2,818,645 | 26 |
| [\(3/128\le K\le 7/256\)](sixth.txt) | Both | 16,384 | 9,276,195 | 945,969 | 20 |
| [\(7/256\le K\le 1/32\)](middle.txt) | Both | 16,384 | 7,798,936 | 773,051 | 19 |
| [\(1/32\le K\le 5/128\)](wing.txt) | Positive | 5,504 | 5,778,399 | 985,399 | 19 |
| [\(1/32\le K\le 5/128\)](negative_middle.txt) | Negative | 16,384 | 6,577,727 | 742,828 | 25 |
| [\(5/128\le K\le H_+\)](positive.txt) | Positive | 5,504 | 13,996,589 | 3,585,966 | 30 |
| [\(5/128\le K\le H_-\)](negative.txt) | Negative | 14,336 | 11,145,032 | 2,489,080 | 42 |

## Scope and quantitative bounds

This answers the order-three connectivity question with free endpoint
slope ratio. It does not count the intersections of each arc with an
arbitrary prescribed ratio below \(L'\). The corresponding connectivity
question at order four remains open.

The [flux-selected end](flux.md#order-three-bounds-for-the-entire-lower-band)
at every non-affine order-three match with \(0<K\le1/128\)
satisfies, for both signs,
\[
 8K/3<g<32K/3,\qquad 128g<9,\qquad 26<128q<124,\qquad
 11/16<w<15/16.
\]
Here \(g=G(0),\ p=P(0),\ w=p+K/(2gp),\ q=1-p/w\) in unit inward
slope. This improves on the [all-order bound](reversal_jets.md)
at small \(K\), and forces \(128g<1\) for \(K\le3/4096\).
For \(0<K\le1/512\) the [strict exclusions](lowest.md#bounds-independent-of-the-angular-derivative)
give \(43<128q<118\) and \(G_x(0)>1/45\) on every match.

## Reproduce the checks

From PC-3461 with Python assertions enabled, SymPy and python-flint,
run the [combined driver](connectivity.py) to check the constants,
saved covers, totals, angular joins and agreement with the classifier.

~~~sh
python3 -B research/detached/order_three/connectivity.py --records-only
python3 -B adjacent_caps.py
python3 -B verify_angular_orders.py
python3 -B angular_orders.py 1/200000 --order 3
~~~

For a fresh integration, use C++20 Clang, the floating-point
[environment and rounding assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic)
and the following command. It includes the lower cover and the four replays for
[the earlier disk](../../../THREE_WIDE.md).

~~~sh
python3 -B research/detached/order_three/connectivity.py --jobs 8
~~~

The initial runs generated every row by adaptive interval integration.
The record audit checks the partition and arithmetic totals without
reintegrating boxes. Fresh builds reproduced all 429 final panels
in columns 98 and 99 and the [associated reverse calculations](next43.md#reproduction).
The earlier verification also repeated the disk checks and representative
panels across solver modes. A complete second integration of every
order-three row has not been performed.

