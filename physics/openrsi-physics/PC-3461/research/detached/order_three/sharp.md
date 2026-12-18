# Order-three interval covers in rows three and four

Use the [flux selection](flux.md) and the same normalization with
\(\Lambda=-1,\ c=1\) and free endpoint slope ratio. At the selected
axis let \(g=G(0)\), \(p=P(0)\), \(w=p+K/(2gp)\), \(q=1-p/w\).

**Claim.** At every non-affine match of order three with
\(1/256\le K\le1/128\) the
[one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
holds on both of these rectangles, for either inward sign.
\[
 \begin{aligned}
  4\le128g\le5,&\qquad78\le128q\le88,\\
  3\le128g\le4,&\qquad74\le128q\le82.
 \end{aligned}
\]
The first rectangle covers exactly the ten remaining squares in row four of the
[flux calculation](flux.md#the-remaining-derivative-problem). Together
with the other 88 squares there, the [regular cover](regular.txt)
and [parameter bounds](flux.md#order-three-bounds-for-the-entire-lower-band),
this confines any failure on this band to \(128g<4\). The [bottom
cover](bottom.txt) already restricts failures at \(0<K\le1/256\)
to \(128g<3\).

## Calculation

Run the [solver](middle.cpp) in edge mode, with exactly the tests
of [the flux calculation](flux.md#interval-implementation). The
independent [strip](strip.txt) proof supplies the input restrictions.
Edge mode imposes no condition on which way the central mode zero
is crossed. The covering method extends the [local tilt trials](orient_energy.md#local-tilt-pilot-at-four-difficult-returns)
to all 18 squares.

Subdivide each original square as a \(16\times16\) grid of closed
squares of side \(1/2048\) in \(g,q\). At each center
\((g_*,q_*)\), choose a new pair of tilts \(s,t\) and use
\[
       z=w-s(g-g_*)-t(q-q_*).
\]
The slope estimates use 40 trial bisections and centered differences
with offsets \(1/16384\), rounded to multiples of \(1/65536\).
Every slope is clipped to \([-128,128]\). The total shift has
magnitude at most \(2\cdot128/4096=1/16\), so the usual 56 initial
intervals spanning \([-1,49]\) in \(z\) suffice. This argument only
uses the clip, irrespective of the accuracy of the trial integrations.

At each split the [middle cover rule](middle.md#interval-cover)
uses the following weights for \(z\) and step numerators.

| Row | \(128q_*\) | Weight | Step numerator |
|---|---|---:|---:|
| 4 | \([83,86)\) | 768 | .28 |
| 4 | All other columns in this calculation | 512 | .29 |
| 3 | All columns in this calculation | 384 | .27 |

The bisection guards still check the dyadic radius and parent
endpoints at every split. Even assigning all \(n\) splits to one
coordinate, the scaled numerators of all centers and endpoints
are bounded by \(4096\cdot2^n\) in \(g,q\) and by
\(49\cdot64\cdot2^n\) in \(z\). The record audit checks that these
fit in 53 bits at every recorded maximum depth. A box unresolved at
depth 55 aborts the entire calculation. All other numerical guards, the tangent
and the test for a regular right variation are unchanged.

## Records and reproduction

Each line of the [row-four record](sharp.txt) and
[row-three record](sharp3.txt) begins with the splitting weight
and step numerator. The next four integers record the fine grid
limits \(16i,16(i+1),k,k+1\) for row \(i\). At \(i=4\) the
indices satisfy \(1248\le k<1408\). At \(i=3\) they satisfy
\(1184\le k<1312\). Each \(k\) in the respective range occurs
exactly once. The corresponding closed stripe has
\(16i\le2048g\le16(i+1),\ k\le2048q\le k+1\).
Its 16 squares give \(16\cdot56=896\) initial boxes. The final nine fields are the
[usual counters](middle.md#positive-sign-on-the-adjoining-band).
Strict test counts refer to terminal boxes.

| Row | Lower column indices | Stripes | Leaves | Strict tests | States | Depth |
|---|---|---:|---:|---:|---:|---:|
| 4 | 78–87 | 160 | 1,282,480 | 378,802 | 187,586,697 | 29 |
| 3 | 74–81 | 128 | 2,605,804 | 820,884 | 427,252,517 | 28 |

Run the [checker](sharp.py) from PC-3461 with Python assertions enabled
and the [same arithmetic requirements](../positive_orders/README.md#3-interval-cover-and-arithmetic).

~~~sh
python3 -B research/detached/order_three/sharp.py --records-only
python3 -B research/detached/order_three/sharp.py --jobs 5
~~~

The first command checks the records, including the three initial
parameter covers. The second also integrates every fine stripe.
To repeat the initial covers themselves use [the flux driver](flux.py).
Every stripe was integrated during generation. A second run of the
checker reproduced all counters on the first stripe of each record
and the largest stripe by state count for each of the three weights
(\(k=1184,1248,1311,1327,1344\)). The other stripes have not
had a second integration. This calculation is outside Lean.
