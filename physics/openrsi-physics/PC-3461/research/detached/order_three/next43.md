# Order three below 1/1024

Take \(\Lambda=-1,\ c=1\), ordered axes and free endpoint slope
ratio. The sign is the inward sign of \(W=G_{xxx}/G\), the same at both
axes in order three. The two signs in this note both concern **negative
cosmological constant**. The [previous reduction](lowest.md) leaves
[43 closed squares](pre43.txt) in row zero of the flux-selected chart.
The horizontal variable in this note is \(128q\) and column \(j\)
means \(j\le128q\le j+1\). Write
\[
 g=G(0),\qquad p=P(0),\qquad w=p+K/(2gp),\qquad q=1-p/w .
\]
Thus row zero has \(0\le128g\le1\). The rectangular enclosures include
faces at zero. All geometric assertions require \(K>0\).

## Results

Let \(K_3=1803860928/42180533641\). At every \(0<K<K_3\)
there is exactly **one open arc per sign**. The two ends of
each arc limit to the two affine profiles at that same level.
Over all \(K>0\), each signed locus is path connected and
there are no detached order-three components. The [resonance
and upper diagram](README.md) are unchanged.

These assertions concern angular projection only. They leave the
prescribed-slope counting theorem unchanged.

## Exact coverage

On each accepted box the interval solver excludes a match or proves
regularity of angular projection at every possible match. In particular
a derivative-test leaf does not assert existence. The partition works
without continuing a numerical family from a known solution.

1. On \(1/2048\le K\le1/1024\) the [weighted
   solver](lowhigh.md) in strong mode covers all 43 squares. The
   [table](next43_band.txt) contains 588 panels. This step uses the
   return inequalities for either sign.
2. On \(0<K\le1/2048\), the [first two lobes](first43.md)
   cover columns 45–61. The [central comparison](center43.md)
   covers 75–77 and 81–85. The [terminal comparison and third-node
   test](right43.md) cover 86–88. The [second weighted
   table](next43_bottom.txt) covers 89–97 and 100. This leaves
   precisely 78–80 and 98–99.
3. On \(1/4096\le K\le1/2048\) a [further weighted table](next43_finer.txt)
   covers 77–81 and 98–99, including the five required columns.
   This is a complete angular band. These three weighted tables use
   the same variable grid, argument order and terminal counters as
   [the high-\(q\) solver](lowhigh.py). They have 972 panels,
   30,247,907 leaves, 6,066,863 strict tests and 4,768,866,964 states
   in total, with maximum depth 38.
4. On \(0<K\le1/4096\), [the central records](center43.txt)
   and [additional panels](center43_join.txt) finish 78–80. In
   particular the extra panels for 78 and 79 cover all of
   \(0\le g\le5/4096\). Every possible match in columns 75–85
   satisfies \(K/g>5/24\) by the strip estimate below, so this
   is sufficient. The central checker joins these ranges at every
   boundary in \(q\) and \(g\). The overlap with earlier estimates
   near \(g=0\) is intentional.
5. Only [columns 98 and 99](pre_negative43.txt) need additional tests.
   They have \(q>2/3\), which [excludes positive inward
   \(W\)](flux.md#distinguishing-the-signs). The [second-node
   comparison](second43.md) covers both down to the zero face,
   uniformly for \(0\le g\le2^{-20}\). The remaining
   [angular panels](negative43.txt) refine just these two columns.

## Closing columns 98 and 99

The [independent strip](flux.md) gives \(11/16<w<15/16\).
In a closed column the identity \(K=2gq(1-q)w^2\) implies
\[
 \frac Kg> f_j=\min_{d\in\{j,j+1\}}
  2\frac{d(128-d)}{128^2}\left(\frac{11}{16}\right)^2.
\]
For \(98\le j\le99\), the minimum is \(21175/2^{17}>5/31\).
Thus \(K\le S_0=21175/2^{37}\) guarantees \(g<2^{-20}\) and is
already covered by step 5. The other end of the strip gives
\(K/g<2(98/128)(30/128)(15/16)^2<1/3\).

The [refinement checker](negative43.py) starts with
\([S_0,1/4096]\) and these two columns. Its rows are the mode,
\(j,m,n\), step and two splitting weights, the two angular endpoints,
then the 13 forward counters beginning with mesh indices \(a,b,c,d\).
The mode selects the strong weighted solver, the second-node
solver, or that solver with the additional comparison below.
Each record covers
\([a,b]/(128m)\) in \(g\) and \([c,d]/(128n)\) in \(q\).
For \(x=c/(128n), y=d/(128n)\), monotonicity on \(q>1/2\)
shows a row covers every feasible \(g\) on \([l,h]\) provided
\[
 \frac a{128m}2x(1-x)(15/16)^2\le l,\qquad
 h\le\frac b{128m}2y(1-y)(11/16)^2 .
\]
The checker uses the exact binary64 angular endpoints as rationals.
It takes the union of the closed angular intervals on each common
\(q\) subdivision. All of \([S_0,1/4096]\) is covered on **every**
subdivision, including its two faces. This last table contains 429
panels, 16,251,099 leaves, 4,774,317 strict tests and 2,842,628,047
states, with maximum depth 46.

### Why a sample after the second zero helps

In the few most expensive strips the warp and its derivatives
already satisfy the strict inequalities for the left quadratic
comparison between the first and second zeros. The problem is
to place the right comparison. Waiting until just **after** the
second zero can make the required bound on \(GH\) available.
The [new argument](second43after.md) allows the right cut on
either side of that later sample. The two cuts still have exactly
one zero between them. A check on \(U,V\) in the reversed
orientation prevents a target from being skipped before any
exclusion that assumes it lies ahead.

The table uses 107 strong panels, 278 second-node panels and
44 panels with this additional test enabled. Those 44 panels
cover \(2^{-18}\le K\le2^{-17}\) and
\(98+112/128\le128q\le99+28/128\). They use 5,115,819 forward
states. The separate [reverse table](second43after_reverse.txt)
uses 24 panels with 1,044,278 strict comparisons. These are counts
of interval computations.

An [independent audit](audit43.py) reads the raw mesh indices without
the solver drivers. It divides each of these two columns into 128
closed subintervals, and takes the angular endpoints \(0,S_0\) and
\(2^{-22},\ldots,2^{-12}\). For each of the resulting 3,072 tiles
it requires a single record spanning the entire tile and reaching
at least the necessary \(g\) height using the common bound
\(K/g>21175/2^{17}\). All tiles are covered. As a control,
omitting the 44 new records leaves exactly the 44 indicated tiles
uncovered by this table.

## From differential bounds to connectivity

Apply the [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
on each sign separately. Below resonance, adjoin the two Kerr marks
to that sign. The [local sheet](../../../BIFURCATION.md) has a smooth
boundary at the marks on this side, with \(K\) a submersion along the
boundary. On a closed band away from zero and resonance this completed
side is compact by [properness](../../../COMPACTNESS.md). Indeed a
limit of this sign can only have the same sign or be an affine
resonance. A vector field lifting unit angular speed and tangent to
the marked curves therefore identifies all levels in the band, as
in the [upper transport proof](README.md#why-one-test-per-profile-suffices).
This argument needs regularity only on the chosen side.

For each sign transport the known arc at \(1/1024\) to any
smaller positive level. This is onto because every profile at
the lower level flows up to the known level. Hence both signs
have one arc at every such level. Each profile can be joined
to the corresponding connected upper locus in a compact band.
No uniform flow time estimate as \(K\) tends to zero is required.
Adjoining both marked curves and gluing the resulting cylinder
to the upper disk gives a closed disk over \(K\ge L\) for
each \(0<L<K_3\). No flow across \(K=0\) is used.

## Reproduction

Run from the project root with Python assertions enabled. The
[arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic)
apply to all the C++ solvers.

~~~sh
python3 -B research/detached/order_three/audit43.py
python3 -B research/detached/order_three/next43.py --records-only
python3 -B research/detached/order_three/connectivity.py --records-only
python3 -B research/detached/order_three/connectivity.py --jobs 8
python3 -B verify_angular_orders.py
~~~

The first three commands audit the tables and exact joins. The fourth
freshly integrates all panels, including the historical proof. For a
focused replay of just the 429 final forward panels run
`python3 -B research/detached/order_three/negative43.py --jobs 8`.
The [base calculation](second43.md) and [later comparison](second43after.md)
have separate replay instructions for their reverse sweeps.

All new rows were produced by interval integration. Fresh builds
reproduced every counter in all 429 final forward panels, including
the 44 using the later sample. They also reproduced all 100 panels
in the base second-node calculation, all 24 additional reverse panels
and both inherited 156-panel reverse sweeps. In the other charts the
replays covered representative panels. A complete second integration
of the entire order-three proof has not been performed. The interval
calculations and the connectivity argument remain outside Lean.

