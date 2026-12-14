# A second interval of regular C–C data at every order

Consider the limiting problem at \(K=0\) for the normalized negative
cosmological constant. At a C axis the three functions \(Q,G,P\)
vanish simply, and \(L=P/G\) has a positive limit. In unit inward
slope and inward volume coordinate \(y\), use
\[
      p=G_y(0),\quad D=G_{yy}(0)+2p,\quad \lambda=D/(2p)=L(0).
\]
The order counts interior zeros of \(W=G'''/G\). The two axes
are ordered. This is a computer-assisted argument outside Lean.

**Theorem.** For each order \(n\ge2\), at every prescribed
\(4\le\lambda_L<\infty\) there is exactly one C–C solution of that
order. Its left sign is negative. It is a regular point of matching
and the local matched space including positive \(K\) has coordinates
\((\lambda_L,K)\). All sufficiently close positive profiles are
connected to Kerr at their own angular level, after adjoining the
resonances.

Together with the [first interval](CONNECTED_SHOTS.md) this confines
any possible tangency or compact C–C component to
\[
        1/4<\lambda_i<4,\qquad \lambda_i\ne1,\qquad i=L,R .
\]
Indeed reflection supplies the same two tests at the other axis.
A compact component cannot meet a transverse graph that continues
along that graph to unbounded log slope ratio. The
[order-two argument](CC_ORDER_TWO.md) excludes that rectangle at
order two.

## 1. The shooting derivative

Take the shared C–C section and residual \(F(K,p,\lambda_L)\)
of [the boundary construction](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set).
We use the same estimates, enclosures and terminal tests as in
[the first interval calculation](CONNECTED_SHOTS.md#2-a-transverse-portion-of-the-cc-boundary-at-every-order).
The change of coordinates for the present portion is
\[
         D=r,\qquad p=r\theta,\qquad
         \theta=1/(2\lambda_L),\qquad 0<\theta\le1/8 .
\]
In the [axis series](verify_tail_faces.cpp) this is pair 5.
The radial derivative in the test is therefore
\(\theta\partial_p\) at fixed \(\lambda_L\). The
[quarter-interval estimate](TAIL_FACES.md) gives
\(3p/16+D/48\le1\), so \(0<r\le48\) and
\([0,64]\) suffices. The coordinate translation to the
intrinsic axis is again \(-2\). The removable estimate at
\(\theta=0\) now uses the pure \(D\) jet with quadratic
warp zero. Its converted \(L\) vanishes identically at the cut
by the [vertex series proof](TAIL_FACES.md#removable-relative-estimates).
The interval check only draws conclusions for the open side
\(r,\theta>0\). No affine data occur there.

For clarity, this uses the C germ right up to the small cut and
the regular \(J=0\) system from there. It does not assume an
endpoint bound on \(L\) uniform in \(\theta\). In particular
the power series uses the jets directly, without division by the
small axis value of \(p\). The upper bound \(G\le1\), the
subsequent zero of the velocity of \(\log(G^3 L)\) whenever
that velocity is positive, and the type C right axis are unchanged.
Thus the exclusions and derivative tests in
[the finite two-axis proof, §§1–5](SIMPLE_RAYS.md) apply.

The [interval driver](cc_second_edge.cpp) checks the entire
rectangle by exact dyadic subdivision. It calls the unchanged
axis and flow tests, including the terminal derivative test.
It uses the six gates and 129 vertex exit tasks certified by
[the first interval replay](connected_shots_replay.txt), with the
identical C++ implementation. The only successful ways to leave
a starting box are the jet bound, an exclusion of the reference
shot, an exclusion of its radial tangent, or a transfer to one
of these already certified regions. Failure to decide a box
requires both subboxes to pass. In particular the varying split
ratio in the driver is only a choice of which coordinate to bisect.

We obtain
\[
       F_p(0,p,\lambda_L)\ne0,\qquad
       \beta=k_R/k_L\ge [2(\exp(90)-1)]^{-1}.
\]
The second assertion follows from the same proper-time argument
as for the first interval. The starting cut is at most \(1/2\)
from \(-2\). The transfer requires positive intrinsic coordinate
\(x\). An actual match has at most two early integration segments
of at most 140 advances each of length at most \(1/4\), with
at most one vertex visit. While \(x\le0\) that visit lasts at
most ten time units. Taylor expansion from \(x=2\beta\) then
gives the stated bound.

## 2. Counting and attachment

Fix \(n\ge2\). By [interlacing](SIMPLE_ENDS.md), all these
solutions have negative left sign. The
[compactness and end description](DETACHED_CONNECTIVITY.md#2-compactness-and-the-two-ends-of-the-zero-set)
now gives a unique end with \(\beta\to\infty\), of type 2 over the
exterior of order \(n-2\). There \(\lambda_L\to\infty\).
On the present region \(\beta\to0\) is impossible by §1.
Consequently the projection to \(\lambda_L\) is proper over
\([4,\infty)\) and is a local diffeomorphism, also one-sided
at 4. Its finite count is locally constant. Every sequence with
\(\lambda_L\to\infty\) goes out the unique end by compactness
at bounded log ratio. On the end, \(\log\beta\) is a smooth
coordinate and the derivative of \(\lambda_L\) never vanishes
there once \(\lambda_L>4\). Thus the count is one at large
\(\lambda_L\) and hence on the entire interval.

As in [the first interval proof](CONNECTED_SHOTS.md#3-counting-the-boundary-solutions),
continue any compact segment from a given point to a point of
sufficiently large \(\log\beta\) into small positive \(K\)
by the local charts. The positive matches are regular with
the same order. The latter point still lies above the threshold
of the [large-ratio theorem](SLOPE_ARCS.md), giving the
connection to a resonance at fixed \(K\). All sufficiently
nearby positive profiles belong to this continuation by the
local matching theorem.

One also gets a neighborhood of the closed segment
\(g=0,\ D>0,\ 0\le p/D\le1/8\) in the
[direction triangle](RAY_BOUNDARY.md) where all positive
solutions at every order are attached and projection to \(K\)
on the additional sheet is regular. The same compactness
argument as in [the first exclusion](CONNECTED_SHOTS.md#5-a-uniform-exclusion-along-the-c-edge)
works with \(D\) as the active vertex. At unbounded orders
this closed segment misses the affine double end. At a fixed
order a degenerating slope is covered by the large-ratio
chart. With two simple slopes a C–C limit is covered by §1
and the other possible limits by the earlier two-axis and
vertex results. The uniqueness statement of the theorem
counts only C–C limits.

## 3. Replay

Use the [first interval replay](CONNECTED_SHOTS.md#6-arithmetic-and-replay)
for the common gates and exits. In the same environment run

~~~sh
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_second_edge.cpp -o /tmp/cc-second
/tmp/cc-second 0 6
/tmp/cc-second 1 6
~~~

The first argument selects one of the subintervals
\([0,1/256]\), \([1/256,1/8]\), with 104 and 160 angular tasks
respectively. The second argument is the number of workers.
Parts 2 and 3 are optional extensions beyond the claimed range
and are not used here.

Arithmetic assumptions and error bounds are those in
[the finite-axis verification](SIMPLE_RAYS.md#7-arithmetic-and-replay).
Use binary64 with nearest rounding, correctly rounded square root,
gradual underflow, no reassociation, contraction or excess precision,
and assertions enabled. Each sector has the full radial range.
Dyadic partitions and bisections check exact center displacements.
A budget overrun cannot certify a box.

The source digests for the interval proof are

~~~text
c4171eda9ac7aed7f4e01a9aefb9869aaf62be8c4a31d86d9f331a34c4f15f70  cc_second_edge.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~

On 12 December 2026 the strict arm64 replay with Apple Clang
21.0.0 certified all 264 angular sectors. The
[task output](cc_second_replay.txt) records 645,286 visited
axis boxes and 528,992,199 trial steps. To check the saved task
coverage independently run

~~~sh
python3 -B cc_second_log.py
~~~

For clarity, the commands above are the simplest way to repeat
the calculation. The recorded run split the work to reduce wall
time. Part 1 returned success on all 160 sectors. For part 0
we retained tasks 0 through 63 inclusive from the original
104-task driver, covering \([0,2^{-13}]\). Two independent runs
covered the remaining tasks with the identical verifier, changing
only the first two entries of the array named `low` to

* `1./8192, 1./4096` for 8 tasks,
* `1./4096, 1./256` for 32 tasks.

Both completed with success. The original part-0 process was
stopped during duplicate work after the whole range had passed.
Every retained line reports the result of an individual task
after its complete radial subdivision. The
[log checker](cc_second_log.py) reconstructs the dyadic
intervals from the task IDs and checks that the two parallel
groups are exactly tasks 64 through 103 of part 0. It checks
the successful output for each task, absence of gaps and
absence of overlap of interiors. This check of saved records
is separate from recomputing the interval enclosures.
