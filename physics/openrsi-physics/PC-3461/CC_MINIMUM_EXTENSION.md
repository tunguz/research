# A wider C–C interval at every order

Use the order, endpoint values \(\lambda_i\) and minimizing
coordinate \(f=\min_i\min(\lambda_i,1/\lambda_i)\) of
[the all-order proof](CC_MINIMUM.md). This is a statement about
**zero angular constant** with a local consequence at positive
angular constants.

**Theorem.** All conclusions of that proof hold through
\(f\le59/64\). Any minimizing endpoint is a regular coordinate
there, including either endpoint in a tie. A compact C–C component,
a nontransverse C–C match or a C–C limit of detached profiles
at any fixed order would require
\[
              59/64<\lambda_L,\lambda_R<64/59.
\]
On each allowed signed locus, for each \(0<c\le59/64\) the number
of matches with \(f=c\) is two, one or zero according as \(c\)
lies below, at or above the maximum on the two-ended component.
Every match in the covered range has a neighborhood in which
the nearby positive solutions are attached to Kerr at their
own level and regular for projection to \(K\).

**Proof.** The earlier interval ends at \(224/256=7/8\).
Add the sectors \(224\le i<236\) of both pairs. In pair 4 set
\((p_0,D)=(r,r\theta)\), \(0\le r\le8\), and in pair 5 set
\((p_0,D)=(r\theta,r)\), \(0\le r\le64\). For
\(\theta\in[i/d,(i+1)/d]\) with \(d=128,512\) respectively,
the minimizing coordinate at this end is \(\theta/2,2\theta\)
respectively. In both cases this covers
\([i/256,(i+1)/256]\). The last right endpoint is
\(236/256=59/64\). The shear displacement is still at most
\(8/(2d)\le1/32\). Throughout these sectors the two endpoint
values lie between \(f\) and \(1/f\), within the range of
[the middle bounds](CC_MIDDLE_BOUNDS.md). The inequalities for
\(L,H\) at the far axis use the lower bound of \(f\) on the
current box and hold independently of the number of zeros.

The [driver](cc_minimum_extension.py) reuses the original
[interval worker](cc_minimum.cpp) through its full radial-cover
routine. It changes only the work limit from 36 to 95 million
steps per sector and supplies a single-sector main function.
The old hash checks cover the original worker and both included
files. The new driver verifies the SHA-256 digest of the exact
generated translation unit before compiling it. The
[additional run](cc_minimum_extension_replay.txt) passed in all
24 sectors with 516,053,016 trial steps. Therefore the nonzero radial
derivative, equivalent to regularity of the minimizing coordinate,
holds on the entire enlarged interval. Apply the
[decreasing-path and graph argument](CC_MINIMUM.md#3-reaching-the-outer-charts)
with this cutoff. It only needs regularity at every minimizing
endpoint through the cutoff and compactness of the truncated
set. This proves the stated consequences.

The [subsequent energy proof](CC_ENERGY.md) extends the conclusions
through \(255/256\). Neither calculation gives a numerical
width in positive \(K\). The [separate order-seven probes](CC_ORDER_SEVEN.md)
are partial and are not inputs to this theorem.

## Replay

Run `python3 -B cc_minimum_extension.py` to check the old sources,
comparison algebra, dyadic coverage, new source digest and saved
rows. Use `python3 -B cc_minimum_extension.py --replay` to compile
and run the added all-order sectors and compare their output
with the recorded results. The default is six workers. All
[arithmetic requirements](SIMPLE_RAYS.md#7-arithmetic-and-replay)
of the base verification apply. This external interval proof
has not been formalized in Lean.
