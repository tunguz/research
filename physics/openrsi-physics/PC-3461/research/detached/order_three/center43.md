# A uniform strip at the small axis for columns 75–85

Use the [flux-selected axis](reversal.md#flux-selected-axis),
\(Q_x(0)=1\), with free returning slope. Write
\(g=G(0),\ p=P(0),\ D=K/(2gp),\ w=p+D,\ q=D/w\).
In the range
\[
 0<K\le 1/2048,\qquad 75\le 128q\le86,\qquad 0<g\le2^{-13},
\]
every non-affine order-three match has nonzero angular differential.
Both initial signs are included. The closed boxes extend to \(g=0\)
so there is no positive lower cutoff. All physical claims require
\(K>0\).

By the [independent strip proof](flux.md) any such candidate in
row zero has \(11/16<w<15/16\). Thus
\[
  K/g=2q(1-q)w^2 >
  2\,\frac{86\cdot42}{128^2}\left(\frac{11}{16}\right)^2
  > 5/24 .
\]
**With the [additional panels](center43_join.txt), every one of the
eleven full row-zero squares passes through \(K=1/4096\).**
The [standalone record](center43.txt) already gives the following ceilings.

| Column \(j\), where \(j\le128q\le j+1\) | \(g\) through \(K=1/2048\) | \(g\) through \(K=1/4096\) |
|---|---|---|
| 75–77, 81–85 | Entire row | Entire row |
| 78, 79 | Through \(1/8192\) | Through \(1/8192\) |
| 80 | Through \(1/4096\) | Entire row |

An entire row means \(0<g\le1/128\). In columns 77, 81 and 85
the panels reach \(g=10/4096\). Any larger value is impossible
because \((5/24)(10/4096)>1/2048\). In column 80, the analogous
bound at \(g=5/4096\) suffices through \(K=1/4096\).

For each column with ceiling \(g_j\), the right edge minimizes
\(q(1-q)\). Since
\[
 \min_j 2g_j\,\frac{(j+1)(127-j)}{128^2}
    \left(\frac{11}{16}\right)^2 > \frac7{2^{18}},
\]
**all eleven squares** pass for \(0<K\le7/2^{18}\).
This last estimate uses the standalone record alone. The additional
panels cover the rest of columns 78 and 79 through \(K=1/4096\)
by reaching \(g=5/4096\) in each, as in the column 80 argument.

## The two cuts

Use the [weighted return inequalities](lowhigh.md) with the initial
variation \(\chi\)
\[
 16(\delta g,\delta q,\delta w)=(-g,-3q(1-q),(2-3q)w).
\]
This gives \(16(\delta p,\delta D)=(2p,-D)\), so \(\delta K=0\).
For \(G_{xx}(0)<0\), we can also use
[test 2 at the opposite axis](zerolimit.md).
In the quadrant count, stage at least three and \(v>0\) on a
three-node match locate the positive lobe between zeros two and three.
The [original gate](zerolimit_gate.hpp) records a strict positive quadratic form
at a cut satisfying the left inequalities. It accepts only with a
witness on the same lobe at or after that cut with
\(G>.80,\ r<-1.90\). The reverse sweep and the comparison between
the two cuts then give the strict derivative conclusion. In particular
the input and sign normalization are shared by the two tests.

At \(q=2/3\), the \(w\)-component of \(\chi\) vanishes.
The panels marked `radial` instead take
\(16(\delta g,\delta q,\delta w)=(g,0,-w/2)\).
This also gives \(\delta K=0\), and the \(w\)-component
stays away from zero in the strip. These panels use only the
single-end tests, with the opposite-end gate removed.

## A second way to order the cuts

In panels marked `dichotomy`, allow the following alternative witness
at or after the positive quadratic cut, on the same lobe.
Writing \(b=-r\), require
\[
                  G>.67,\qquad b>19/8 .
\]
The old cut conditions remain unchanged. This can certify the
derivative even when the lobe ends before \(G\) reaches .80.

On the remaining lobe \(G_{xxx}>0\), so \(U,A>0\) persist from
the positive quadratic cut until the node and \(G\) increases.
As long as \(G\le4/5\), at contact with \(b=19/8\) we have
\[
 b_s=2+b^2/2-6G\ge 2+(19/8)^2/2-24/5>0 .
\]
Thus either \(b>19/8\) at the node or \(G\) has already crossed
\(4/5\). In the latter case start at the crossing, or at the
witness if it is already above \(4/5\). The [energy argument](zerolimit.md)
then preserves \(b>1.77\) to the node. At the node the
energy forces \(t<0\) since \(G>2/3\) and \(r<0\). Reversing at
the opposite axis therefore gives a first reverse node with
\[
       t>0,\quad A<0,\quad r>1.77,\qquad
       G>4/5\quad\text{or}\quad r>19/8 .
\]
The same necessary conditions hold with the original witness.

Repeat the [first reverse sweep](zerolimit.cpp) for
\(0<K\le1/2048\). Only one exclusion needs to change.
If \(U\ge0\) or \(A<0\), the [convexity argument](zerolimit.md#common-reverse-exclusions)
still gives \(A<0\) through to the node. When \(G<4/5\)
and \(r<19/8\) at such a sample, \(G\) stays below \(4/5\)
and \(r_s<0\) at contact with \(19/8\). Both alternatives are
then impossible. This replaces the former exclusion from
\(G<4/5\) alone. The earlier requirement \(r>1.77\) and the
conditions on the reverse quadratic cut remain unchanged.
The [modified sweep](center43_reverse.txt) covers the entire
\(64\times86\) reverse grid in 365,650 leaves and 3,469,962 states,
with 40,053 strict comparisons. The geometry and quadratic form
between the two cuts are exactly those of test 2.

As a check on the new test, the replay evaluates a single tilted
box in column 79 with \(g\) near .00015258, using identical steps.
The original witness leaves the box open after 122 states.
The additional witness accepts it at state 86. This isolated
example is excluded from the coverage totals.

## Coverage and reproducibility

Each row contains the test name, denominator \(d_K\)
of the tested upper angular bound \(1/d_K\), the column \(j\), grid factors \(m,n\),
step and two split weights, number of opposite-axis comparisons,
four indices \(a,b,c,d\), then the nine standard solver counters.
The covered rectangle has
\[
    128g\in[a,b]/m,\qquad128q\in[c,d]/n .
\]
The [checker](center43.py) splits the \(q\)-interval at every
panel edge, verifies that each closed strip has contiguous
coverage starting from \(g=0\), and takes the smallest upper endpoint
for \(g\) among these strips. For each grid cell, 56 ranges for the untilted
coordinate cover \([-1,49]\). The tilt changes \(w\) by at most
\(1/(2m)+1/(2n)\le1/16\). The forward difference in \(g\) avoids
negative trial inputs. Finer trial bisections and rounding the tilts
to multiples of \(2^{-24}\) help near the narrow transitions.
Only the clipped tilt bound matters for coverage.

Before every bisection the executable asserts a radius of at least
\(2^{-45}\) in the chosen coordinate. All initial radii are powers of two except
the two wide \(w\) intervals \([4,16]\) and \([16,49]\).
These are eliminated immediately by the strip bound, even with
the tilt. Thus every split uses a power-of-two radius
and the untransformed grid lies in \(2^{-46}\mathbb Z\), with
\(49\cdot2^{46}<2^{53}\). Both closed children retain their shared
endpoint. This uses the actual bisections and allows different
coordinates to account for the depth.

The 257 panels in this record cover 4,349,673 terminal boxes.
Of the 1,337,205 derivative tests, 16,181 used the reverse comparison.
The forward sweeps visited 713,790,035 states and reached depth 34.
These totals exclude any additional panels supplied separately.

With the 320 additional panels the forward totals are 577 panels,
7,493,335 terminal boxes, 2,296,066 derivative tests, 77,065 reverse
comparisons, 1,415,301,972 states and maximum depth 36. The new
panels overlap part of the earlier coverage, so these totals count
the actual work in all the panels.

Run from PC-3461 with assertions enabled, SymPy and C++20 Clang.

~~~sh
python3 -B research/detached/order_three/center43.py --jobs 4 --extra center43_join.txt
~~~

The two ceiling checks use only rows valid on the corresponding
angular range. The command checks the prerequisite flux records and weighted
inequalities, runs the original and modified reverse sweeps and repeats all forward
panels. Add `--records-only` to check the stored counters and
rational coverage without repeating the C++ integrations.
Omit `--extra center43_join.txt` to check the standalone record.
The optional `--extra` argument can be repeated to include
additional panels in the smaller-band check. With these, the
checker accepts overlapping strips and still rejects any gap.
The original flux enclosures can be replayed separately as in
[flux.md](flux.md). These certificates are outside Lean.
