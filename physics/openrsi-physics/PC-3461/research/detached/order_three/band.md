# Completing the order-three interval from 1/256 to 1/128

The [next lower calculation](lowest.md) starts with the 185
indices derived here and completes the band down through \(1/1024\).

We allow both inward signs and every ratio of the endpoint slopes.
Use ordered axes, \(\Lambda=-1,\ c=1\). At a non-affine order-three
match in the closed interval \(1/256\le K\le1/128\), the divided
shot \(F=I-4\) has a nonzero differential on the fixed-\(K\)
plane at a choice of axis. The choice can be made by
[central flux](reversal.md#flux-selected-axis). The calculation tests
all admissible profiles, including possible components that do not
arise by continuation from an affine profile.

The [one-end argument](../README.md#only-one-end-needs-to-pass-the-test)
then makes the angular projection regular. The [compact flow and
gluing argument](README.md#why-one-test-per-profile-suffices)
extends the previously proved fibers at \(1/128\) down through
\(1/256\), with both Kerr marks carried along the flow.

## Domain and subdivision

Use \(Q_x(0)=1,\ g=G(0),\ p=P(0),\ D=K/(2gp),\
w=p+D,\ q=D/w\), so that \(K=2gq(1-q)w^2\).
First apply the [flux bounds and coarse derivative tests](flux.md).
The strip test confines every possible match to
\[
 11/16<w<15/16,\quad 3/32<K/g<3/8,\quad
 0<128g<9,\quad 26<128q<124 .
\]
Its proof forbids discharging a box by a derivative test alone.
The regular tests dispose of \(128g\ge5\), and \(128g>4/3\)
follows from \(K\ge1/256\). The extra and narrow tests remove
another \(88+150\) unit squares. In the table \(i,j\) denote
the lower left corner of a **closed** square in \((128g,128q)\).
All column ranges are inclusive.

| Row \(i\) | Columns \(j\) | Squares | Method |
|---|---|---:|---|
| 1 | 41–80 | 40 | [Local tilts](rowone.md) |
| 2 | 35–69 and 71–99 | 64 | [Weighted subdivision](#second-row) |
| 3 | 69–73 and 82–108 | 32 | [Return inequalities with varying weights](highq.md) and edge tests |
| 3 | 74–81 | 8 | [Fine strips](sharp.md) |
| 4 | 78–87 | 10 | [Fine strips](sharp.md) |

Column 70 in row two is already in [narrow.txt](narrow.txt).
The [checker](band.py) constructs the complement of the coarse
covers by set difference. It verifies that the five sets above are
pairwise disjoint as sets of indices and exhaust all 154 entries
of band 1 in [coarse.txt](coarse.txt). Closed interval tests
include all common faces, including the shared angular endpoints.
No sign cut is needed to count a square as complete.

The 514 panels in this refinement produced 32,784,662 terminal
boxes, including 9,302,207 strict derivative tests. The solvers
visited 4,681,553,065 integration states. The largest subdivision
depth was 33. These totals exclude both the coarse covers and the
work below \(1/256\).

| Method | Panels | Terminal boxes | Strict tests | Maximum depth |
|---|---:|---:|---:|---:|
| [Row one](rowone.txt) | 40 | 4,593,464 | 1,026,305 | 31 |
| [Row two](rowtwo.txt) | 154 | 18,559,466 | 5,312,984 | 33 |
| [Row three, outer columns](highq.txt) | 32 | 5,743,448 | 1,763,232 | 29 |
| [Row three, central columns](sharp3.txt) | 128 | 2,605,804 | 820,884 | 28 |
| [Row four](sharp.txt) | 160 | 1,282,480 | 378,802 | 29 |

## Second row

[The driver](rowtwo.py) starts with the same integration and
[local tilt algorithm](rowone.md#adaptive-choices) as row one.
A record in [rowtwo.txt](rowtwo.txt) has the form

~~~text
j m step wWeight qWeight a b c d roots splits bound escape node cap hit depth states
~~~

The grid denominator is \(128m\), where \(m\) is a power of two
at most 16. The limits are \(a=2m,\ b=3m,\ jm\le c<d\le(j+1)m\).
This panel covers \([a,b]\times[c,d]\) in the refined grid. Adding
all the closed intervals \([c/m,d/m]\) for each \(j\) must give
\([j,j+1]\) with no gaps or interior overlaps. In columns 82–87
we use 16 strips of width \(1/16\) each in \(128q\).

On each refined square the independent tilt coefficients \(s,t\)
have absolute value at most 128. The shift from \(w\) is bounded
by \(2\cdot128/(256m)=1/m\), so the 56 initial intervals spanning
\([-1,49]\) suffice. Each panel has \(56(b-a)(d-c)\) initial boxes.
The bisection picks the largest of
\((1+|s|)r_g,\ q_*(1+|t|)r_q,\ w_*r_z\), with \(r_z\) the
radius of the tilted third coordinate. The weights and the step
numerator (at most the binary64 value of 0.315) affect efficiency.
Every successful step still requires the same interval validations.
The recorded depths keep all dyadic endpoint numerators below
\(2^{53}\), even if all splits fall on the same variable.

A terminal box either excludes a match or certifies a strict
fixed-\(K\) derivative on any match in the box by the
[edge tests](flux.md#additional-tests). An inconclusive box
requires a split. Reaching the depth limit with such a box aborts
the run. The checker also verifies that the sum of terminal counts
equals roots plus splits, as required for a binary forest.

## Restrictions below 1/256

The following are necessary conditions for failure of the angular
derivative test, with \(0<K<1/256\), at the flux-selected end.
The [coarse reduction](flux.md#the-remaining-derivative-problem)
leaves the 294 squares with \(i=0,1,2\) and \(26\le j\le123\).
[Ordinary edge tests](tiny.txt) exclude matches in 70 squares
without using a derivative sign. The [refined tests](lowmid.txt)
use the second-row format for all 39 columns from 81 to 119 at
\(i=2\), with four strips each in columns 115 and 116. Together
these cover **all of row two**, including its lower face.
Both use \(0\le K\le1/256\) as the interval input. The proof
only concerns \(K>0\).

| Lower calculation | Squares | Panels | Terminal boxes | Strict tests | Maximum depth |
|---|---:|---:|---:|---:|---:|
| Ordinary | 70 | 70 | 76,295 | 0 | 17 |
| Refined | 39 | 45 | 8,662,759 | 2,071,234 | 33 |

The [intermediate list](prelow.txt) uses the
same half-open index convention as [the coarse list](coarse.txt).
There are exactly 185 indices left, 92 in row zero and 93 in row one.
The sign table gives at most 115 positive and 75 negative candidates,
including five indices for which either sign is possible. In particular
\[
  128g<2,\qquad 28<128q<121
\]
at every possible failure, for either sign. The strict endpoints use
the passing neighboring closed squares.

Since \(pD=K/(2g)>3/64\) and \(p+D<15/16\), both \(p,D\) exceed
\(27/512\). Indeed \(x(15/16-x)\) is increasing from zero up
through \(27/512\), where its value is still less than \(3/64\).
At a possible failure \(g<1/64\), so
\[
 G_x(0)=p-2g(1-g)>
 27/512-2(1/64)(63/64)=45/2048>1/46.
\]

The [curvature comparison](flux.md#distinguishing-the-signs)
uses \(q_0=2(1-g)(1-g/w)/(3-2g)\). Positive inward \(W\) implies
\(q<q_0\), while negative inward \(W\) implies \(q>q_0\).
Thus any positive failure has
\(7/32<q<2/3\).
By concavity of \(q(1-q)\) and \(w>11/16\),
\[
 K/g>21175/131072,\qquad
 G_x(0)>11/48-63/2048>19/96.
\]
For a negative failure, \(q>2709/4180\), the value of \(q_0\)
at \(g=1/64,\ w=11/16\). This follows from monotonicity in both variables.
In particular \(D>57/128\).

An additional separation follows from
\[
 \frac23-q_0
 =g\left(\frac{2}{3w}+\frac{2(1-g/w)}{3(3-2g)}\right).
\]
For positive failures the bracket is greater than
\(32/45+(2/9)(1-1/44)>9/10\), so \(q<2/3-12K/5\).
For negative failures with \(q<2/3\) we have \(q>1/2\),
hence \(K/g>121/576\). The bracket is less than
\(32/33+2/9=118/99\), using \(1-g/w<1-2g/3\).
Thus every negative failure has
\(q>2/3-(7552/1331)K\), also immediate if \(q\ge2/3\).
For \(K\le1/2200\) this requires \(128q>85\).

### Next interval

For \(1/512\le K<1/256\) the 185 squares reduce further to
at most 170. A candidate in row \(i\) must satisfy
\[
 2\frac{i+1}{128}\left(\frac{15}{16}\right)^2
 \max_{y=j,j+1}\frac{y(128-y)}{128^2}>\frac1{512}.
\]
The product \(q(1-q)\) attains its maximum at an endpoint of each
grid interval since \(q=1/2\) is a grid line. The inequality is
strict because \(w<15/16\). This leaves \(28\le j\le106\) in
row zero and \(28\le j\le118\) in row one.
A positive failure has \(128q<1271/15<85\). The negative
sign still needs \(j\ge84\) in row zero and \(j\ge82\) in row one.
These bounds leave at most 114 positive and 60 negative candidates,
with four squares counted for both signs. Whether a candidate
square contains any solution is a separate question.

## Verification

The [lower complement](prelow.txt) concerns only \(0<K<1/256\).
It is tracked separately so that progress on that range cannot
substitute for any part of the closed band above.

From PC-3461 with assertions enabled, run one of the following.

~~~sh
python3 -B research/detached/order_three/band.py --records-only
python3 -B research/detached/order_three/band.py --jobs 8
~~~

The first verifies the domains, counts, algebraic inequalities and
joins of the fine and coarse records. The second also compiles the
solvers and repeats the integrations, including the partial lower
cover. These are computer-assisted arguments under the
[interval arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic).
The counters alone do not certify a differential inequality.
The integrations and the global flow argument remain outside Lean.

All records were generated by interval integration. A fresh build
reproduced six panels in row one, seven in row two (five whole
squares and two strips), two whole squares in the varying-weight
study and five strips in the other two rectangles. On the lower
interval it reproduced the 70 ordinary records and columns 81–83
of the refined tests. This is a sample of the integrations.
A full second replay is available through the command above.
