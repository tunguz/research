# Angular entry into the final cap

For the negative cosmological constant in the normalization of the
[order-three calculation](README.md), take a non-affine match with
\(K>0\). This argument works for either sign at any order. It does
not require an axis choice. Use
\[
 \frac{dx}{ds}=\sqrt Q,\quad A=G_s,\quad b=-Q_x/\sqrt Q,\quad
 B=b_s=2+b^2/2-6G,\quad X=2-b^2/4.
\]

**Cap test.** At a sample suppose that, for some \(0\le z\le 1/2\),
\[
 \begin{gathered}
 1458K>[z(6-2z)]^3,\qquad b\ge1,\qquad 4b^2+7z\ge5,\\
 B\ge0,\qquad 1+b^2+z\ge9G .
 \end{gathered}                                                     \tag{1}
\]
Then \(B>0\) at every strictly later interior point. From the
sample through the remaining interior segment,
\[
 2<h=\frac{bV}{U}<6,\qquad U=QG_{xx},\quad V=Q^{3/2}W,\quad
 W=G_{xxx}/G .                                                      \tag{2}
\]
In particular neither \(U\) nor \(V\) can vanish. At order three
the [divided mode](middle.md) satisfies
\(u>0,\ v<0,\ h=-bv/u\) throughout this segment.

The test strengthens [the earlier cap tests](../order_two/neg_low_phase.md#earlier-entry-into-the-terminal-cap)
on positive bands. For example at \(K\ge1/256\), one may take
\(z=1/3\), replacing the last condition by \(8+6b^2\ge54G\).
At \(b=2\) this permits \(G\le16/27\). The earlier choice
\(B\ge5X/8\) at \(b=2\) permits \(G\le9/16\). Both choices are
sufficient only with their own algebraic conditions.

## Proof

Write \(a=A/G,\ w=(\log(GP))_s,\ L=P/G,\ J=K/(GP^2)\).
By the [energy identity](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and \(K=G^3L^2J\),
\[
 \begin{aligned}
 6G-4+L+J&=-b(a+w)-a^2+aw-w^2\\
 &= b^2/4-3ba/2-3a^2/4-(w+(b-a)/2)^2,\\
 6G(L+J)&\ge18(K/4)^{1/3}>z(6-2z).
 \end{aligned}                                                       \tag{3}
\]
The last line applies the arithmetic-geometric mean inequality to
\(L/2,L/2,J\). Keep the same \(z\) from the sample to the axis.

Put \(f(X)=\max(0,2(X-z)/3)\). The last two conditions in (1)
are precisely \(B\ge f(X)\). While this holds, \(b\) is nondecreasing
and \(X\) is nonincreasing. At a contact \(B=f\), put
\[
 d=6G=6-2X-f,\qquad c=f(1+f'/2).
\]
Since \(X_s=-bB/2\), one has \((B-f)_s=bc-6A\).
At the corner \(X=z,\ B=0\) the derivative of \(f(X(s))\) is
still zero. If the boundary derivative were nonpositive,
\(a\ge bc/d\ge0\), so (3) would imply
\[
 3(2-X)c(2d+c)-(X+f)d^2+z(6-2z)d<0.                                  \tag{4}
\]
For \(X\le z\) the left member is
\(2d(z-X)(3-z-X)\ge0\). For \(X\ge z\) it factors as
\[
             \frac4{27}(X-z)(1+z)(27+7z-16X)\ge0 .
\]
The last factor is \(4b^2+7z-5\), nonnegative by (1) and
monotonicity up to the contact. This contradiction proves that
the boundary derivative is strictly positive at every possible
contact, including an initial equality. The inequality persists
and becomes strict. In particular \(b\ge1\) on the remaining segment.

The [mode equations](../order_two/neg_low_phase.md) yield
\[
 h_s/b=3h-10+\frac{h(2-(6+h)G)}{b^2}.
\]
At \(h=2\) the right side is \(-4+(4-16G)/b^2<0\). At \(h=6\)
it equals
\[
             \frac{4-8z+8(1+b^2+z-9G)}{b^2}\ge0 ,
\]
strictly positive after the initial sample. Since regularity gives
\(h\to10/3\) at the right axis, scalar comparison backwards gives
\(2<h<6\), including at the sample. Even in the case of equality
in the upper derivative test there, the constant function six
is a lower solution forward, so a solution attaining six could
not end below it. A first loss of \(U\ne0\) in this backward argument
would force \(V=0\) as well, excluded by uniqueness of the linear
mode system. At order three the inward endpoint signs agree. Thus
\(U/\lambda>0\) near the right axis for
\(\lambda=G_{xx}(0)\) at the left axis, and this sign persists
to the sample, proving the stated signs for \(u=U/\lambda\)
and \(v=-V/\lambda\).

## A second entry test at low warp

There is also an angular-independent test reaching samples with
\(Q_x\ge0\). It requires only
\[
                   d=1+b>0,\qquad 96G\le5d^2 .                        \tag{5}
\]
Then \(B>1\) through the rest of the interior segment, both
\(U,V\) keep their terminal signs and
\[
                     0< dV/U <12.                                    \tag{6}
\]

To prove this let \(P_*(b)=5(1+b)^2/96\). While \(G\le P_*\),
\[
              16B\ge3b^2-10b+27>16 .
\]
At a first possible upward contact, including an initial equality
with nonnegative relative derivative, one needs
\(A\ge 2P_* B/d\), hence
\[
 a+b\ge 2B/d+b=(11b^2-2b+27)/(8d)>0.
\]
The energy square in (3) alone, using \(L+J>0\), requires
\(3(a+b)^2<4(b^2+4-6G)\). But on the boundary, writing \(t=b-1\),
\[
 \begin{aligned}
 64d^2\big[3(2B/d+b)^2-4(b^2+4-6P_*)\big]
 &=187b^4-324b^3+994b^2-2052b+1243\\
 &=t^2(187t^2+424t+600)+(544t^2-288t+48)>0 .
 \end{aligned}
\]
Both quadratics have negative discriminant. Thus (5) persists.
For \(y=dV/U\) the mode equations now give
\[
 d\,y_s=By+\tfrac52 bdy-10d^2-Gy^2.
\]
At \(y=0\) this is strictly negative. At \(y=12\) the right
side is at least \(30-42d+59d^2/4>0\), with discriminant \(-6\).
The same backward comparison from \(y\to10/3\) proves (6),
including through \(b=0\). At order three (5) therefore excludes
a match whenever \(u\le0,\ v\ge0\), or \(dv+12u\le0\).

## Implementation and checks

| Lower bound for \(K\) | \(z\) | Sufficient lower bound for \(b\) in (1) |
|---|---|---|
| \(1/128\) | \(7/16\) | \(1\) |
| \(1/256\) | \(1/3\) | \(1\) |
| \(1/512\) | \(1/4\) | \(1\) |
| \(1/1024\) | \(3/16\) | \(1\) |
| \(1/2048\) | \(1/7\) | \(1\) |
| Any \(K>0\) | \(0\) | \(9/8\) |

Retain the checks \(B\ge0,\ 1+b^2+z\ge9G\). Alternatively choose
an upper bound on \(\max(0,9G-1-b^2,(5-4b^2)/7)\) for \(z\),
checking \(z\le1/2\) and the strict bound in (1) for the resulting
value. Test the polynomial inequalities by outward rounding.
For order three any of \(u\le0,\ v\ge0,\ bv+6u\le0,\ bv+2u\ge0\)
is then an exclusion. This is a necessary-condition test alone.

Run <code>python3 -B research/detached/order_three/orient_energy.py</code>
from PC-3461 for the [exact algebra checks](orient_energy.py).
The argument is outside Lean.

## One lower-band trial

For \(1/256\le K\le1/128\) the existing positive flux solver reached
its depth limit on \(2\le128g\le3,\ 70\le128q\le71\).
On this square the [combined solver](middle.cpp) passed **both**
signs with flux selection, the new angular barrier (1), a shorter
step (.31), tilted-coordinate weight 108 and the [order-two
scales](../order_two/pos_flux.md). Several changes enter this trial
together. Test (5) and the [optional variation sections](orient_return.md)
were not used. The square is a partial result only.

Run from the directory containing this file with C++20 Clang
and the [usual arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic).

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread \
  -DPC3461_THREE_SHORT -DPC3461_TWO_SCALED -DPC3461_THREE_FLUX \
  -DPC3461_THREE_CROSS -DPC3461_THREE_EARLY -DPC3461_THREE_ENERGY \
  -DPC3461_THREE_LATE middle.cpp -o /tmp/pc3461-three-energy
/tmp/pc3461-three-energy 1 2 3 70 71 .00390625 .0078125
~~~

The [ordinary record fields](middle.md#positive-sign-on-the-adjoining-band)
after the success label should be

~~~text
PASS 2 3 70 71 56 208585 46 1003 32427 106547 68618 32 28744617
~~~

## Local tilt pilot at four difficult returns

For the same band \(1/256\le K\le1/128\), the .31 step and
weight 108 reached depth 48 in four additional starting squares.
For each one, a square of side \(1/2048\) around the problem region
now passes both signs for the entire admissible third parameter.

| Starting indices \((128g,128q)\), lower left | Pilot indices \((2048g,2048q)\), lower left | Leaves | Strict derivatives | Max depth |
|---|---|---:|---:|---:|
| 2, 83 | 32, 1328 | 1,662 | 433 | 29 |
| 2, 85 | 34, 1364 | 8,504 | 2,895 | 31 |
| 2, 86 | 33, 1379 | 2,596 | 660 | 32 |
| 3, 85 | 48, 1362 | 5,537 | 1,796 | 31 |

The [pilot driver](orient_pilot.py) applies the changes to
[middle.cpp](middle.cpp) in memory. It uses the same flags as
above, step numerator .26, splitting weight 1024 and a tilt
estimated separately at each pilot center. The tilt uses 40
trial bisections and a centered difference with offset \(1/16384\),
rounded to multiples of \(1/65536\) and clipped at 128.
The proof uses only the clip. In each panel the total shift
has magnitude at most \(2\cdot128/4096=1/16\), so the original
56 starting intervals in the third coordinate still suffice.
Depth is measured within each new panel.

Run `python3 -B orient_pilot.py` from this directory. The complete
pilot took 3,458,888 sampled states. Its records use the same
fields as above with 2048 as grid denominator.

~~~text
PASS 32 33 1328 1329 56 1606 157 16 204 852 433 29 278268
PASS 34 35 1364 1365 56 8448 50 15 497 5047 2895 31 1656870
PASS 33 34 1379 1380 56 2540 337 16 186 1397 660 32 465868
PASS 48 49 1362 1363 56 5481 50 13 341 3337 1796 31 1057882
~~~

Each panel covers only \(1/256\) of its starting square. These four
passes establish neither coverage of the four starting squares nor
connectivity on the band.
