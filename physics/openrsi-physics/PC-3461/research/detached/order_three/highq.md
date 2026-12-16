# A regular return test with varying weights

Consider the [order-three flux calculation](flux.md) at
\(1/256\le K\le1/128\). The [new test](highq.hpp) concerns the
last quadrant of the divided mode at either sign. The proof of the
test is independent of which axis was selected. It compares
variations at fixed \(b\) as in the [order-two argument](../order_two/upper_cone.md).
Varying the weights with \(b\) permits earlier tests at lower
values of \(b\).

## State bounds

Set
\[
 b=-r,\quad B=b_s=2+b^2/2-6G,\quad U=\lambda u,\quad
 V=-\lambda v,\qquad j=V/U,\qquad h=bj .
\]
At an interior sample use a row \((b_0,a,d,\rho,L,H,c_G,c_A,c_U)\)
of the header if the [quadrant lower bound](middle.md) has reached
seven, \(b\ge b_0,\ |A|\le a,\ |U|\le d,\ B>\rho b^2\).
For \(\lambda>0\) require additionally
\[
       K\ge1/256,\qquad b^2>8/3,\qquad 27G<4+3b^2.
\]
The implementation imposes the sufficient comparison with the
binary64 rounding of 1.64, whose square exceeds \(8/3\).
A matched profile in that quadrant satisfies \(u>0,\ v<0\)
up to the axis, allowing equality at the starting cut initially.
Regularity at the axis gives \(h\to10/3\). Put
\[
 m=\frac1{3b_0^2}+\frac{1/2-\rho}{6},\qquad k=8/25.
\]
All rows pass the [exact checks](highq.py)
\[
\begin{gathered}
 0<\rho<1/2,\quad 6a<\rho(1-2\rho)b_0^3,\quad
 2d\le b_0 a,\qquad 0<L<10/3<H<6,\quad mH<1,\\
 3L-10+2L/b_0^2<0,\qquad
 3H-10-H((6+H)(1/2-\rho)/6+H/(3b_0^2))>0,\\
 mb_0\le k,\qquad (1/2-\rho)/4\le k^2 .
\end{gathered}
\]

First, \(B>\rho b^2\) persists throughout the remaining segment.
At a first equality the derivative would be
\((B-\rho b^2)_s=(1-2\rho)\rho b^3-6A\).
It suffices to prove \(A\le a\) while \(B\ge\rho b^2\).

* For \(\lambda<0\) this follows from \(A_s=-bA/2+U\) and \(U\le0\).
* For \(\lambda>0\) the [energy barrier](orient_energy.md) with
  \(z=1/3\) applies. It gives \(2<h<6\) and preserves
  \(9G\le 4/3+b^2\). Since \(b^2>8/3\), we get \(6G<b^2\).
  Thus \(U_s=(-b+Gj)U\le0\) for \(U>0\), and
  \(A_s\le-bA/2+d\) gives the required upper bound.

Now \(G\le1/3+(1/2-\rho)b^2/6\). Hence \(G/b^2\le m\), and also
\(G/b\le k\). For the latter use convexity of
\(1/(3b)+(1/2-\rho)b/6\) up to the intersection of the bound on
\(G\) with one, then use \(G<1\). The [ratio equation](orient_energy.md#proof)
\[
 h_s/b=3h-10+h(2-(6+h)G)/b^2
\]
has negative sign at \(L\) and positive sign at \(H\). Backward
comparison from the right axis gives \(L<h<H\). A zero of \(U\) at
the initial cut would then force \(V=0\) there too, contrary to
uniqueness. Thus \(0<Gj/b<mH<1\) and \(U_s=(-b+Gj)U\) preserves
\(|U|\le d\) for either sign. The equation for \(A_s\) and the
bound \(2d\le b_0 a\) now preserve \(|A|\le a\).

## Variations

On any regular right variation at fixed \(b\),
\[
 |\delta j|\le Z=C_G|\delta G|+C_A|\delta A|+C_U|\delta U|,
 \quad C_G=c_G/b^3,\quad C_A=c_A/b^4,\quad C_U=c_U/b^5.       \tag{1}
\]
Indeed the [variation equations](../order_two/upper_cone.md#variations)
with primes denoting \(B\,d/db\) on the reference shot are
\[
\begin{aligned}
 (\delta G)'&=6A\delta G/B+\delta A,\\
 (\delta A)'&=6A_s\delta G/B-b\delta A/2+\delta U,\\
 (\delta U)'&=U(j+6(-b+Gj)/B)\delta G+(-b+Gj)\delta U+UG\delta j,\\
 (\delta j)'&=(-j^2+6j_s/B)\delta G+(5b/2-2Gj)\delta j .
\end{aligned}
\]
In the last two lines the following identities eliminate \(G\)
from the numerators.
\[
 Bj+6(-b+Gj)=b[(1/2+2/b^2)h-6],\quad
 -Bj^2+6j_s=-(1/2+2/b^2)h^2+15h-60.
\]
The first bracket has absolute value at most \(6-L/2\).
The second polynomial increases with both \(h\) and \(b\),
since \((1+4/b_0^2)H\le15\). Thus its absolute value is at most
\[
 T=\max((1/2+2/b_0^2)L^2+60-15L,\ |15H-H^2/2-60|).
\]

Take \(D=|\delta j|-Z\) and \(x=5/2-2mH-dkc_U/b_0^5\).
The coefficient of \(|\delta j|\) in a lower bound on \(D'/b\)
is at least \(x\), using \(G/b\le k\). Each weight contributes
\(-C_i'/b\ge p_i\rho C_i\) for powers \(p_i=3,4,5\).
Using \(|A_s|/b\le a/2+d/b_0\), it follows wherever \(D>0\)
that
\[
  D'/b\ \ge\ xD+M_G C_G|\delta G|+
              M_A C_A|\delta A|+M_U C_U|\delta U|
\]
almost everywhere, with
\[
\begin{aligned}
 M_G&=x+3\rho-\frac{6a}{\rho b_0^3}
      -\frac{6(a/2+d/b_0)c_A}{\rho b_0^3 c_G}
      -\frac{d(6-L/2)c_U}{\rho b_0^4 c_G}
      -\frac{T}{\rho c_G},\\
 M_A&=x+4\rho+1/2-c_G/c_A,\qquad
 M_U=x+5\rho+1-mH-c_A/c_U .
\end{aligned}
\]
All four constants \(x,M_G,M_A,M_U\) are strictly positive for
each row, checked with the exact fractions of the binary64
constants. A strict violation would give \(D'\ge xbD\) and hence
unbounded \(D\) because \(\int b\,ds=-\log Q+\mathrm{const}\to\infty\).
A regular right variation has bounded \(\delta j\) by the axis
series, proving (1).

In code we adjust variations to fixed \(b\) by adding
\((\delta r/B)\,d/ds\) to each variation before computing
\(\delta U=\lambda\delta u+u\delta\lambda\).
The solver tests \(bv+[L,H]u\) for exclusion and uses
\[
 b^4|b\,\delta v+h\,\delta u|>
 |u|\left(c_G b^2|\delta G|+c_A b|\delta A|+c_U|\delta U|\right)
\]
for a violation of (1). As in the [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test),
this rules out a vanishing angular differential on a match.

## Computation

For the central-flux orientation the one-end criterion holds on **all
32 squares** indexed by \((3,j)\), \(69\le j<74\) or \(82\le j<109\).
Here the second index refers to the lower value of \(128q\).
The [neighboring calculation](sharp.md) covers the eight intervening
squares. Together these exhaust row three of the 154-square calculation.

| Mode | Squares | Terminal boxes | Strict tests | Sampled states | Maximum depth |
|---|---:|---:|---:|---:|---:|
| Edge | 26 | 3,413,021 | 762,326 | 421,868,839 | 29 |
| Cone | 6 | 2,330,427 | 1,000,906 | 407,613,036 | 29 |
| Both | 32 | 5,743,448 | 1,763,232 | 829,481,875 | 29 |

The initial interval integrations generated all these records. Fresh
integrations reproduced the records at \(j=95\) in edge mode and
\(j=87\) in cone mode.

The [records](highq.txt) use row \(i=3\) with \(128g\in[3,4]\).
Each line gives the mode, the lower \(128q\) index, the numbers
\(n_g,n_q\) of subdivisions per original side, the step numerator
and the two split weights \(w_*,q_*\). The last 13 integers are
the [ordinary four limits and counters](middle.md#positive-sign-on-the-adjoining-band)
on the refined grid. All pieces of the original square are present
with both endpoints. Each refined square uses its own tilt chosen
by 40 trial bisections at offset \(1/32768\), rounded to multiples
of \(1/65536\) and clipped at 128. Thus the total shift is at
most \(1/(2n_g)+1/(2n_q)\le1\) and the usual 56 initial intervals
still suffice. Each bisection selects the largest of
\[
 (1+|s|)r_g,\quad q_*(1+|t|)r_q,\quad w_*r_w
\]
with \(s,t\) the tilt coefficients. Mode edge uses the
[previous flux tests](flux.md), including the strip input bounds.
Mode cone adds the tests proved above. The changed numerical
heuristics do not affect the arithmetic assumptions or interval
tests. This is a computer-assisted proof outside Lean.

From PC-3461 run the [driver](highq.py) as follows.

~~~sh
python3 -B research/detached/order_three/highq.py --records-only
python3 -B research/detached/order_three/highq.py --jobs 8
~~~

The first command checks the inequalities and record arithmetic.
The second also regenerates and verifies every panel with Clang.
