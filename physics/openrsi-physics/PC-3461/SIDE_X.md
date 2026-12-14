# The side \(P\le1/10\) at \(1\le S\le2\) down to zero volume

Use the [double-end ratios](RATIO_FLOW.md#2-following-the-double-end)
and [axis jets](FAR_X.md) on ordered nonconstant regular stable
half-lines with unit inward slope. Write
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 P=P_i,\quad g=G(0),\quad D=K/(2gP),\quad
 B=g^2P,\qquad t=B/A,\quad V=-\log t,\\
 t_D=(1-2m)^2(1-m)/(2m^3),\quad S=t/t_D,\quad
 x=(1-m)/\sqrt P,\\
 U=\log B,\quad h=-\tfrac12\log P,\qquad
 c=\log(\widehat g/g)/V .
 \end{gathered}
\]
Here \(x\) denotes a jet ratio. Write \(\xi\) for the inward
coordinate of the scalar series.

**Computer-assisted theorem.** At every \(0<K<32/729\),
\[
       P\le1/10,\qquad 1\le S\le2
       \quad\Longrightarrow\quad
       \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]
No positive lower cutoff on \(t\) or \(K\) is used.
In this same ratio range \(x\ge13/8\) also suffices. This is
a statement about the limiting section, independent of accessibility.
The calculation is outside Lean.

## 1. Closed input cover

By [the preceding proof](RATIO_FLOW.md) assume \(m\ge m_0=125/256\)
and \(0<t\le1/768\). In particular
\[
     x\ge13/8\quad\Longrightarrow\quad
     P\le(1-m_0)^2/(13/8)^2<1/10 .
\]
The [jet identity](FAR_X.md#1-reduction) gives
\[
     .028<2A(m_0)^2\le2A^2\le PD^2=4A^2/S\le4A^2<1/16 .
\]
This lower bound allows the calculation to reach \(g=0\)
in a closed box while \(P,D\) remain separated from zero.
Since \(D<4\) by [the volume theorem](VOLUME_CUT.md), it gives
\(P>.00175\). Even at \(P\le.13\) we have \(D>.46\).
Use also
\[
 K\le K(m_0)<.00572,\qquad B\le1/(8\cdot768)<.000163,\qquad
 g^2=B/P<.000163/.00175<(20/64)^2 .
\]
The [driver](side_x.py) checks the margins by rational arithmetic,
including \(2^{-50}\) allowance for conversion of each new
nondyadic decimal cutoff to binary64.

Take initial closed boxes
\[
    (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8
\]
for \(0\le n<5,\ 0\le i<20,\ 3\le j<32\).
Screen the three products separately by their extreme corner values
for overlap with
\[
     .028\le PD^2\le1/16,\qquad
     g^2P\le.000163,\qquad 2gPD\le.00572 .
\]
The driver compares the integer products with rational endpoint
calculations. Use the [same closed 16-child partition](THIRTEEN_X.md#2-closed-covering-grid)
on each replaced parent, multiplying the three denominators at
each level by \(4,2,2\), respectively. Every parent and child
index is checked.

| Level | Boxes | Terminal tiles | Replaced by children |
|---|---:|---:|---:|
| Low0 | 575 | 496 | 79 |
| Low1 | 1,264 | 1,074 | 190 |
| Low2 | 3,040 | 2,985 | 55 |
| Low3 | 880 | 869 | 11 |
| Low4 | 176 | 176 | 0 |

## 2. Direction at arbitrarily small \(g\)

Let \(v=\widehat g\) be the affine jet at the same \(B,K\).
It satisfies \(v^3\le B\le1/8\). The usual two 20-step interval
bisections on \([0,1/2]\) use the sign of
\[
             2(1-v)g(g^2P-v^3)-Dv^3 .
\]
For positive jets this expression decreases up to \(v^3=B\)
and is negative afterwards. From the equation and the
[fixed-direction identities](ALL_D.md#1-the-projection-in-jet-coordinates)
we have
\[
 \begin{aligned}
 T_*&=\frac{v^3}{B}
     =\frac{2g(1-v)}{D+2g(1-v)},&
 \chi&=\frac{2-T_*}{3+v(1-T_*)/(1-v)},\\
 c&=\frac1{3V}\log\frac{P}{g+D/[2(1-v)]},&
 \sigma&=\chi+c .
 \end{aligned}                                               \tag{1}
\]
In the last line the logarithm argument is \(v^3/g^3\)
after cancellation. Thus neither \(v/g\) nor \(D/g\) is
evaluated near zero.

For \(t\) enclosed in \([a,b]\), first require \(b<1/4\).
With \(\epsilon\) the positive binary64 value of \(10^{-8}\), set
\(f(y)=1/(-\log y)\). The program encloses \(1/V\) between
\(f(a)\) if \(a>\epsilon\) or 0 otherwise, and \(f(\max(b,\epsilon))\).
Indeed \(f\) is increasing and tends to zero as \(y\downarrow0\).
This rule imposes no cutoff on the true \(t\). Logarithms use the
inherited repeated square roots and bounded odd series. The pressure
and jet tests use (1) only for positive physical shots.

With \(\dot U=1,\ \dot K=\dot c=0\), use
\[
   \dot P=P(1-2\sigma),\qquad
   \dot g=g\sigma,\qquad \dot D=D(\sigma-1).
\]
These are unchanged from the parent test, including the chain
rule after the shear of \(P\). The C++ variable named S inside
the initializer denotes \(\sigma\).

## 3. Interval tests

Use the [Low solver](THIRTEEN_X.md#3-interval-tests) with bracket
\([125/256,1/2]\), the cutoffs in §1, \(t\le.001303\)
and \(2A^2\le PD^2\le4A^2\). Use \(P\le.13001\) on levels 0–1
and \(P\le.10001\) on subsequent levels. The last restriction is
why the theorem uses \(1/10\). Before the axis test require
\(\sup t<1/4,\ \inf P>.001,\ \inf D>.25\), subdividing otherwise.
On an unsheared box give \(P\) priority if its lower endpoint
has not passed .001. Retain the necessary initial volume inequality
\((6g-4)gP+P^2+2gD\ge0\). This grid uses no affine sign bounds
or additional restriction on \(c\).

On levels 0–1 use the [regular series](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test)
with \(N=24\) at \(\xi=3/8\). At levels 2 and 3 use \(N=28\)
and \(\xi=1/2\), with the [adjoint startup](adjoint_start.cpp).
This evaluates \(b=G^2L\) at scale one by
[the adjoint identities and tail bounds](AXIS_ADJOINT.md).
All original series checks on \(G,Q,Y,W\) remain in force.
The added recurrence \(b'''=-Wb\) uses at most 31 products per
coefficient and 34 terms per signed series sum. With the two
coefficient updates per quadratic pair, the product and final
scaling give fewer than 200 operations along a signed path,
within the inherited \(2^{-44}\) allowance. Fewer than 4096
operations occur on a positive tail path before widening
by \(1+2^{-38}\), with the same underflow guard. For example
the new retained-product residual uses at most \(31\cdot34\)
pairs. Its positive terms are summed using the same widening,
then the denominators in the tail bounds use interval arithmetic.
Failure of any convergence, denominator or propagation check
requires subdivision.

Use the parent physical flow, conditional volume test and terminal
cone. The initial allowance 10 for the log volume is sufficient
even without an axis bound on \(V\) by
[the local log-ratio argument](FAR_X.md#2-grid-and-tests).
At levels 2 and higher use also the
[incoming test of the bottom grid](RATIO_FLOW.md#4-a-volume-bound-relative-to-the-double-end).
For the log of the physical \(L/L_0\) use its direct ratio
as in [the jet implementation](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test).
The tangent varies at fixed \(K\). All conditional bounds on
the state are used only for the tests and are never differentiated.
The split budgets at levels 0–4 are respectively
1,800, 6,200, 20,000, 120,000 and 150,000. Exhaustion fails the tile.

Level 4 uses the same adjoint method with \(N=30\) at
\(\xi=19/32\). The arithmetic bounds above include this order.
Using \(r_g,r_D\) for the radii of \(g,D\) and \(r_u\)
for the current radius of the possibly sheared \(P\) coordinate,
replace a preference for splitting \(D\) by one for \(g\) if
\(r_D<r_g/4\). Do the same for a preference for splitting \(u\)
when \(r_u<r_g/64\). This changes only the order of closed
bisections.

## 4. Replay

Use Python 3 with assertions enabled and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command checks source digests and repeats all interval
tests. The second verifies exact margins, coverage and
[the subdivision record](side_x_tiles.txt) without integration.

~~~sh
python3 -B side_x.py --jobs 8
python3 -B side_x.py --audit side_x_tiles.txt
~~~

| Level | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Low0 | 496 | 91,834 | 76,076 | 1,248,596 | 325 | 32,523 | 13,317 | 21 |
| Low1 | 1,074 | 1,286,290 | 1,154,647 | 30,679,421 | 53,494 | 458,601 | 131,587 | 24 |
| Low2 | 2,985 | 5,992,399 | 5,552,533 | 157,442,146 | 249,306 | 2,308,524 | 439,862 | 24 |
| Low3 | 869 | 5,664,277 | 5,257,353 | 226,927,697 | 651,326 | 1,774,323 | 406,924 | 26 |
| Low4 | 176 | 438,196 | 382,498 | 15,138,310 | 26,091 | 137,397 | 55,698 | 13 |
| Total | 5,600 | 13,472,996 | 12,423,107 | 431,436,170 | 980,542 | 4,711,368 | 1,047,388 | 26 |

The record contains one row for each terminal tile. Every leaf
either failed a necessary condition or passed the tangent test.
