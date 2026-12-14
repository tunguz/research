# A larger region of simple directions at every angular constant

For a nonconstant regular stable half-line with ordered axes, use
\[
 \begin{gathered}
 1/3<m<1/2,\qquad K=8m^3(1-m)^2(1-2m),\qquad z=3m-1,\quad d=\sqrt z,\\
 L_0=2-2m,\quad J_0=2-4m,\quad
 g=G(0),\quad P_i=P(0),\quad X=\sqrt{m L_0/P_i},\\
 \mathcal U_i=\log(g^2P_i),\quad
 t=\frac{g^2P_i}{m^3 L_0},\quad V=-\log t,\qquad
 c=\frac{\log(\widehat g/g)}{V}.
 \end{gathered}
\]
Here the inward slope is one and \(\widehat g\) is the affine jet at
the same volume and angular constant. Use the analytic stable test
\(\Phi\) and \(h=-\tfrac12\log P\) of [the projected discriminant](D_TURNS.md).

**Computer-assisted theorem.** For every \(0<K<32/729\),
\[
 \boxed{ \quad V\le 2z\quad\text{or}\quad |c|\ge1
 \quad\Longrightarrow\quad
 \Phi_{\mathcal U_i}+(c+h_{\rm aff}'(\mathcal U_i))\Phi_{h_i}\ne0.\quad}       \tag{1}
\]
Every prescribed signed \(c\) with \(|c|\ge1\) has **exactly one**
such shot, on the arc from the homogeneous solution \(A\).
There is no accessibility hypothesis. The volume part increases the
previous [all-angle bound](UPPER_DISCRIMINANT.md) for the projected
test by a factor of \(2592\). It does not assert simplicity at fixed
volume, which would require a different variation.

## 1. Two bounded tests

For \(d\le81/1024\) the [strip result](PROJECTED_STRIP.md)
already treats every direction. For \(V\le z/1296\) use the
[upper estimate](UPPER_DISCRIMINANT.md). Thus both remaining tests
can start at \(m=686.875/2048\), where \(z=12.625/2048<(81/1024)^2\).

**Volume test.** Take \(z/1296\le V\le2z\). Then
\(t\ge e^{-1}>11/32\), and \(t\le1-2^{-19}\) since
\(-\log(1-2^{-19})<1/(2^{19}-1)<(10/2048)/1296\).
The [axis bounds](MIDDLE_FLOW.md#2-what-is-propagated) give
\(P_i\le16/3\), \(g=mX\sqrt t<1\). Hence \(X^2\ge1/12\)
and \(X<3\sqrt3<21/4\).

**Direction test.** It remains to consider \(V\ge2z,\ |c|\ge1\).
Since \(|h_{\rm aff}'|\le1/6\) and \(h_i-h_A=\log X\),
\[
       |\log X|\ge5V/6 .
\]
If \(c\ge1\) this gives \(X<1\) and \(V\le(3/5)\log12<\log8\).
For \(c\le-1\) one has \(\widehat g\le gt\). Put
\(P=P_i,\ D_0=K/(2gP),\ b=g^2P\). The function
\[
          4(1-v)b(b-v^3)-Kv^3
\]
is positive below \(\widehat g\) and negative above it for
\(0<v<1\). It decreases until \(v^3=b\) and is negative
thereafter. Evaluating at \(gt\) and dividing by \(2g^4P\)
gives
\[
        2(1-gt)(P-gt^3)-D_0t^3\le0.                            \tag{2}
\]
But \(P\ge(4/81)t\), since \(g<1\), and
\(D_0=K g/(2m^3L_0t)\le4/(9t)\).
For \(t\le1/8\) one has
\(2(1-t)(4/81-t^2)>4t/9\), contradicting (2).
In both cases \(t>1/8\), so \(1/4<X<3\sqrt8<17/2\).
Also \(t\le1-2^{-7}\) by
\(V\ge20/2048\) and \(-\log(1-2^{-7})<1/127\).
For \(c\ge1\), evaluation at \(g/t\le\widehat g\) similarly
gives \(g<t\) and
\[
        2(t-g)(P t^3-g)-D_0t\ge0 .
\]
The direction test may discard a box if **both** sign
alternatives are impossible. This avoids dividing by a small
affine difference.

Both tests cover the indicated **closed** interval boxes. For
\(n=85\) take \(m\in[686.875,688]/2048\), then for \(86\le n\le127\)
take \(m\in[n,n+1]/256\). The solver treats \(X\in[i,i+1]/16\).
Use \(t\in1-[2,4]2^{j-15}\) for the first \(j\) range and
\(t\in[j-100,j-99]/32\) for the second.

| Test | \(i\) | First \(j\) | Second \(j\) | Tiles \((j,n)\) |
|---|---|---|---|---:|
| Volume | 4–83 | −5–11 | 111–123 | 1,290 |
| Direction | 4–135 | 7–11 | 104–123 | 1,075 |

At \(m=1/2\) the boxes need only enclose limits from below.
The charts never require division by a zero interval. A failed
interval operation in a test cannot certify a box.

## 2. Transport of the variation

Use the [intermediate-band solver](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation)
with zero tilt, so the three independent coordinates are \(X,t,m\).
We retain the same degree-two dependence on all three. The input
direction is \((\sigma,1,0)\) with
\[
 \sigma={X\over tV}
  \big(h_{\rm aff}(\mathcal U_i)+Vh_{\rm aff}'(\mathcal U_i)-h_i\big)
 \ \in\ {X\over tV}\big(-\log X+[0,1/16]V^2\big).
\]
The [curvature bound](MIDDLE_FLOW.md#1-the-two-directions) uses
only \(0<\widehat g\le m\le1/2\). In particular it applies right
up to the small-\(K\) limit. Along this direction
\(\delta \mathcal U_i=1/t\) and \(\delta c=0\).

At the axis use \(G=mX\sqrt t,\ L=L_0/(X^3\sqrt t),\quad
J=J_0X^3/\sqrt t\). In addition to the domain cuts in §1,
the necessary inequalities are
\[
    g<1,\qquad g/2+3P_i/16\le1,\qquad 6g+L+J\ge4 .
\]
In the flow use [the two volume inequalities, convexity bound
and radial lower bound](MIDDLE_FLOW.md#3-excluding-states-that-cannot-be-stable).
The bound on \(p\) from convexity only discards a box when it
falls strictly below the interval lower endpoint of \(p\).

The remaining deficit estimate of that proof needs a change.
At a cut with proper-time variables \(R\le1,\ p=p_*>0\), let
\(v=\mathcal U_A-\mathcal U\). In the notation there,
\((Q\mathcal U_x)_x=6G+L+J-4\ge-4\) for every \(K\).
For further displacement \(y\sqrt{Q_*/2}\) in \(x\) one has
\(Q/Q_*\le(1+y)^2\) and
\(Q\mathcal U_x/\sqrt{2Q_*}\ge p_*-2y\). Integrating gives
\[
 V\ge v\ge\int_0^{p_*/2}{p_*-2y\over(1+y)^2}\,dy
 =p_*-2\log(1+p_*/2)
 \ge p_*\left(1-\frac1{\sqrt{1+p_*/2}}\right).
\]
The last inequality follows from \(\log w\le(w-1)/\sqrt w\)
for \(w\ge1\). Use the increasing final expression at the
lower bound for \(p_*\) and the degree-six lower Taylor sum for
its exponential, as in the earlier calculation.

## 3. Recognition at a finite cut

The [positive-end tests](MID_CONE.md) apply without any
restriction to the former intermediate band. In addition use the
[new incoming test](ALL_CONE.md) when \(d\le.30\). In the
[canonical conversion](MID_CONE.md#1-statement) put
\[
 u=-\log(L/L_0)-\log(J/J_0)=3\log(G/m)+\log(L/L_0),
 \qquad M=-u/z .
\]
The positive-end calculation uses the second identity near
\(m=1/2\), where \(J_0\) can become arbitrarily small. Either
identity gives the differential at fixed \(m\). For tighter logarithms
the routine **centered** first forms \(L-L_0\) or \(J-J_0\) in
the degree-two model. This subtracts the reference at the center
and adds \(2\) or \(4\) to the linear coefficient of the third
input. Only then is the interval divided by its reference.

On a stable shot \(0<M\le V/z\) by monotonicity. For the volume
test one also has \(M\le2\). For the direction test the incoming
criterion is used only when the unconstrained interval upper bound
for \(M\) is below 2. Thus the intersection in **slowCut** is valid
on both domains. An empty intersection excludes a stable shot.
This intersection is used for values only. The variation differentiates
the original log ratios, including the time factor in the canonical
conversion. With \(h_0=6m(1-m)M/(2-m)\) the multiplier of
\(\delta X_{\rm can}\) in the incoming test is
\((1-h_0/4)/\sqrt{1-h_0/6}\). Its angular inequality is increasing
on the left with the upper bound for \(M\), and the radial allowance
decreases with that bound. The upper endpoint therefore suffices
for both comparisons. The positive and incoming tests each rule
out a tangent to the stable manifold. Changing the time of the
cut adds a vector tangent to that manifold.

## 4. Replay and conclusion

Use the [same arithmetic assumptions](TAIL_FACES.md#7-replay-and-rounding)
and the [same error estimates](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation)
as the two previous charts. The [driver](uniform_flow.py) checks the
digest of the reference solver and adds the [cut tests and cover](uniform_flow.cpp).
Use degree 16 in squared proper time at the axis and degree 12
on interior steps. The axis cuts are \(1/64,1/16,1/8,1/4\) and the
interior steps are dyadic from \(1/4096\) to \(1/4\).
The signed accumulators charge \(2^{-44}\) times their majorants,
larger than the \(2^{-45}\) allowance for the higher-degree ratio
chart. The slope and frame weights are capped by \(10^9\)
and \(10^{16}\), within the \(10^{20}\) budget. The sums in
**centered** use the same interval primitives and widening as
state evaluation. The recursion checks both children of every
split and requires exact dyadic displacements.

Run [the incoming test](ALL_CONE.md#3-replay) and the following
commands with Clang C++20 and assertions enabled.

~~~sh
python3 -B uniform_flow.py --jobs 8
python3 -B uniform_flow.py --audit uniform_flow_tiles.txt
python3 -B verify_uniform_flow.py
~~~

The first command integrates. The second checks the
[recorded counts](uniform_flow_tiles.txt), including all tile
indices, exit codes and the binary-tree identity
\(N=2N_{\rm leaves}-N_{\rm roots}\) with 80 or 132 roots per tile.
The [third command](verify_uniform_flow.py) checks the two
polynomial comparisons, the two pairs of limiting face directions,
selected margins, the strip widths and the exact endpoints of the cover with SymPy.
Use the **--source** option with a fresh path to inspect the full
generated solver. A [replay summary](uniform_flow_replay.txt) records
the run. There is no Lean verification of these interval tests.

At a nonconstant shot the variation tested is \(1/t\) times the
direction in (1). Hence each local projected order is zero in the
two regions. At fixed \(K\) the projection is proper over either
signed direction interval, by [compactification and the endpoint
limits](TUBE.md#6-from-the-derivative-to-connectivity). The number
of simple shots is locally constant there, including at the finite
boundary. The graph near \(A\) supplies exactly one for sufficiently
large magnitude, proving the count in (1). Any detached component
must have extrema of \(|c|\), both outside the certified regions.
The argument leaves open whether such extrema exist in the interior.
