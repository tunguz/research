# A two-point form of the limiting inequality

Fix the inward normalization \(Q(0)=0,\ Q_x(0)=1\). For a regular
stable half-line let
\[
 g=G(0),\qquad P=G_x(0)+2g(1-g),\qquad D=K/(2gP),
 \qquad S=-G_{xx}(0)=2(1-g)(P-g)-D .
\]
Use \(0<K<32/729,\ 0<g<1,\ P,D>0\). The stable end here is
\(E_+\). Different values of \(K\) are allowed in the same comparison.

**Theorem.** The following statements are equivalent.

1. On every regular stable half-line,
   \(X\Phi\ge0\) for \(X=\partial_P+2(1-g)\partial_D\) in raw jets.
2. The two numbers \(g,S\) determine at most one regular stable
   half-line, including its value of \(K\).
3. The ordered test in §2 below never has a strict reversal.

In particular **a pair of distinct regular stable half-lines with
the same \(G(0),G_{xx}(0)\) would refute the weak sign conjecture**.
If the conjecture fails there is an open set of such pairs of
initial values, with at least two distinct slopes over each point
of that open set. The [finite-time test](#3-finite-witnesses-without-computing-the-limiting-graph)
uses only the two initial-value solutions. The [last section](#5-a-region-of-existence-and-uniqueness)
proves uniqueness on an explicit region. Global uniqueness remains open.

## 1. A global signed residual and its terminal sign

The affine stable half-lines are constant, with \(g=m\),
\(K=8m^3(1-m)^2(1-2m)\) and \(1/3<m<1/2\). In fact \(G\) is bounded
on the half-line, and \(S=0\) forces affine \(G\) by the regular
equations. The [homogeneous sign](halfline_comparison.md) is strict
there. It suffices to fix \(g,S\ne0\) with \(0<g<1\).

Set \(D(P)=2(1-g)(P-g)-S\) and \(K(P)=2gPD(P)\). The parameter
\(P\) is a translated initial slope. Its derivative is \(X\) on
this line, and \(K'(P)=2g[D+2(1-g)P]>0\). Write
\[
 A(K)=2m^3(1-m),\quad B=g^2P,\quad t=B/A(K),\quad V=-\log t .
\]
Here \(m\) is the upper root at \(K\). Since \(A\) decreases strictly
with \(K\), \(t\) increases strictly with \(P\). Consequently the
conditions \(P,D>0,\ K<32/729,\ t<1\) define a single open interval
\(I_{g,S}\), possibly empty. It contains every stable shot on this
line, by the [strict volume bound](../../../FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section).
At the finite upper end either \(t\to1\) or \(K\to32/729\), or both.

On the interval define
\[
 a=\log(\widehat g/g),\qquad c=a/V,\qquad
 4(1-\widehat g)B(B-\widehat g^3)=K\widehat g^3,\quad 0<\widehat g<1 .
\]
By the [affine coordinate](../../../D_TURNS.md#2-a-projection-with-no-turns-near-either-pole),
\(\widehat g\) is unique and analytic and \(a\) has the sign of \(S\).
Let \(V_*(K,c)\) be the unique stable value at fixed \(K,c\),
given by the [signed projection theorem](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness).
Define on the **entire interval**
\[
                 F(g,S,P)=V-V_*(K,c).
\]
This compares the jets with a stable shot on their signed ray.
It makes sense even when the trial trajectory itself terminates at
a finite distance. The graph is jointly analytic by the implicit
function theorem in the local stable charts and uniqueness. The
coordinates \((K,V,c)\) are regular here, with inverse obtained
by \(B=Ae^{-V},\ g=\widehat g e^{-cV},\ P=B/g^2,\ D=K/(2gP)\).
Thus \(dF\ne0\). Its zeros are precisely the stable shots. At
a zero \(d\Phi\) is a **positive** multiple of \(dF\), since the
signed projection gives \(\partial_V\Phi|_{K,c}>0\).

We have \(F>0\) sufficiently near the upper endpoint of every
nonempty interval. In fact the input \(a\) has a nonzero limit
there, since \(P,D,K\) have positive finite limits and \(S\ne0\).
In contrast,
\[
                   |c|V_*(K,c)=|\log(\widehat g_*/g_*)|
                          \longrightarrow 0 .
\]
If \(K\) has an interior limit, then \(V\to0,\ |c|\to\infty\).
The [homogeneous expansion](../../../D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
gives \(V_*=O(|c|^{-2})\), locally uniformly in \(K\). Indeed the
analytic chart in \(1/|c|\) has a nonzero linear coefficient in
\(h-h_A\) and the volume gap starts at order two. Uniqueness identifies
the shot in this local chart with the global graph.
If \(K\to32/729\), then the [stable corridor](../../../STABLE_CORRIDOR.md)
gives \(V_*\le10\gamma^2\) and \(|e_*|\le(7/4)\gamma^{3/2}\)
for the initial canonical displacement, \(\gamma=\sqrt{3m-1}\).
Hence \(g_*\to1/3,\ B_*\to A(32/729)\), and the affine equation
gives \(\widehat g_*\to1/3\). This includes simultaneous approach
to both upper boundaries. Subtracting the two absolute logarithms
gives \(|c|F>0\) in either case.

## 2. A comparison involving only two graph values

Fix \(g,S\), and take \(P_1<P_2\) in \(I_{g,S}\).
A strict reversal means
\[
          V_1>V_*(K_1,c_1)\qquad\text{and}\qquad
          V_2<V_*(K_2,c_2).                                      \tag{1}
\]
Every such reversal guarantees distinct zeros between \(P_1,P_2\)
and above \(P_2\), by continuity and the terminal sign. The three
strict signs at fixed test slopes persist for nearby \(g,S\). In
particular it suffices to search for (1) using **rational**
\(g,S,P_1,P_2\), with strict enclosures of the two graph values.
There is no need to place a test point on an exact zero.

Conversely if \(X\Phi<0\) at any stable shot, then \(F_P<0\) there.
Arbitrarily close slopes on its two sides satisfy (1). This proves
that absence of strict reversals implies the weak derivative sign,
and injectivity implies absence of strict reversals.

It remains to justify injectivity from the **weak** sign. Near any
zero, \(F_P\ge0\) on the zero surface by hypothesis. Use \(F\)
as one local coordinate, possible since \(dF\ne0\). Bounded first
derivatives of \(F_P\) in a smaller chart give
\[
                       F_P\ge-C|F| .
\]
On a fixed line through the zero, the negative part of \(F\)
therefore stays zero immediately to the right by Gronwall.
Applying the same argument to \(-F\) in reverse shows \(F\le0\)
immediately to the left. The restriction to the line is analytic
and positive near its upper endpoint, so its zeros are isolated.
The two local inequalities are strict away from the zero on
sufficiently short intervals. Every crossing is therefore from
negative to positive, allowing at most one. This also handles
zeros of higher odd multiplicity.

Together with [the high-order equivalence](curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity),
this proves that uniqueness for the prescribed pair of initial
data is equivalent to eventual uniform success of the selected
single-derivative test. The two slopes in a counterexample would
necessarily have different angular constants by strict increase
of \(K(P)\).

## 3. Finite witnesses without computing the limiting graph

In fact **the sign of \(F\) off its zero set always has a finite
witness**. Along the initial-value solution use proper distance
\(s\), \(dx/ds=q=\sqrt Q,\ r=Q_x/q,\ U=\log(G^2P(x)),\
h=-\frac12\log P(x),\ p=U_s\). Set \(U_A=\log A(K)\).

| Event at any finite positive time on the regular trajectory | Sign |
|---|---|
| \(U>U_A\) | \(F>0\) |
| \(p<0\) or \(r<-2\) | \(F<0\) |
| Neither event ever occurs | \(F=0\) |

No order of sampling is required. To prove the table, use the
[logarithmic equations](../../../FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
\[
 L=P(x)/G,\quad J=K/(GP(x)^2),\quad
 Z=p^2/4+3h_s^2,\qquad D_*=6G+L+J-4,
\]
\[
 rp=D_*+Z,\quad (p/q)_s=-Z/q,\quad r_s=6G-2-r^2/2,\quad
 (r e^{-U})_s=e^{-U}(2-L-J-Z-r^2/2).                         \tag{2}
\]
For the moment allow any positive initial \(g\) in the logarithmic
equations. The potential is a sum of positive exponentials in
\((U,h)\) minus four. Its supporting plane at the upper homogeneous
solution gives \(D_*\ge 2\gamma^2(U-U_A)\), with strict inequality
off that point by strict convexity.

**Exclusivity.** The experiment starts at \(U<U_A\). The velocity
cannot change from negative to positive by (2). Once \(U>U_A\)
has been reached, \(p>0\) there and cannot cross zero in this region
by the energy equation. Also \(r>0\) there. If \(r<-2\) occurs first,
then as long as \(p\ge0\) we have \(D_*\le0\), hence
\(r_s\le 2-r^2/2<0\). This prevents reaching the upper event, even
if the velocity subsequently turns negative.

**Exhaustion.** If neither event occurs, then \(U_i\le U\le U_A\)
and \(r\ge-2\). Away from the initial axis the last equation of (2)
bounds \(r\) above, since \(r e^{-U}\) decreases whenever \(r\ge2\).
The energy gives
\[
      (p/2-r)^2+3h_s^2+6G+L+J=4+r^2.
\]
All variables stay in a compact part of the log state space.
Indeed \(G^3L^2J=K>0\) also bounds all three positive factors
away from zero. The solution therefore exists for every \(s>0\).

Along any limit of late translates \(U\) is constant, so \(p=Z=0\).
The equations force a homogeneous root and the bounded full-line
Riccati equation forces the upper one. As in the
[compactification proof](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines),
the original trajectory tends to \(E_+\) or \(E_-\). In the latter
case the mode must vanish and the cap is the affine double end.
That end has \(g=1-2m<1\) and \(c=0\), which is excluded here.
Conversely a nonconstant stable shot has \(p>0\) and \(U<U_A\),
and cannot have \(r<-2\) by the same scalar comparison.
Thus absence of both events is equivalent to \(F=0\).

**Which event is on which side.** Fix \(K\) and one sign of \(c\).
Every \(V>0\) and \(c\) of this sign give positive raw data via
the inverse in §1, allowing \(g\ge1\) temporarily. There are no
stable shots with \(g\ge1\) by the maximum test. The sets
\(0<V<V_*(K,c)\) and \(V>V_*(K,c)\) are each connected, by using
\(V/V_*\) as a coordinate. Both events are open by continuous
dependence and strict inequalities. By exclusivity and exhaustion
each of these two connected sets has a single label.

At fixed \(c\) and small \(V>0\), the axis potential satisfies
\(D_*=-2\gamma^2 V+O(V^2)<0\), since \(h_i-h_A=O(V)\).
The regular equation gives \(U_x(0)=D_*(0)\) from (2).
Thus the \(F<0\) side has the lower event. For the other side
hold \(a=cV\) fixed, small and nonzero of the chosen sign, and
take \(V\downarrow0\). Then \(V_*=O(|c|^{-2})<V\). The limiting
axis data have \(U_i=U_A,\ h_i=h_A-a\), so \(D_*(0)>0\).
At a fixed sufficiently short positive distance the limiting
volume exceeds \(U_A\), and the same holds for small positive
\(V\). This proves the table.

In particular a rigorous **upper event followed in input slope
by a lower event** at fixed \(g,S\) is a finite counterexample to
the proposed universal rule. Conversely any failure has such
a witness, with strict inequalities persisting under perturbation.
The time needed to see an event can be arbitrarily long near a
stable input. The table gives no uniform timeout.

## 4. An interval test of ordered input pairs

The [driver](halfline_order.py) and [finite tests](halfline_order.cpp)
use \(b=g+S/(2(1-g))\) as the second fixed input. To avoid a root
search in \(K\) choose rational \(m\), and put
\[
  j=K(m)/(4g(1-g)),\qquad
  P=(b+\sqrt{b^2+4j})/2,\qquad D=2(1-g)(P-b).
\]
The solver evaluates differences of close quantities using the
conjugate expression. Decreasing \(m\) strictly increases \(K\)
and \(P\). Each line in \((g,b)\) uses its **own** slopes.

The test specializes [the polynomial solver](halfline_vertex.md#1-two-representations-of-the-same-orbit)
to zero tangent weights. Through the axis cut it requires the
absolute sums of the nonconstant terms and tails for \(G,Q/x\)
to be smaller than \(g,1\) respectively. After this cut bounded
Taylor steps preserve positivity of \(G,Q\) by their logarithmic
equations. The initially positive \(L\) cannot vanish, since with
the polynomial variable \(F_p=Lp_{\rm phys}\) the identity
\[
 K=G^3[(4-L-6G-6a_{\rm phys}^2)L^2+
       (4R_{\rm phys}+6a_{\rm phys})LF_p-2F_p^2]
\]
would have nonpositive right side. Here the physical variables
use \(T=\sqrt2s\), so \(r=2\sqrt2 R_{\rm phys}\).
The checker uses \(G^3L>A\) for the upper event and either
\(F_p<0\) or \(R_{\rm phys}<-3/4\) for the lower one.
It also accepts the lower event from \(D_*(0)<0\). All tests have
strict outward interval margins. The grid records **outside** if
\(t>1\) at the initial axis and **unknown** on inconclusive finite
steps or ambiguous input. No inference about the sign is made
for either label. The binary64 assumptions and Taylor bounds are
the same as in the vertex proof.

With Python 3.9+ and Clang C++20 run from the PC-3461 root

~~~sh
python3 -B research/detached/general/halfline_order.py --jobs 6
python3 -B research/detached/general/halfline_order.py --line 1/2 3/8 .461702 .461703
python3 -B research/detached/general/halfline_order.py --line 3/8 1/2 .409770 .409771
~~~

The grid takes \(g=i/32,\ 1\le i\le31,\ b=j/16,\ -32\le j\le42\),
skipping \(b=g\). It uses \(m=k/192,\ 65\le k\le95\), plus
\(1/2-2^{-k}\) for \(k=8,10,12,14,16,20,24,28\) and
\(1/3+2^{-k}\) for \(k=9,11,13\). The result was

| Fixed lines | Upper | Lower | Outside | Unknown | Lines bracketing a stable shot | Strict reversals |
|---:|---:|---:|---:|---:|---:|---:|
| 2,310 | 45,867 | 9,283 | 41,870 | 0 | 512 | 0 |

A bracket has a lower event at a smaller \(P\) and an upper event
at a larger \(P\). This guarantees existence by §3. The grid
certifies individual signs and brackets only. Slopes between
tested values can still contain reversals. The two single-line
commands give the examples below.

## 5. A region of existence and uniqueness

**Corollary.** Prescribe \(0<g<1,\ S\ne0\), and set
\(b=g+S/(2(1-g))\). Then, with \(K\) free over the entire
positive angular range,

* if \(0<b<g(4-6g)\), at least one stable half-line exists,
* if \(g^2 b\ge 7/128\), at most one stable half-line exists.

Thus on the overlap both the initial slope and the angular constant
are uniquely determined. More generally any one line has at most
one stable shot in the part \(g^2P\ge 7/128\). The uniqueness
result uses the [interval theorem](halfline_interval.md#3-regular-axis-interval-coverage).

For existence start at \(P\downarrow b\), where \(D\to0,\ K\to0\)
and \(A\to1/8\). The strict bound gives
\(g^2 b<g^3(4-6g)\le1/8\) by maximizing at \(g=1/2\).
The interval in §1 is nonempty and the axis potential tends to
\(6g+b/g-4<0\). Thus the sign is negative near the lower endpoint
by §3. The terminal sign is positive by §1.

For uniqueness, in fact **every stable shot with \(g^2P\ge7/128\)
satisfies \(X\Phi>0\)**. Write \(A(m)=2m^3(1-m)\), increasing in \(m\).
For \(m\le11/32\), \(A\le27951/524288<7/128\), so there is no
such shot. For \(11/32\le m\le3/8\),
\(t\ge(7/128)/(135/2048)=112/135>13/16\).
For \(m\ge3/8\), \(t\ge(7/128)/(1/8)=7/16\).
These are exactly the two rectangular tests of the interval
theorem. Every zero on the indicated terminal interval in \(P\)
therefore crosses strictly upward. There can be at most one.
If \(g^2b\ge7/128\), then \(P>b\) puts the whole line there.
The local solution on the overlap varies analytically with the
prescribed data by the implicit function theorem.

For example the two single-line tests in §4 enclose the unique
solutions for opposite signs of \(S\). The decimals are exact
rational endpoints.

| \(g\) | \(b\) | \(S\) | Interval for \(m\) |
|---:|---:|---:|---:|
| \(1/2\) | \(3/8\) | \(-1/8\) | \((.461702,.461703)\) |
| \(3/8\) | \(1/2\) | \(5/32\) | \((.409770,.409771)\) |

Any failure of the universal inequality now requires a negative
crossing with \(g^2P<7/128\). In particular a strict reversal (1)
can then be chosen with **both** test slopes below that volume
threshold. The second stable shot guaranteed above \(P_2\) need
not lie below it.
