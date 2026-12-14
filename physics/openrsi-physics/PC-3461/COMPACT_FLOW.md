# Excluding stationary directions in the compact interior

Use the regular stable half-lines with ordered axes and unit inward
slope. As in [the projected test](D_TURNS.md), write
\[
 \begin{gathered}
 K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad z=3m-1,\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 X=\sqrt{2m(1-m)/P},\quad t=\frac{g^2 P}{2m^3(1-m)},\\
 V=-\log t,\quad c=\log(\widehat g/g)/V,\quad
 \mathcal U_i=\log(g^2P),\quad h_i=-\tfrac12\log P .
 \end{gathered}
\]
Here \(\widehat g\) is the affine jet of the same \(K,\mathcal U_i\).
For a nonconstant stable shot \(V>0\).

**Computer-assisted theorem.** For every \(0<K<32/729\),
\[
 \boxed{\quad V\le 5z\quad\text{or}\quad |c|\ge1/2
 \quad\Longrightarrow\quad
 \Phi_{\mathcal U_i}+(c+h_{\rm aff}'(\mathcal U_i))\Phi_{h_i}\ne0.\quad}       \tag{1}
\]
This includes stable shots that might be missed by continuation
from Kerr. Each prescribed signed \(c\) with \(|c|\ge1/2\) has
exactly one simple shot. The previous [all-angle bounds](UNIFORM_FLOW.md)
were \(2z\) and \(1\). All the transversality tests here vary
the volume **at fixed direction**. They do not give counts at fixed
volume. These calculations are outside Lean.

## 1. Reduction to bounded charts

Use [the previous strip](ALL_CONE.md#7-a-larger-strip-with-no-projected-critical-points)
for \(z\le(361/4096)^2\) and [the previous two tests](UNIFORM_FLOW.md)
for \(V\le2z\) or \(|c|\ge1\). The starting value
\(m=687.96875/2048\) of the new boxes gives
\(z=15.90625/2048<(361/4096)^2\). Since
\(-\log(1-1/128)<1/127<2(15.90625/2048)\), it suffices to
consider \(t\le1-1/128\).

The [jet calculation](TRIJET.md) gives \(P<11/4\). Also
\(g=mX\sqrt t<1\) and \(|h_{\rm aff}'|\le1/6\).
Consequently
\[
    X^2>16/99,\qquad X<3/\sqrt t,\qquad
    |\log X+cV|\le V/6 .                                    \tag{2}
\]
The last inequality follows from
\(\log X+cV=h_{\rm aff}(\mathcal U_i)-h_A\).
We split the remaining inputs as follows.

* If \(|c|\le1/2\) and \(V\le4z\), then \(t\ge e^{-2}>1/8\)
  and \(X\le t^{-2/3}<4\).
* If \(c\ge1/2\), then \(X\le t^{1/3}\). In particular
  \(t\ge X^3>(16/99)^{3/2}>1/16\), and for \(t\le1/8\)
  one has \(X\le1/2\).
* If \(c\le-1/2\), use the [physical jet test](TRIJET.md)
  when \(t\le1/8\), or when \(t\le1/4\) and \(X\ge4\).
  For \(t\ge1/4\), (2) gives \(X<6\).
* For \(|c|\le1/2,\ 4z\le V\le5z\), (2) gives
  \(t\ge e^{-5/2}>.08\) and \(X\le e^{5/3}<86/16\).
  For \(m\ge15/32,\ X\ge2\) use the physical-coordinate
  calculation in §4. In the rest of this band use the original
  \(X,t,m\) inputs.

For the main calculation we use \(P\le2\). This implies
\(X^2\ge2/9>(7/16)^2\). The supplement covers \(3/8\le X\le1/2\).
For \(P>2\) one always has \(X<1/2\), since \(2m(1-m)\le1/2\).
This also covers small positive-direction inputs below \(t=1/8\)
regardless of whether \(P\le2\).

## 2. Cover and cuts

All ranges in the table include their endpoints. Each tile fixes
\(j,n\) and ranges over every indicated integer \(i\).
Use \(X\in[i,i+1]/16\), and take \(m\in[687.96875,688]/2048\)
at \(n=85\), then \(m\in[n,n+1]/256\) at \(86\le n\le127\).
Each row uses \(t\in1-[2,4]2^{j-15}\) for \(7\le j\le11\),
as well as \(t\in[j-100,j-99]/32\) in the displayed second range.

| Cover | Required parameters | Second \(j\) range | \(i\) | Tiles |
|---|---|---|---|---:|
| Main | \(P\le2,\ V\ge2z,\ \lvert c\rvert\le1,\ (V\le3z\ \text{or}\ \lvert c\rvert\ge1/2)\) | 104–123 | 7–63 for \(104\le j\le107\), otherwise 7–95 | 1,075 |
| Supplement | Same, with \(P\le11/4\) instead | 102–123 | 6–7 | 1,161 |
| Through \(4z\) | \(P\le11/4,\ 3z\le V\le4z,\ \lvert c\rvert\le1/2\) | 104–123 | 6–63 | 1,075 |
| Through \(5z\), \(n=85,\ldots,113\) | \(P\le11/4,\ 4z\le V\le5z,\ \lvert c\rvert\le1/2\) | 102–123 | 6–85 | 783 |
| Through \(5z\), \(n=114,\ldots,119\) | Same | 102–123 | 6–85 | 162 |
| Through \(5z\), \(n=120,\ldots,127\) | Same, \(X\le2\) | 102–123 | 6–31 | 216 |

The supplement may skip a box with \(P<2,\ t\ge1/8,\ X\ge7/16\),
already in the main cover. Its \(X\) is always at most \(1/2\), so
the coordinate change in §3 never applies there. The two tested
lower endpoints are exact dyadic numbers. The solver never needs
to prove existence at \(m=1/2\), which only bounds the open domain.

Here are the sign checks used to avoid intervals for the difference
of two nearly equal logarithms. For \(b=g^2P\) the function
\(F(v)=4(1-v)b(b-v^3)-Kv^3\) is positive below \(\widehat g\)
and negative above it on \(0<v<1\), as in
[the affine comparison](UNIFORM_FLOW.md#1-two-bounded-tests).
For \(a>0,\ r=t^a\), put
\[
 A(r)=2(r-g)(Pr^3-g)-Dr,\qquad
 B(r)=2(1-gr)(P-gr^3)-Dr^3 .
\]
These are \(r^4 F(g/r)/(2g^4 P)\) and \(F(gr)/(2g^4P)\).
Thus \(c\ge a\) needs \(g<r,\ A(r)\ge0\), and \(c\le-a\)
needs \(B(r)\le0\). To require \(|c|\le a\) one needs
\(B(r)\ge0\) and, if \(g<r\), \(A(r)\le0\).
Use \(r=t\) or \(\sqrt t\). At uncertain boundaries the solver
retains the box. In particular a lower bound on \(|c|\) excludes
a box only if both signs are impossible.

## 3. Keeping the derivative bound on narrow boxes

Use the [flow and cut tests](UNIFORM_FLOW.md#2-transport-of-the-variation)
with the same regular series, state constraints, positive-end
cones and incoming test. The incoming test is always called in
the mode that requires an unconstrained upper bound for the
current \(M\) below 2. An initial bound \(V\le2z\) is never assumed.
Step sizes and the choice of coordinate to bisect depend on
the propagated linear coefficients. These choices affect cost only.

A narrow range of \(X\) yielding a possible stable shot can move
rapidly with \(t,m\). At most once on a path the solver can change
to coordinates \((x,t,m)\) with
\[
     X=x+\alpha(t-t_0)+\beta(m-m_0).
\]
Here \(t_0,m_0\) are the current box centers. The coefficients
are floating-point numbers used as **exact constants**. Ratios of
linear coefficients from a trial integration suggest them.
No accuracy assumption on those ratios enters the proof.

Let the current radii be \(h_X,h_t,h_m\), and let \(w\) be
the widened upper bound for \(|\alpha|h_t+|\beta|h_m\).
The new center of \(x\) is the old center of \(X\). The program
doubles \(h_X\) until it reaches the computed sum \(h_X+w\)
with the original radius on the right. This encloses every old
input in the new coordinates, including boundary points. Indeed
\(w>h_X/4\) is required, so even rounding that last addition
down costs at most five unit roundoffs times \(w\), covered by
the \(2^{-38}\) widening after two products and a sum. The other
guard \(w<4h_X\) limits enlargement. An immediate bisection in
\(x\) checks both halves. The transformation is saved and restored
at every return to a parent, with exact displacements checked
for every dyadic split.

For each descendant the [affine evaluation](compact_shear.cpp)
computes the new center of \(X\) by intervals, requiring radius
below \(2^{-46}\), the padding already used in the initial
[Taylor powers](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation).
The input radius for this power includes the center error and
all three displacements. The polynomial weights themselves use
the independent radii \(h_x,h_t,h_m\), and the linear coefficients
of \(X\) are \(1,\alpha,\beta\). For the direction of
[the uniform calculation](UNIFORM_FLOW.md#2-transport-of-the-variation),
\[
 \sigma\in\frac{X}{tV}\big(-\log X+[0,1/16]V^2\big),
 \qquad (\delta x,\delta t,\delta m)=(\sigma-\alpha,1,0).
\]
This gives exactly \(\delta X=\sigma\). Thus the propagated
variation still has \(\delta c=0,\ \delta\mathcal U_i=1/t\).
The derivative of the changed input is taken at fixed coefficients.
The two Taylor remainder estimates use the full displacement
and the bound \(|\sigma-\alpha|+|\alpha|\) for this power.

The arithmetic assumptions and the \(2^{-44}\) signed error
allowance are those of [the uniform solver](UNIFORM_FLOW.md#4-replay-and-conclusion).
The coefficients satisfy \(|\alpha|<24,\ |\beta|<100\).
The changes leave the operation counts for the polynomial products
unchanged. Independent radii remain below one, and the direction
and frame caps are \(10^9\) and \(10^{16}\). Failed enclosures
must be subdivided or the run fails.

## 4. The part with larger X at small K

It remains to cover \(m\ge15/32,\ X\ge2\) in the last band
\(4z\le V\le5z,\ |c|\le1/2\). Since \(z\ge13/32\),
\[
 .08<t\le e^{-13/8}<.21,\qquad K\le k(15/32)<1/64,
 \qquad 1/4<g=mX\sqrt t<1,
\]
where \(k(m)=8m^3(1-m)^2(1-2m)\).
Use the physical coordinates of [the jet test](TRIJET.md#2-a-second-chart-for-the-variation).
They give
\[
 \begin{gathered}
  1/128<P\le1/8,\quad 1/128<L=P/g<1/2,\\
  0<J=2D/P=(2-4m)X^3/\sqrt t
     \le e^{25/4}/8<68 .
 \end{gathered}
\]
The lower bound for \(P\) uses \(X<86/16\).
In this chart \(K=gP^2J\). Retain the inversion bracket
\([15/32,1/2]\) because \(m\ge15/32\) is a hypothesis on this
part of the cover. That hypothesis is essential, since the looser
cut \(K\le1/64\) alone would allow smaller \(m\).

Use the [additional solver](compact_jets.py) on
\(g\in[n,n+1]/16,\ L\in[1,2]2^i,\ J\in[4j,4j+4]\)
for \(4\le n\le15,\ -7\le i\le-2,\ 0\le j\le16\).
Only the initial domains and cuts change from the physical
calculation in [the jet proof](TRIJET.md). The solver can discard
a box when \(4P>2m(1-m)\), or when \(B(\sqrt t)<0\) in the
notation of §2. This is the **upper** bound on \(|c|\), with the
opposite inequality for \(B\) to the negative-direction test in
the jet proof. It need not use the positive-sign inequality.
With \(t\) bounded below by .04 the code tries both logarithmic
cuts on \(V\). A failed logarithm skips those cuts. Wider boxes
reaching .04 can simply subdivide before computing the axis series.
The variation has \(\delta\mathcal U_i=1\) and \(\delta c=\delta K=0\),
including the correction for a shear in \(g\).

## 5. Replay and implication for connectivity

Run these commands from the problem directory with assertions
enabled. Use a C++20 compiler and Python 3 with SymPy for the
symbolic checks.

~~~sh
python3 -B trijet.py --jobs 6
python3 -B compact_flow.py --jobs 8
python3 -B compact_jets.py --jobs 6
python3 -B verify_compact_flow.py
~~~

The [flow driver](compact_flow.py) pins the earlier solver by
SHA-256 and adds [the subdivision and cuts](compact_flow.cpp).
The first three commands integrate. The [fourth](verify_compact_flow.py)
checks exact overlaps and identities, then audits the [flow records](compact_flow_tiles.txt)
and the [separate physical records](compact_jets_tiles.txt).
It does not reintegrate. Each audit checks the full index set,
uniqueness, and \(N=2N_{\rm leaves}-N_{\rm roots}\).
There is one root per physical tile and one per \(i\) in each
row of §2. A work cap cannot count as a successful leaf.
A preliminary sweep through the last band ran out of subdivisions
on 16 tiles. The final sweep uses the last three rows of §2 and
all of §4 instead. It checks the entire original parameter range,
including the 16 tiles. Only the final grids enter the proof.
See the [replay record](compact_flow_replay.txt) for the counts.
Both compact integration drivers support `--source` and `--record`
with fresh paths.

The accepted boxes either exclude a stable shot or rule out a
tangent to the stable set in the prescribed direction. By §§1–4
this proves (1). At fixed \(K\), the
[properness and continuation argument](TUBE.md#6-from-the-derivative-to-connectivity)
now gives the signed count. On each of the rays \(|c|\ge1/2\)
the number is locally constant, including at the finite boundary.
For sufficiently large magnitude it equals one by the graph near
the homogeneous solution \(A\).

Any detached component of the compactified limiting section
would have stationary values of \(|c|\). Both extrema would need
\(V>5z,\ |c|<1/2\). The separate [small-mode exclusion](ALL_MODE.md)
also requires \(|c|V>10^{-47}\). These conditions do not establish
the existence or absence of such extrema. The argument concerns
the limiting test used for high orders. It gives no general
connectivity theorem at individual finite orders.

The [next interior calculation](DEEP_FLOW.md) extends (1) to
\(V\le6z\) or \(c\le-23/64\) or \(c\ge11/32\).
The [scaled small-mode test](SCALED_MODE.md) and
[upper strip](TAPERED_STRIP.md) now require
\(|c|V>z^3/3\,000\,000>3.30\cdot10^{-12}\) at any stationary point.
