# Stable volume cuts and the seven-z exclusion

Use ordered axes, unit inward slope and regular nonconstant stable
half-lines. In [the preceding interior proof](DEEP_FLOW.md) put
\[
\begin{gathered}
 1/3<m<1/2,\quad K=8m^3(1-m)^2(1-2m),\quad z=3m-1,\quad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i=G_x(0)+2g(1-g),\quad D=D_0=K/(2gP),\\
 B=g^2P,\quad U=\log B,\quad h=-\tfrac12\log P,\quad
 X=\sqrt{2m(1-m)/P},\\
 t=B/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V .
\end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(K,B\).

**Computer-assisted theorem.** The fixed-direction derivative
\[
             \Phi_U+(c+h'_{\rm aff}(U))\Phi_h
\]
is nonzero if **any** of the following conditions holds.

* \(V\le7z\).
* \(c\ge1/4\).
* \(c\le-5/16\) and \(K\ge2^{-44}\).
* \(|c|\ge1/4\) and \(t\ge1/16\).

For \(-11/32\le c\le-5/16\) we also have nonvanishing whenever
\(t\ge2^{-48}\), irrespective of \(K\). All stable shots satisfy
\[
                    D<4,\qquad t>2K^2.                       \tag{1}
\]
These tests do not assume that a shot is accessible from Kerr.
The conclusions concern the limiting problem, outside Lean.

## 1. Using the volume equation at a cut

The independent inputs, regular axis series, moving frame and tangent
come from [the interior calculation](DEEP_FLOW.md#2-detecting-the-fixed-direction-tangent)
and [the regularized flow](NEGATIVE_JETS.md#3-direction-and-coordinate-change).
We improve the endpoint test by restricting **values** to the subset
that could be stable. Throughout this section \(p\) is the derivative
of log volume in the time of [the physical equations](MIDDLE_FLOW.md#2-what-is-propagated).
It is nonnegative. The normalized log volume
\(u=\log(G^3L/A)\) is nonpositive. Put
\[
 L_0=2-2m,\quad J_0=2-4m,\quad b=\min(L,L_0),
 \quad \Delta=4R-2(p+H)/3 .
\]
When \(2G>J\), \(L>3/4\) and \(\Delta>0\), we have
\[
 0\le p\le
 \frac{(4m/3+J_0)L_0(L-L_0)^2/b^3+2H^2/3}{\Delta}.         \tag{2}
\]
Indeed, the constraint gives \(p\Delta=6G+L+J-4+2H^2/3\).
At fixed \(L\), the derivative of \(6G+J\) with respect to \(u\)
is \(2G-J\) and is increasing. At \(u=0\) the first four terms
are \(f(L)=6m(L_0/L)^{1/3}+L+J_0L_0/L-4\).
Both \(f\) and \(f'\) vanish at \(L_0\). The bound for \(f''/2\)
on the intervening segment is \((4m/3+J_0)L_0/b^3\), as in
[the earlier volume exclusion](MIDDLE_FLOW.md#3-excluding-states-that-cannot-be-stable).

Here is how we transfer a bound on a single coordinate to all the
others. At a fixed cut write the enclosure in shared columns as
\[
 Y_i=y_i+\sum_j a_{ij}\theta_j,\qquad |\theta_j|\le h_j .
\]
The first nine columns enclose three linear input deviations and six
quadratic monomials. The last five or six columns enclose the error
in the moving frame. For any coordinate \(q\) with \(Y_q\in I_q\),
any finite binary coefficient \(\beta\), and any constant \(s\),
\[
 \begin{split}
 Y_i+s\theta_3 &\in y_i+\beta(I_q-y_q)+[-S,S],\\
 S&=\sum_j h_j|a_{ij}+s\,{\bf1}_{j=3}-\beta a_{qj}|.
 \end{split}                                                   \tag{3}
\]
This follows by subtracting \(\beta(Y_q-y_q)\) before taking absolute
values. The least-squares choice of \(\beta\) affects sharpness only.
All residual coefficients use interval arithmetic. The positive sum
uses at most 15 terms with the existing widening and underflow guard.

* In the [five-variable calculation](volume_cut.cpp), take \(q\)
  to be the slot of \(p\). In the \(X,t,m\) chart, \(\theta_3=m-m_*\)
  even after the shear of \(X\). For \(L-L_0\) or \(J-J_0\), use
  \(s=2\) or \(4\) and subtract \(L_0(m_*)\) or \(J_0(m_*)\).
  Elsewhere \(s=0\). In the \(P,g,D\) chart \(m\) is enclosed
  separately, so we use interval subtraction.
* In the [six-variable version](volume_w.cpp), use \(q\) for
  \(W=Lp\), with \(s=0\). Multiply (2) by \(L>0\) and recover
  \(p=W/L,\ H=p-3a\). This is also the argument in
  [the large-\(X\) proof](LARGE_X.md). The grid named negative uses the original six-variable endpoint test.

Intersect (3) with the direct enclosures and alternate with (2)
for at most two passes. An empty intersection excludes a stable
shot. The tests for \(u\le0\) use the same principle.
These restrictions only enter the cone test. The tangent still
encloses the full fixed-\(K,c\) variation of the original family,
including changes of the cut time. No derivative of a clipped
interval is taken. If the [end cone](MID_CONE.md) does not certify
transversality, the unmodified enclosure remains available for
further propagation or subdivision.

## 2. The band and the two outer directions

It suffices to consider \(V\ge6z,\ -23/64\le c\le11/32\) by
[the six-z result](DEEP_FLOW.md), and \(m>87/256\) by
[the tapered strip](TAPERED_STRIP.md).
In particular \(t<15/16\). The previous estimates give
\[
  P<11/4,\quad X^2>16/99,\quad |\log X+cV|\le V/6,\quad
  g=mX\sqrt t,\quad D=2m(1-m)(1-2m)X/\sqrt t .                \tag{4}
\]
For \(r=t^a,\ a>0\) we use the necessary signs from
[the affine polynomial](DEEP_FLOW.md#2-detecting-the-fixed-direction-tangent)
\[
\begin{array}{ll}
 c\ge a:& g<r,\quad 2(r-g)(Pr^3-g)-Dr\ge0,\\
 c\le-a:& 2(1-gr)(P-gr^3)-Dr^3\le0 .
\end{array}                                                    \tag{5}
\]
For the reverse direction bounds use the opposite weak signs,
testing the first one only for \(g<r\).
On the directions grid the additional exclusion at \(a=1/4\)
requires that **both** alternatives in (5) be impossible.

All grid endpoints are included. In the first chart take
\(X\in[i,i+1]/16,\ m\in[n,n+1]/256\).
For \(j=10,11\) take \(t\in1-[2,4]2^{j-15}\).
Otherwise take \(t\in[j-100,j-99]/32\).

| Grid | \(V\) | \(n\) | \(j\) | \(i\) |
|---|---|---|---|---|
| band | \([6z,7z]\) | 87–111 | 10, 11, 103–123 | 6–31 |
| band | \([6z,7z]\) | 112–127 | 10, 11, 103–123 | 6–23 |
| directions | \([7z,\infty)\) | 87–119 | 10, 11, 104–123 | 6–69 |

For \(V\ge7z,\ t\ge1/8\), we have \(m<120/256\) and
\(X\le8^{1/6+23/64}<70/16\). Thus the last row handles
\(|c|\ge1/4\) throughout that region.

For \(V\le7z\) one has \(t\ge e^{-7/2}>1/64\). If \(t\le3/32\)
then \(m>7/16\), since \(e^{35/16}<32/3\). The [large-\(X\)
calculation](LARGE_X.md) covers \(X\ge2\) for every \(m\) and
\(X\ge3/2\) for \(m\ge7/16\). Thus the only part of the band
left by these tests has \(t\in[1/64,3/32], X\le3/2\).

For that part and the positive direction take
\(P\in[n,n+1]/8,\ g\in[i,i+1]/64,\ D\in[j,j+1]/8\).

| Grid | \(t\) | Additional conditions | \(n\) | \(i\) | \(j\) |
|---|---|---|---|---|---|
| axis | \([1/64,3/32]\) | \(6z\le V\le7z,\ X\le3/2\) | 0–21 | 0–15 | 0–23 |
| positive | \([2^{-16},1/16]\) | \(V\ge7z,\ c\ge1/4\) | 3–21 | 0–11 | 0–9 |
| positive-bridge | \([1/16,1/8]\) | \(V\ge7z,\ c\ge1/4\) | 3–21 | 0–11 | 0–9 |

In the axis row \(P\ge16/81>.19,\ g<1/4,\ D\le(4/27)(3/2)8<3\)
by (4). Also \(.00077<B\le3/256\).
In the positive rows \(X\le t^{1/12}\), hence \(t>(16/99)^6>2^{-16}\).
Then \(P>4/9,\ g<12/64\) and (5) gives
\(D<2Pt^{3/4}<(11/2)(1/8)^{3/4}<10/8\).
For the input cuts we have \(.00000075<B\le1/64\), and \(B>.003\)
on the bridge, from \(4/81\le A\le1/8\).

Three positive boxes with \(n=18,19,20,\ i=j=0\) use a finer grid
called positive-split. Replace them by the 48 boxes
\[
 P\in[n,n+1]/32,\quad g\in[i,i+1]/256,\quad D\in[0,1/8],
 \qquad 72\le n\le83,\quad 0\le i\le3.
\]
Here (5) also gives the equivalent necessary test
\[
 2g\big(1-(g^2A/P)^{1/4}\big)
    \big((P^7g^2/A^3)^{1/4}-1\big)-D\ge0
\]
by dividing by \(r=t^{1/4}\). This reduces interval dependence.

## 3. Small volume on the negative side

First use the [scalar jet calculation](TRIJET.md#1-a-scalar-cover)
on \((P,D,g)\in[0,8]\times[0,64]\times[n,n+1]/16\),
\(0\le n<16\). The previous bounds \(P<11/4\) and
\(g/2+3P/16+D/48\le1\) suffice for this initial box.
It uses the original jet series, the volume and growth checks
and the angular inversion of [the regularized calculation](NEGATIVE_JETS.md).
For \(c\le-a,\ 0<a<1/3\), multiply the second sign in (5)
by \(g^2/t^{3a}\) to obtain
\[
 2(1-gt^a)(At^{1-3a}-g^3)-Dg^2\le0.                       \tag{6}
\]
For \(d\le t\le v\), replace \(t^a\) by \(v^a\) and
\(t^{1-3a}\) by \(d^{1-3a}\) for a strict positive exclusion.
Indeed \(1-gv^a>0\) on the true input. Strict positivity then
forces both factors positive, and neither can decrease when
restoring the true \(t\). Use repeated square roots.

Every retained scalar box satisfies the entries in the last column.

| Grid | Direction | \(t\) | Verified bounds |
|---|---|---|---|
| jets | all | \((0,1)\) | \(D<4,\ 4APD^2<1/2\) |
| scalar | \(c\le-5/16\) | \([2^{-20},1/8]\) | \(g>1/4,\ P<1/4,\ D<1\) |
| thin-scalar | \(c\le-5/16\) | \([2^{-48},1/8]\) | \(g>1/8,\ P<1/4,\ D<2\) |
| bridge-scalar | \(c\le-1/4\) | \([1/16,1/8]\) | \(g>1/8,\ P<1/2,\ D<2\) |

The first row proves (1) because \(K^2/t=4APD^2\).

For the physical calculations assume \(c\ge-11/32,\ V\ge7z\).
Since \(\widehat g^3\le B=At\), we have
\[
  g=\widehat g\,t^c\le\tfrac12 t^{-1/96}.
\]
In particular \(g<10/16\) for \(t\ge2^{-20}\) and \(g<12/16\)
for \(t\ge2^{-48}\). This eliminates a costly part of the
small-volume domain. Use
\[
 \ell=P/g,\quad E=(P+D)/g,\quad 0<\ell<E,\quad
 \ell=At/g^3,\quad K=2g^3\ell(E-\ell).
\]
The [regularized chart](NEGATIVE_JETS.md#2-bounds-and-covering-boxes)
takes \(d=2^i\) and
\[
 (g,\ell,E)\in[n,n+1]/16\times[j,j+1]d/2\times[d,2d],
 \qquad j=0,1,2,3 .
\]
Only at \(i=-25\) replace the last interval by \([0,2d]\).

| Grid | Direction | \(t\) | \(n\) | \(i\) |
|---|---|---|---|---|
| negative | \(c\le-5/16\) | \([2^{-20},1/16]\) | 4–15 | −8 to 2 |
| small-E | \(c\le-5/16\) | \([2^{-20},1/16]\) | 4–9 | −23 to −9 |
| thin-flow | \(c\le-5/16\) | \([2^{-48},2^{-20}]\) | 2–11 | −25 to 4 |
| negative-bridge | \(c\le-1/4\) | \([1/16,1/8]\) | 2–9 | −9 to 4 |

The negative-bridge box \((n,i,j)=(5,0,0)\) uses 256 smaller
boxes called negative-split. Their coordinates are
\[
 [n,n+1]/128\times[j,j+1]/8\times(1+[i,i+1]/8),
 \quad 40\le n\le47,\quad 0\le i\le7,\quad 0\le j\le3 .
\]
Their union is exactly the replaced box.

The first two rows have \(E<5\) and
\(E>\ell\ge2^{-20}(4/81)/(5/8)^3>2^{-23}\).
The third has \(E<18\), and the fourth has
\(2^{-9}< (4/81)/16<E<20\).
In addition to (6), \(c\ge-11/32\) requires
\[
 2(1-gt^{11/32})(A-g^3t^{1/32})-Dg^2t^{1/32}\ge0 .
\]
The angular bisections in the jet charts can start at \(86/256\)
because of the strip already excluded. The logarithmic enclosure of
\(c\) in the thin-flow solver uses the looser upper bound \(1/16\)
for \(t\), which still encloses every target. The regularized
axis series and tangent are defined even for boxes touching \(\ell=0\).
Only positive jets are asserted to give actual shots.

To handle \(t<2^{-48}\) and \(c\le-5/16\), (6) gives
\[
 2At^{1/16}\le(2g+D/(1-gt^{5/16}))g^2 .
\]
Since \(K=2AtD/g\), we conclude by (1) and \(t^{5/16}<1/64\)
that
\[
 \frac{K}{t^{31/32}}
 \le D\sqrt{2A(2g+D/(1-gt^{5/16}))}
 < 4\sqrt{(2+4\cdot64/63)/4}<5.
\]
Thus \(K<5\cdot2^{-93/2}<2^{-44}\). For \(c<-11/32\),
[the older exclusion](DEEP_FLOW.md) already applies if
\(K\ge2^{-61}\) or \(t\ge81/2^{32}\). This proves the stated
negative-direction claims, including the restriction on \(K\)
for a full ray. It leaves the very small-\(K\) exception in
\(-23/64<c<-11/32\) subject to the older bounds.

## 4. Verification and consequences

The [driver](volume_cut.py) checks the hashes of its parent sources.
It uses the binary64 assumptions and error charges of
[the earlier replay](DEEP_FLOW.md#4-verification-and-scope)
and [the regularized solver](NEGATIVE_JETS.md#5-arithmetic-and-replay).
The input shears have interval assertions on the enlarged radii.
The grids use exact dyadic radii and check their subdivisions.
A work limit, invalid enclosure or undecided test cannot certify
a terminal box. Every retained nonscalar leaf has certified
transversality. In the scalar grids the retained leaves certify
only the displayed jet bounds.

Use Python 3 with SymPy and Clang C++20. The first two commands
recompute the new interval inequalities, including the complementary
large-\(X\) grid. The remaining commands check algebra, grid coverage
or saved records without redoing those integrations.

~~~sh
python3 -B volume_cut.py --jobs 8
python3 -B large_x.py --jobs 8
python3 -B verify_volume_cut.py
python3 -B large_x.py --audit large_x_tiles.txt
~~~

The [replay summary](volume_cut_replay.txt) gives the counts and
hashes. The [record](volume_cut_tiles.txt) uses the zero-based grid
index and executable arguments, followed by the numbers of nodes,
axis attempts, trial steps, retained leaves, flow exclusions, input
exclusions and maximum depth. Each row is a finite tree or a forest
over the \(X\) input bins.

For every fixed \(K\), [properness and continuation](TUBE.md#6-from-the-derivative-to-connectivity)
give one simple shot per direction on the positive ray \(c\ge1/4\)
and the negative ray \(c\le-23/64\). The latter extends to
\(c\le-11/32\) at \(K\ge2^{-61}\), and to \(c\le-5/16\)
at \(K\ge2^{-44}\). Indeed all volumes are covered on each stated
ray, and the count is one at large magnitude. The restricted
\(t\ge1/16\) bound alone does not give a count at fixed \(t\).
Together with [the quadratic estimate](QUADRATIC_MODE.md), (1)
gives one simple shot on each small signed interval
\[
               0<|c|\le \frac{10^{-6}z^2}{\log(1/(2K^2))}.
\]
Use the existing count close to zero and the absence of stationary
points on this whole interval. The [remaining region](CONNECTIVITY.md#what-remains-at-intermediate-angles)
still permits intermediate directions. This argument neither
constructs nor rules out a detached component.

**Subsequent improvement.** The [extended calculation](EIGHTH_FLOW.md)
excludes every \(V\le 8z\) and every \(m\le 53/128\).
The [uniform mode proof](UNIFORM_MODE.md) increases the simple-shot
interval to \(0<|c|\le1/\big(4{,}000{,}000\log(1/(2K^2))\big)\).
