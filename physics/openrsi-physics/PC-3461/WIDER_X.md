# Large initial \(X\) through \(9z\)

Work on ordered regular nonconstant stable half-lines, with inward
slope one, using [the volume-cut theorem](VOLUME_CUT.md). Its notation is
\[
 z=3m-1,\quad A=2m^3(1-m),\quad K=8m^3(1-m)^2(1-2m),
 \qquad 1/3<m<1/2,
\]
\[
 P=P_i,\quad g=G(0),\quad D=K/(2gP),\quad U=\log(g^2P),
 \quad t=g^2P/A,\quad V=-\log t,\quad
 X=\sqrt{2m(1-m)/P},\quad c=\log(\widehat g/g)/V.
\]
Here \(h=-\tfrac12\log P\) and \(\widehat g\) is the affine jet at the same \(K,U\).

**Computer-assisted theorem.** If \(X\ge2\) and \(V\le9z\),
then the [projected derivative](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
satisfies
\[
                  \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]
This conclusion is independent of accessibility. It concerns a
subregion of the connectivity question and is outside Lean.

## 1. Bounds and reduction

By the [seven-z proof](VOLUME_CUT.md) we may assume \(V\ge7z\).
Since \(V\le9z\), we have \(V<9/2\) and \(t>e^{-9/2}>1/100\). The direction bounds of
that proof and [the previous exterior result](DEEP_FLOW.md) leave only
\[
 c\ge-5/16,\qquad c\ge-1/4\quad\text{if }t\ge1/16.
\]
Indeed \(1/100>81/2^{32}>2^{-48}\), so the bounds cover all \(K\)
here. Also
\[
 \log 2\le\log X\le(1/6-c)V\le(23/48)V .
\]
Consequently \(V>9/8,\ m>3/8,\ c<1/32\) using \(\log2>2/3\),
and \(t<9/32\) since \((32/9)^{23}<2^{48}\).
The identity \(g=mX\sqrt t\) gives \(g>1/16\). Conversely
\(\widehat g^3\le At\le t/8\) implies
\[
                    g=\widehat g\,t^c\le t^{1/48}/2<1/2.
\]
Use the [regularized variables](NEGATIVE_JETS.md)
\[
 \ell=P/g,\qquad \eta=2D/g=4(1-m)(1-2m)/t,\qquad E=\ell+\eta/2 .
\]
We obtain
\[
 1/2048< 2(3/8)^3(5/8)/100<At\le P\le1/8,
 \quad \ell<2,\quad \eta<80,\quad 1/2048<\ell<E<64 .
\]

For \(q=t^{1/4}\) on a box with \(t\ge1/16\) and \(q=t^{5/16}\)
otherwise, a necessary inequality on the remaining shots is
\[
                2(1-gq)(P-gq^3)-Dq^3\ge0.                 \tag{1}
\]
This is the reversed second sign of
[the affine test](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions).
If the box straddles \(1/16\), the weaker direction bound applies
everywhere. Compute these powers by square roots. In the regularized
coordinates divide (1) by \(g>0\). All logarithm and inverse tests
apply on their certified domains only.

## 2. Two charts

For \(8z\le V\le9z\), put \(d=2^i\) and take
\[
 (g,\ell,E)\in[n,n+1]/16\ \times\ [j,j+1]d/2\ \times\ [d,2d],
 \qquad 1\le n\le7,\quad -11\le i\le5,\quad 0\le j\le3 .
\]
These 476 closed boxes cover the bounds above since \(0<\ell<E\).
Use the six-variable solver of [the preceding large-X proof](LARGE_X.md),
with the initial direction interval \([-5/16,1/32]\) and the
conditional projection by \(W=Lp\). The code uses looser lower
bounds \(g\ge1/32\) and \(t\ge1/128\). The bracket for angular
inversion starts at \(3/8\) in both charts.

Replace the four boxes indexed by
\((n,i,j)=(3,1,0),(4,0,0),(4,1,0),(5,0,0)\) with the following
cover in \((P,g,D)\). The last row starts at \(7z\).
This also covers the sole possible exception in \(X\ge2\) between
\(7z\) and \(8z\) from [the preceding proof](LARGE_X.md).

| \(g\) | \(E\) | \(V\) | Indices \(b\) | Indices \(k\) |
|---|---|---|---|---|
| \([3/16,4/16]\) | \([2,4]\) | \([8z,9z]\) | 12–15 | 0–7 |
| \([4/16,5/16]\) | \([1,4]\) | \([8z,9z]\) | 16–19 | 0–9 |
| \([5/16,6/16]\) | \([1,2]\) | \([7z,9z]\) | 20–23 | 0–5 |

Take \(a=0,1,2,3\) and
\[
           (P,g,D)\in[a,a+1]/32\times[b,b+1]/64\times[k,k+1]/8 .
\]
The bounds on \(D\) follow from \(0<D=gE-P<gE\). There is no
additional restriction on \(\ell\) in this chart. The tests for
the table use \(gE=P+D\). Selection by the center of the \(g\)
interval is valid because the input shear changes only \(P\).
All subdivisions of \(g\) are dyadic with exact displacement
assertions. Each child remains in its original strip, with the
shared endpoints tested in both strips. This gives
\[
        .000625<At=g^2P\le (3/8)^2/8=.017578125,\qquad P>1/256 .
\]
The code starts the axis evaluation only after establishing
\(P,t>.003\) and \(g>0\). A box still too wide is
subdivided. The input inequality
\((6g-4)gP+P^2+2gD\ge0\) is the initial volume inequality
\(6g+\ell+\eta/\ell\ge4\) multiplied by \(gP\).
The upper bracket \(r\) for \(m\) suffices for the cut
\(4P\le2r(1-r)\) since \(m\le r\le1/2\).
Use the [axis solver](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
with the five-variable projection by \(p\).
Neither chart changes the axis series, variational equations,
forward enclosures or positive-end criterion of its parent solver.

## 3. Refinement and conditional log-volume estimate

Subdivide the following boxes in the second chart. The indices
are \((a,b,k)\) from §2.

| \(a\) | \(k\) | \(b\) |
|---|---|---|
| 1 | 3 | 22 |
| 1 | 4 | 16, 19, 20 |
| 2 | 4 | 13, 14, 19, 20 |
| 3 | 4 | 13, 14 |

Each parent has 16 closed children. Their indices are
\((4a+u,2b+v,2k+w)\) on grids of spacing
\((1/128,1/128,1/16)\), with \(0\le u\le3\) and
\(v,w\in\{0,1\}\). On these boxes use (1) also in the form
\[
       2(1-gq)(A t^{1-3\alpha}-g^3)-Dg^2\ge0,\qquad q=t^\alpha .
\]
This follows on multiplying (1) by \(g^2/q^3\). The exponent
\(1-3\alpha\) is \(1/4\) or \(1/16\).

For these boxes tighten the positive-end cone test. At a cut,
with the physical variables of [the volume projection](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut),
put
\[
 \begin{aligned}
 &u_*=\log(G^3L/A),\quad L_0=2-2m,\quad J_0=2-4m,
 \qquad \Delta=4R-2(p+H)/3,\\
 &C= \frac{(4m/3+J_0)L_0}{\min(L,L_0)^3}(L-L_0)^2+2H^2/3 .
 \end{aligned}
\]
For stable shots with \(L>3/4,\ \Delta>0,\ 2G>J\) we have
\[
             p\Delta+(2G-J)(-u_*)\le C .                    \tag{2}
\]
Indeed at fixed \(L\), put
\[
 F(y)=6m(L_0/L)^{1/3} e^{y/3}+J_0 L_0 e^{-y}/L+L-4 .
\]
Then \(F(u_*)+2H^2/3=p\Delta\) by the constraint,
\(F'(u_*)=2G-J\), and \(F''\ge0\). Since \(u_*\le0\),
convexity gives \(F(0)\ge F(u_*)+(2G-J)(-u_*)\).
The same estimate on \(F(0)\) as in the cited proof gives (2).

Both summands on the left of (2) are nonnegative.
Use up to three passes of the previous pressure projection
and restrict \(-u_*\) additionally to \([0,C/(2G-J)]\)
when its hypotheses hold. The starting upper bound 10 suffices
since \(-u_*\le V<9/2\) by monotonicity. These intersections
restrict only the state at a cut. The variation encloses the
original fixed-direction derivative throughout.

The initial chart shear may move some descendants outside the
original interval for \(P\). On refined boxes retain that original
interval and discard a child only if its \(P\)-enclosure is strictly
disjoint from it, or if one of the previous exclusions applies.
This removes only surplus points introduced by the enclosing shear.

## 4. Replay

Use Python 3 with assertions enabled and Clang C++20. The
[driver](wider_x.py) checks both source digests when generating
the C++ programs and uses the inherited binary64 assumptions and
rounding allowances from [the volume-cut proof](VOLUME_CUT.md#4-verification-and-consequences).
Run the first command to recompute the interval tests. The second
checks rational margins, chart coverage and the
[recorded subdivision counts](wider_x_tiles.txt) only.

~~~sh
python3 -B wider_x.py --jobs 6
python3 -B wider_x.py --audit wider_x_tiles.txt
~~~

| Cover | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Regular | 472 | 234,840 | 159,961 | 4,963,719 | 1,530 | 41,247 | 74,879 | 34 |
| Bridge | 93 | 484,159 | 368,416 | 14,122,723 | 70,053 | 103,765 | 68,308 | 28 |
| Axis | 281 | 1,008,703 | 829,190 | 35,142,877 | 149,212 | 216,991 | 138,289 | 30 |
| Refined | 160 | 392,506 | 356,680 | 17,466,429 | 109,069 | 51,516 | 35,748 | 27 |
| Total | 1,006 | 2,120,208 | 1,714,247 | 71,695,748 | 329,864 | 413,519 | 317,224 | 34 |

Bridge denotes the last row in §2 and Axis denotes the first two.
Refined replaces the boxes listed in §3. The axis chart can split
before a trial integration, so axis attempts and input cuts need
not add to the node count. Every terminal box either passed the
cone test or violated a necessary condition. The recorded rows
exclude all exploratory trials and all superseded parent tiles.
