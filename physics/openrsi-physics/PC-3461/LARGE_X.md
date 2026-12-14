# Large initial \(X\) beyond \(6z\)

Use the [projected stable test](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
on ordered, nonconstant regular half-lines with inward slope one. Use
the notation of [the regularized flow](NEGATIVE_JETS.md), including
\[
 A=2m^3(1-m),\quad z=3m-1,\quad
 X=\sqrt{2m(1-m)/P_i},\quad
 t=g^2P_i/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V .
\]

**Computer-assisted theorem.** At every \(1/3<m<1/2\), the derivative
\[
 \Phi_U+(h_{\rm aff}'(U)+c)\Phi_h
\]
is nonzero whenever
\[
 V\le7z,\qquad\big[X\ge2\quad\text{or}\quad (m\ge7/16,\ X\ge3/2)\big],
\]
where the volume bound is required in both cases. This does not require
accessibility. The proof treats only part of the large-volume-deficit
region and is outside Lean.

Much of the calculation extends through \(V=8z\). Under the
same assumptions on \(X,m\), any stationary shot
with \(V\le8z\) would have to satisfy \(V>7z\) and one of the
additional restrictions below.

* In \(X\ge2\), require \(5/16<g<3/8,\ 1<E<2,\ \ell<1/2\).
* In \(3/2\le X\le2,\ m\ge7/16\), require \(3/16<g<5/16,\ 2<E<4,\ \ell<1\).

## 1. Why two finite grids suffice

By [the previous interior theorem](DEEP_FLOW.md) it suffices to consider
\(6z\le V\le8z,\ c\ge-23/64\). The previous proof is independent of
the present calculation. Use its affine estimate
\[
   |\log X+cV|\le V/6,\qquad g=mX\sqrt t .
\]
Since \(z<1/2\), we have \(V<4,\ t>e^{-4}>1/64\).
The regularized inputs and angular relations are
\[
 \ell=P_i/g,\quad \eta=K/(g^2P_i),\quad E=\ell+\eta/2,\quad
 \eta=4(1-m)(1-2m)/t,\quad K=2g^3\ell(E-\ell).
\]
Recall \(0<g<1,\ 0<\ell<E\).

**Wide grid.** Take \(X\ge2\). Then
\[
  \log 2\le(1/6+23/64)V=(101/192)V .
\]
Hence \(V>1\), so \(m>3/8\). Moreover \(t<9/32\), since
\((32/9)^{101}<2^{192}\). As \(\log2>2/3\) and \(V<4\),
we have \(c\le1/6-(\log2)/V<0\). The grid can therefore use
\([-23/64,0]\) for \(c\).
With these bounds we obtain
\[
 g>1/16,\quad
 1/1024<2(3/8)^3(5/8)/64\le At\le P_i\le1/8,\qquad
 \eta<40,\quad 1/1024<E<32.
\]
For the upper bound on \(E\), use \(\ell\le2\).

**Middle grid.** Take \(m\ge7/16,\ 3/2\le X\le2\). Then
\(V\ge15/8\), so \(t\le e^{-15/8}<5/32\).
Since \(\log(3/2)>1/6\), we have \(c<1/8\) and can use
\([-23/64,1/8]\). The remaining bounds are
\[
 \begin{gathered}
 g>1/16,\quad .12<2(7/16)(9/16)/4\le P_i\le2/9<.23,\quad
 K\le K(7/16)<.03,\\
 \eta<18,\qquad
 1/16<E\le(2/9)16+9<16 .
 \end{gathered}
\]
Here \(K(m)=8m^3(1-m)^2(1-2m)\) decreases on the angular interval.

## 2. Direction and cuts

Put \(d=2^i\) in this section only. In \((g,\ell,E)\) take
\[
 [n,n+1]/16\ \times\ [j,j+1]\,d/2\ \times\ [d,2d]
\]
for \(1\le n\le15,\ 0\le j\le3\). Take \(-10\le i\le4\)
in the wide grid and \(-4\le i\le3\) in the middle grid.
These 900 and 480 boxes cover §1, since \(0<\ell<E\).

The [replay program](large_x.py) pins the source of the
[earlier band calculation](NEGATIVE_JETS.md#2-bounds-and-covering-boxes).
The base calculations change the grid, angular brackets, initial direction
interval and input cuts. Invert \(K(m)\) by the same pair of interval
bisections starting at \([3/8,1/2]\) in the wide grid and
\([7/16,1/2]\) in the middle grid, justified by §1.
Enforce \(4P_i\le2m(1-m)\) on the wide grid. On the middle
grid use \(4P_i\ge2m(1-m)\) and \(9P_i\le8m(1-m)\).
The affine lower bound \(c\ge-23/64\) needs
\[
  2(1-gt^{23/64})(A-g^3t^{5/64})
             -\tfrac12\eta g^3 t^{5/64}\ge0 .
\]
This is \(D_{23/64}\ge0\) in the
[earlier sign calculation](NEGATIVE_JETS.md#6-extension-to-the-direction-threshold-2364).
It uses successive square roots. The tests on \(V\) use interval
logarithms and are skipped if these cannot be enclosed.
The variation at constant \(K,c\), changes of input coordinates,
axis series, six-variable Taylor flow, necessary conditions for
stability and positive-end tangent test are unchanged from
[the regularized proof](NEGATIVE_JETS.md#3-direction-and-coordinate-change).
The same arithmetic assumptions and error allowances apply.

The base grids use \(V\le8z\). For the following closed boxes
we use an independent calculation through \(7z\), with the same input bounds as §1.

* Wide grid \((n,i,j)=(5,0,0)\).
* Middle grid \((n,i,j)=(3,1,0)\).
* Middle grid \((n,i,j)=(4,1,0)\).

The extra restrictions in the theorem follow from this list.
At the outside faces of each listed block the adjacent boxes
verified through \(8z\) supply the shared endpoints.

For the wide box on that list, use the
[previous direction cutoff](DEEP_FLOW.md), since \(t>1/64>81/2^{32}\).
This leaves \(c\in[-11/32,0]\) and replaces the affine test in §2
by
\[
 2(1-gt^{11/32})(A-g^3 t^{1/32})
      -\tfrac12\eta g^3t^{1/32}\ge0 .
\]
Use 64 dyadic subdivisions of the specified box, indexed by
\(n=10,11,\ i=0,\ldots,7,\ j=0,\ldots,3\), with coordinates
\[
 [n,n+1]/32\ \times\ [j,j+1]/8\ \times\ (1+[i,i+1]/8).
\]
The margin and grid checks verify the resulting intervals meet at
the endpoints of the original box.

## 3. Conditional volume estimate

On the indicated difficult boxes only, tighten the state used by
the tangent test. This change does not affect the forward integration.
In this section let \(\ell=L>0\) denote the value at the current cut. Put \(p=W/\ell,\ H=p-3a\),
\(J=4-\ell-6G+4Rp-2(p^2+pH+H^2)/3\).
On a stable shot \(W\ge0\). If \(2G>J\), \(\ell>.75\) and
\(d_0=4R-2(p+H)/3>0\), the
[physical cut bound](UNIFORM_FLOW.md#2-transport-of-the-variation)
gives
\[
 W\le \frac{\ell}{d_0}\left[
 \frac{(4m/3+J_0)L_0}{\min(\ell,L_0)^3}(\ell-L_0)^2
       +2H^2/3\right],
 \quad L_0=2-2m,\quad J_0=2-4m .
\]
Indeed at fixed \(\ell\), \(6G+J\) is convex in the log volume
with derivative \(2G-J\), so increases to its limiting volume.
There \(6G+J+\ell-4\) equals
\(6m(L_0/\ell)^{1/3}+J_0L_0/\ell+\ell-4\), which vanishes
with its first derivative at \(L_0\). Half its second derivative
between \(\ell\) and \(L_0\) is bounded by the displayed coefficient.

For each state component \(x\) the model is
\(x=x_0+\sum_{j=1}^{15}x_jr_j\), sharing the nine input linear
and quadratic monomials and six error frame coordinates \(r_j\)
with \(W\). For any binary64 \(b\),
\[
 x=x_0+b(W-W_0)+\sum_j(x_j-bW_j)r_j.
\]
Use a numerical least-squares value for \(b\) as an exact constant.
The residual coefficients are computed by intervals and the
sum of absolute bounds uses the inherited positive widening.
Intersect the resulting interval with the original one, recompute
the bound on \(W\) if its hypotheses hold and repeat at most twice.
For an empty intersection, stability is impossible. All variation
bounds are retained since the identities constrain the base shot only.

## 4. Replay

Run from this directory with assertions enabled and Clang C++20.

~~~sh
python3 -B large_x.py --jobs 6
python3 -B large_x.py --audit large_x_tiles.txt
~~~

The first command recomputes the interval inequalities and checks
the rational margins of §1. The second checks those margins, the
[stored tile grid](large_x_tiles.txt) and subdivision totals only.

| Cover | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Wide | 899 | 2,539,259 | 2,306,790 | 121,336,025 | 431,427 | 606,183 | 232,469 | 36 |
| Middle | 478 | 321,992 | 221,855 | 10,262,770 | 4,173 | 56,925 | 100,137 | 38 |
| Wide through 7z | 64 | 635,954 | 585,480 | 29,515,185 | 122,919 | 144,616 | 50,474 | 25 |
| Middle through 7z | 2 | 63,654 | 45,418 | 1,504,065 | 0 | 13,592 | 18,236 | 29 |
| Total | 1,443 | 3,560,859 | 3,159,543 | 162,618,045 | 558,519 | 821,316 | 401,316 | 38 |

We tested some of the difficult boxes beyond the stated bounds.
Those exploratory trials are omitted. Every included solver source
matches the translation unit used in its run.
Each terminal box was excluded by necessary conditions or passed
the tangent test. No unfinished branch enters the calculation.
