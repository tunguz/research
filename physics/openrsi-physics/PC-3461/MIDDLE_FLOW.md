# An interior angular band with a complete count in a range of directions

Consider the regular stable half-lines of [the compactness
theorem](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
Keep the axes ordered. Write
\[
 \begin{aligned}
 K(m)&=8m^3(1-m)^2(1-2m), & L_0&=2-2m,\quad J_0=2-4m,\\
 \mathcal U&=\log(G^2P), &h&=-\tfrac12\log P,\\
 V&=\mathcal U_A-\mathcal U_i, & t&=e^{-V},\quad X=e^{h_i-h_A},\\
 c&=(h_{\rm aff}(\mathcal U_i)-h_i)/V, & \mathcal J&=1/|c|.
 \end{aligned}
\]
Subscript \(i\) denotes the regular axis. \(A\) denotes the homogeneous
solution, with \(G=m,\ P=mL_0\). The last line is the [projection
without forced turns](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
The calligraphic letter distinguishes it from the evolution variable \(J\).

**Computer-assisted theorem.** In each row of the table, at each
prescribed \(t\) there is exactly one stable shot per sign. Both are
regular points of both projections. Their local discriminant orders
are zero. Each belongs to the arc from \(A\).

| Angular parameter | Normalized axis volume |
|---|---|
| \(\lvert m-7/16\rvert \le 1/1024\) | \(1/2\le t<1\) |
| \(\lvert m-7/16\rvert \le 1/8192\) | \(3/8\le t<1\) |

**Full direction count.** Throughout the wider band, for **every**
\(|c|\ge1\), the entire signed stable plane has exactly one shot along
that direction, a simple zero. This includes the part of the plane
below both volume cutoffs. Equivalently, each sign has one shot at
each \(0<\mathcal J\le1\). Section 4 supplies the additional exclusion
needed for this assertion.

The wider band corresponds to
\(K(449/1024)\le K\le K(447/1024)\), approximately
\([0.0261658896,0.0268230275]\). The volume cutoff in the earlier
[all-angle estimate](UPPER_DISCRIMINANT.md) was \(V\le(3m-1)/1296\).
At \(m=7/16\) the new cutoff is \(\log(8/3)\), over 4,000 times
as large. A separate [double-end argument](D_TRANSFER.md)
and [scalar estimate](SMALL_DIRECTION.md) give the full count of
one simple shot for \(0<|c|\le10^{-84}\) across \(.42\le m\le.45\).

These are results for the limiting stable section, outside Lean.
The [subsequent intermediate calculation](INTERMEDIATE.md)
extends the two tests to \(t\ge1/16\) in the wider of the two
table rows. It gives the full direction count for \(|c|\ge23/128\)
and \(0<|c|\le1/600{,}000\) in that row.
The [full direction proof](TUBE.md) fills in all intervening
directions and gives \(B^J_\xi(K)=0\) there, with a uniform
consequence for sufficiently high orders. Connectivity at
every finite order remains open.

## 1. The two directions

The parameterization
\[
 g=G_i=mX\sqrt t,\qquad P_i=mL_0/X^2,\qquad D_0=K/(2gP_i)
\]
is invertible for positive jets at fixed \(m\).
At fixed volume the direction \((\delta X,\delta t)=(1,0)\)
tests \(\Phi_{h_i}\), up to a positive factor.
For fixed \(c\) put
\[
 B=h_{\rm aff}(\mathcal U_i)+Vh_{\rm aff}'(\mathcal U_i)-h_i,\qquad
 (\delta X,\delta t)=\left(1,\frac{tV}{XB}\right).
\]
Indeed \(\delta h_i=(c+h_{\rm aff}')\delta\mathcal U_i\).
We use this direction only if \(B\) is separated from zero.
In the volume boxes of the theorem we have
\[
                 B\in-\log X+[0,5/64]V^2 .                     \tag{1}
\]

For a proof, put \(v=\log g\), \(F(v)=\log\mathcal B(g)\), where
\(\mathcal B=(g^3+\sqrt{g^6+Kg^3/(1-g)})/2\) is the affine
volume. On the affine segment up to \(m\), let
\(b=1-(1+K/(g^3(1-g)))^{-1/2}\) and \(H=3-g/(1-g)\).
Here \(0\le b\le1,\ 2\le H\le3\), and
\[
 F'=3-bH/2,\qquad
 F''=H^2b(2-b)(1-b)/4+b(3-H)(4-H)/2 .
\]
In fact \(0\le F''/(F')^3\le1/8\). At fixed \(b\),
\((F')^3/8-F''\) is concave in \(H\), as its second derivative is
at most \(9b^2/16-b\). At \(H=2\), \(F''=1-(1-b)^3\le1\) and
\(F'\ge2\). At \(H=3\) the ratio is
\(2b(1-b)/(3(2-b)^2)\le1/12\). Since
\(h_{\rm aff}(\mathcal U)=F^{-1}(\mathcal U)-\mathcal U/2\),
Taylor's formula about \(\mathcal U_i\) gives (1) even with \(1/16\).

## 2. What is propagated

Normalize the inward volume coordinate \(x\) by \(Q(0)=0,Q_x(0)=1\).
Use \(x_s=\sqrt Q,\ T=\sqrt2 s\) and primes for \(T\)-derivatives.
Put
\[
 R=(\log\sqrt Q)',\quad p=\mathcal U',\quad L=P/G,\quad
 H=(\log L)',\quad J=K/(G^3 L^2),\quad Z=(p^2+pH+H^2)/3 .
\]
In these variables [the volume equations](ADS_JACOBI.md)
and their constraint give
\[
 \begin{aligned}
 6G&=4-L-J+4Rp-2Z,\\
 R'&=1/2-(L+J)/4-R^2+Rp-Z/2=(3G-1)/2-R^2,\\
 p'&=Rp-Z,\qquad L'=LH,\\
 H'&=1-L+J/2-RH,\qquad J'=-J(p+H).                         \tag{2}
 \end{aligned}
\]
The last component is essential at intermediate \(K\).
A solution tending to the upper equilibrium has
\(p\ge0,\ 0<G<1,\ L,J>0,\ R\ge-1,\ \mathcal U\le\mathcal U_A\).
These follow from the maximum test and volume monotonicity in
[the cap argument](UPPER_DISCRIMINANT.md#1-from-the-volume-deficit-to-a-bound-on-the-axis-jet)
and \(R'\le1-R^2\). At the axis also
\[
  D_*=6g+P_i/g+2D_0/P_i-4\ge0,\qquad
                 g/2+3P_i/16+D_0/48\le1,                    \tag{3}
\]
by \(\mathcal U_x(0)=D_*\) and [the jet bound](TAIL_FACES.md#1-the-finite-domain),
whose scalar proof applies for positive \(K\).

A finite cut uses the [canonical tests](MID_CONE.md) in §§1 and 6 of
that note. The conversion uses
\[
 u=\log(J_0L_0/(JL)),\qquad e=-(\log(L/L_0)+J_0u/(4-2m))/3 .
\]
For the first variation at fixed \(m\) the two formulas
\(\delta u=-\delta J/J-\delta L/L=3\delta G/G+\delta L/L\)
are interchangeable by the constraint. The solver differentiates the
conversion, including the exponential change of time. A moving cut adds
a multiple of the flow vector, tangent to the stable manifold. Thus
passing the test anywhere along a candidate shot excludes tangency at
the axis. A failed test leads to further transport or subdivision.

## 3. Excluding states that cannot be stable

The volume inequality is checked in both forms \(G^3L\le m^3L_0\)
and \(LJ\ge L_0J_0\). Here are the other tests in the flow.

* When \(2G>J\), \(6G+L+J-4\) is increasing up to \(\mathcal U_A\)
  at fixed \(L\). Indeed its first derivative is \(2G-J\) and its
  second is positive. Its upper bound
  \(f(L)=6m(L_0/L)^{1/3}+L+J_0L_0/L-4\) has a double zero at \(L_0\).
  For \(b=\min(L,L_0)\), on the intervening segment
  \(f''/2\le (4mL_0/3+J_0L_0)/b^3\). Hence
  \[
    p(4R-2(p+H)/3)\le
    (4mL_0/3+J_0L_0)(L-L_0)^2/b^3+2H^2/3.
  \]
  A positive lower bound on the factor multiplying \(p\) gives
  an upper bound on \(p\).
* With \(b=3m/(2-m)\), \(A_0=1/4-b^2/12\) and \(d=\sqrt{3m-1}\),
  the [global radial comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
  gives
  \[
  R-\frac b6(H+p/2)-\frac{A_0}2p+
   \frac d{\sqrt2}\left(1+\frac{3-b}4(G/m-1)+
                            \frac{1-b}4(L/L_0-1)\right)>0 .
  \]
  Here \(h'=-(H+p/2)/3\). The code may skip this test at large \(R\).
* Suppose \(R\le1\) at a cut with \(p=p_*\), \(Q=Q_*\).
  The *remaining* deficit \(v=\mathcal U_A-\mathcal U\) obeys
  \[
       V\ge v\ge p_*-\tfrac14\log(1+4p_*)
                  \ge p_*(1-1/\sqrt{1+4p_*}).                 \tag{4}
  \]
  Indeed \(6G+L+J\ge6(2K)^{1/6}>7/2\) by weighted AM–GM and
  \(K>1/40\) here. For a further displacement \(y\sqrt{Q_*/2}\)
  in \(x\), \(Q/Q_*\le(1+y)^2\) since \(Q_{xx}\le4\).
  Also \(Q\mathcal U_x/\sqrt{2Q_*}\ge p_*-y/4\) by
  \((Q\mathcal U_x)_x=6G+L+J-4\). Integrate the quotient up to
  \(y=4p_*\), then use \(\log w\le(w-1)/\sqrt w\) for \(w\ge1\).
  The last expression in (4) increases with \(p_*\). Six Taylor
  terms beyond the constant give a lower bound on its exponential,
  to compare with \(1/t\), \(LJ/(L_0J_0)\) and \(m^3 L_0/(G^3L)\).

All restrictions are necessary only on the stable subset. They
need not hold for nearby initial conditions in a tested direction.
In particular, restricting a state interval does **not** restrict
its derivative by the same inequalities.

## 4. Coverage of the plane and the exterior direction test

For any stable axis \(P_i\le16/3\) by (3), so \(X>1/4\). Also
\(X<1/(m\sqrt t)\) by \(g<1\). The main cover uses
\[
\begin{array}{c|c|c}
 t& X & m-7/16\\ \hline
 [1/2,1]&[1/4,7/2]&[-1/1024,1/1024]\\
 [3/8,1/2]&[1/4,4]&[-1/8192,1/8192].
\end{array}
\]
Boxes wholly above \(t=.99988\) are already covered by
[the upper theorem](UPPER_DISCRIMINANT.md), since
\(-\log(.99988)\le .00012/.99988<(3m-1)/1296\). We omit
the homogeneous point itself. All other boxes must exclude stability
or prove both transversality tests wherever stable.

To count the whole line of each specified \(c\) we still have to
check axes of arbitrarily small volume. From \(3/2\le F'\le3\)
in §1 the affine axis satisfies
\[
          m t^{2/3}\le\widehat g(\mathcal U_i)\le m t^{1/3}.
\]
For \(c\ge1\) this forces \(X\le t^{5/6}\), and for \(c\le-1\)
it forces \(X\ge t^{-5/6}\), by \(cV=\log(\widehat g/g)\).
At \(t\le1/16\) the first contradicts \(X>1/4\) and the second
gives \(g\ge m t^{-1/3}>1\).

For \(1/4\le t\le1/2\) one may strengthen the second condition to
\(X\ge1/t\). Indeed on the affine segment to \(m\),
\(g\ge m(1/4)^{2/3}>.17\), so \(H<2.8\) in §1. Moreover
\(K/(g^3(1-g))\le16L_0^2J_0/(1-m)<10\), hence \(b<.70\)
and \(F'>2\). This gives \(\widehat g\ge m\sqrt t\).

The [exterior checker](middle_direction.cpp) covers
\(1/16\le t\le1/2,\ 1/4\le X\le10\) on the entire wider band.
Here \(1/(m\sqrt t)<10\). It drops a box using these power
conditions or a violation of (3) or \(g<1\), or checks **exclusion**
by the finite flow. If a cone test fires on even one child of a
flow attempt, that attempt cannot establish exclusion. The algorithm
then returns to the initial data and subdivides. Thus there are
no further shots with \(|c|\ge1\), even on other components.

## 5. From local tests to global counts in the stated ranges

Fix \(m\). On each closed subinterval of the tested \(t\)-range
away from 1, the projection of the stable set is proper by
[compactification](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
The extra point \(D\) has \(t_D=(1-2m)^2(1-m)/(2m^3)<.06\).
There are no affine stable points in the interval, so the signs
cannot meet. By the first test the projection is locally invertible,
hence has constant finite multiplicity on each sign. Near 1 that
multiplicity is one by the upper theorem. This proves uniqueness
and continuation to \(A\) throughout the two rows.

The second test makes \(c\), and therefore \(\mathcal J\), regular
on each of these graphs. Both local preparation degrees are one.
The oriented derivative of [the direction test](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
is negative near \(A\) and cannot vanish along either graph.
On each sign \(\mathcal J\) starts at zero and increases strictly
as \(t\) decreases. At \(t=1/2\) it is greater than 1 by §4.
This proves existence, uniqueness and simplicity on the full
specified range of directions.

## 6. Arithmetic and replay

The [generator](middle_flow.py) checks the digest of the [existing
face solver](verify_tail_faces.cpp), reuses its interval primitives,
scalar recurrences, Taylor arithmetic and changes of basis, and appends
[the five-variable tests](middle_flow.cpp). The external domain test
uses the very same functions with a different initial covering. No
sampled orbit, approximate root or stored list of passing cells is
an input to the proof.

* At \(x_*=1/4\) or \(1/8\) compute the regular Taylor series from
  [the axis recurrences](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis), with
  scale 1 and **unscaled** \(Y=G_{xx}, W=G_{xxx}/G\). The starting
  values are \(G_x(0)=P_i-2g(1-g)\) and
  \(Y(0)=D_0-2(1-g)(P_i-g)\). The four tail inequalities apply
  unchanged with submultiplicative weight
  \(|f|+2^{-14}(|f_X|+|f_t|+|f_m|)\).
  All three derivative tails cost \(2^{14}\) times the norm tail.
  Use [the extraction formulas](ADS_EXTERIOR.md) with the factor
  \(\ell\) already included in \(Y,W\). In particular if
  \(q=\sqrt{2Q}\), set
  \(R=Q_x/(2q), v=qG_x/(2G), B_*=QY/(2G), C_*=QqW/4\).
  Then
  \[
     L=2-2G+2B_*+4Rv-2v^2,\quad
     H=[2(C_*+(4R-v)B_*)-2(L-1)v]/L,\quad p=3v+H.
  \]
* For each state coordinate the center evaluation and first derivative
  intervals give a mean value enclosure. Use their midpoint columns
  as a basis, adding two coordinate columns before verified inversion.
  For the second test, let \(\sigma=tV/(XB)\). Replace the first
  column by the midpoint of \(f_X+\sigma f_t\), and replace the
  second input displacement by \(\Delta t-\sigma\Delta X\).
  Its radius is at most \(r_t+|\sigma|r_X\). Enclose the variation
  with the full radius of \(f_X+\sigma f_t\), and include the radii
  times the respective input widths in the state error.
* The degree 13 time step uses [the moving-frame
  proof](TAIL_FACES.md) with a fifth coordinate. For (2) the
  extra linear terms are \(-J/4,J/2\) and the new products are
  \(-Jp,-JH\). Both the coefficient recurrence and the positive
  majorants for the two tails include them. If the tangent direction
  loses its positive normalization the code can still prove exclusion
  by the state alone. It then disables every tangent test.
* To restrict a coordinate of \(y=y_0+\sum b_jw_j\), isolate each
  \(w_j\) with nonnegligible coefficient using the **original** radii
  of all other \(w_k\). Intersect each resulting interval with its
  original interval. After re-centering, the interval inverse of the
  basis transfers the translation error to the new radii. The
  tangent enclosure stays unchanged. A split in these coordinates
  must pass for both children. The counters for flow tests include
  failed attempts on subsequently subdivided boxes.
* We use [the binary64 assumptions and rounding margins](TAIL_FACES.md#7-replay-and-rounding)
  with assertions enabled. The absolute sums in a degree 13 step
  now have at most nine convolution types, each with at most 13
  products per coefficient. There are still fewer than 100
  successive rounding operations per path in a signed coefficient
  and fewer than 4096 in the positive tail majorants. The \(2^{-40}\)
  and \(2^{-38}\) margins suffice. For logarithms use twice the
  odd series through degree 19 at \((x-1)/(x+1)\) of magnitude at
  most \(1/4\), with remainder below \(2^{-43}\). For exponentials
  on the same radius use degree 12 with remainder below \(2^{-53}\).
  Non-dyadic cone thresholds are tightened by \(10^{-7}\) before
  testing. The squared comparisons require \(|\delta p_{\rm can}|>
  10^{-50}\), so underflow cannot decide a close comparison.
  Failure to bound a tail, loss of invertibility or reaching a
  subdivision limit never certifies a box.

Run from this folder with Python 3 and Clang. The radial and earlier
upper-end symbolic checks require SymPy. The main driver compiles
inside a temporary directory. It checks the positive cones first,
then all seven exterior boxes and the two volume grids.

~~~sh
python3 -B verify_upper_discriminant.py
python3 -B mid_radial.py
python3 -B small_direction.py
python3 -B middle_flow.py --jobs 8
~~~

Use `--exterior` to replay only the cone and exterior checks, or
`--source /tmp/pc3461-middle.cpp` with a fresh file name to inspect
the generated source. See [the additional negative-end checks](MID_CONE.md)
and [the axis transfer](D_TRANSFER.md) for the independent tests at \(D\).

The [replay summary](middle_replay.txt) records 4,613,096 terminal
axis boxes in the main run, plus 341,565 in the exterior test. The
main grid was executed in two batches with 832 and 60 jobs, using
the same generated C++ as the driver. In a second check, the largest
job \(15,6,0\) was split into 16 equal \(t\) intervals before starting
the subdivision. All 16 passed. The number of flow tests includes
internal nodes and repeated attempts. It is not a count of solutions.
