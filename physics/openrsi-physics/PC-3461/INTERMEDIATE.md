# The intermediate band below half volume

Fix \(447/1024\le m\le449/1024\) and
\(K=8m^3(1-m)^2(1-2m)\). Work on the limiting stable section
with the axes ordered. A shot here is a nonconstant regular
half-line tending to the upper equilibrium. Use the coordinates
of [the upper-volume count](MIDDLE_FLOW.md)
\[
 L_0=2-2m,\quad J_0=2-4m,\quad
 t=\frac{g^2P_i}{m^3L_0},\quad X=\sqrt{mL_0/P_i},\quad
 V=-\log t,\quad c=\frac{\log(\widehat g/g)}V .
\]
Here \(g=G(0)\) at the regular axis of unit inward slope.
The affine axis \(\widehat g\) has the same volume and angular
constant. The two signs of \(c\) label the two sides of the affine
curve. The double end \(D\) has
\(t_D=(1-2m)^2(1-m)/(2m^3)\).

**Computer-assisted results.** The statements range over the whole
stable section, including any components disjoint from the known arc.

* Every shot satisfies \(t>51/1024\).
* At each \(1/16\le t<1\) there is exactly one shot of each sign.
  Both the volume and direction projections are regular there.
* For every prescribed signed \(c\) in either
  \(0<|c|\le1/600{,}000\) or \(|c|\ge23/128\), there is exactly
  one shot. It is simple at fixed \(c\).

In particular a positive local order for the projected discriminant
requires **all** of
\[
 \begin{gathered}
  51/1024<t<1/16,\qquad 1/600{,}000<|c|<23/128,\\
  5/8\le X\le5/2,\qquad |G_{xx}(0)|>10^{-5}.
 \end{gathered}                                               \tag{1a}
\]
Inside this region the volume is further restricted by
\[
      10c^4-\frac1{1024}<t-t_D<16c^4+\frac1{1024}.             \tag{1b}
\]
For example, at \(|c|=0.1\) the possible excess \(t-t_D\)
is between \(0.0000234375\) and \(0.0025765625\). The error
allowance is absolute, so the estimate does not establish
quartic asymptotics as \(c\) tends to zero.

These bounds first reduced the problem to (1a)–(1b).
The [subsequent direction proof](TUBE.md) excludes every stationary
point in that region. It uses the bounds on \(t,c,X\) for all
stable shots below \(1/16\), including any hypothetical separate
component. Together the results give one simple shot per signed
direction and connectivity at all sufficiently high orders on
the stated band. These arguments are outside Lean.

## 1. Direction without a singular denominator

Write \(k=\widehat g/m\), \(v=L_0t\), \(z=k^3\). The affine equation is
\[
       F(k)=4(1-mk)(v-k^3)-L_0J_0 k^3/t=0 .                 \tag{2}
\]
Indeed the axis jets are \(g=mX\sqrt t,\ P_i=mL_0/X^2,\)
\(D_i=K/(2gP_i)\), and the affine equation is
\(2(1-g)(P_i-g)=D_i\) at fixed \(g^2P_i\).
For \(1/32\le t\le1/2\), \(F(0)>0>F(1)\), and
\[
 F'(k)=-4mv-4k^2(3-4mk)-3L_0J_0 k^2/t<0 .
\]
The solution has \(z<v\). Differentiating (2) with respect to
\(\log t\) gives
\[
 \frac{d\log k}{d\log t}
 =\frac{2v-z}{3v+mk(v-z)/(1-mk)}.
\]
Since \(\log X=\log k+(c-1/2)\log t\), the tangent to the
fixed-direction curve in the axis plane is
\[
 (\delta X,\delta t)=(\sigma,1),\qquad
 \sigma=\frac Xt\left(\frac{2v-z}{3v+mk(v-z)/(1-mk)}
                 -\frac12+c\right).                         \tag{3}
\]
This test is regular even at \(\sigma=0\). The other test uses
\((1,0)\) at fixed volume. Both hold \(m\) fixed.

The [axis checker](gap.cpp) brackets the root for an entire box
with two bisections. It moves the lower bound up only at a
strictly positive interval lower endpoint for \(F\), and moves
the upper bound down only at a nonpositive upper endpoint.
The unused bracket endpoint in each pass is a search variable.
There are 22 iterations in each pass, so every midpoint is an
exact dyadic. For logarithms it takes at most six square roots,
then uses the [bounded odd series](MIDDLE_FLOW.md#6-arithmetic-and-replay)
and rescales by the corresponding power of two.

## 2. A regular initial series in proper distance

Use (2) in [the five-variable flow](MIDDLE_FLOW.md#2-what-is-propagated),
whose state is \((R,p,L,H,J)\), and \(T=\sqrt2 s\). The [initial
series](gap_axis.cpp) avoids first extracting derivatives through
ratios of small quantities at a cut. Set
\[
 u=T^2,\quad R=1/T+Tr,\quad p=Tq,\quad H=Ta,\quad
 Z_a=(q^2+qa+a^2)/3 .
\]
Substitution gives the triangular coefficient equations
\[
\begin{aligned}
 2u r_u&=1/2-(L+J)/4+q-3r+u(rq-r^2-Z_a/2),\\
 2q_u&=rq-Z_a,\qquad 2L_u=La,\\
 2u a_u&=1-L+J/2-2a-ura,\qquad 2J_u=-J(q+a).
\end{aligned}                                                   \tag{4}
\]
The regular axis is analytic in \(u\) since \(Q=x+O(x^2)\)
and \(x_T=\sqrt{Q/2}\) give \(x=u/8+O(u^2)\) by inversion
in \(\sqrt x\). The initial values are
\[
 L_i=\frac{L_0}{X^3\sqrt t},\quad J_i=\frac{J_0X^3}{\sqrt t},\quad
 q_i=\frac{6g+L_i+J_i-4}4,\quad a_i=\frac{1-L_i+J_i/2}2,
 \quad r_i=\frac{3g-1}6 .
\]
These follow from the constraint and the regular coefficients in
(4). With \(w=\delta X/X\) and \(s_0=\delta t/(2t)\),
the variations of \(g,L_i,J_i\) are respectively
\(g(w+s_0), L_i(-3w-s_0), J_i(3w-s_0)\).

For a cut \(T_*\) weight coefficient \(n\) by \(f^n\), \(f=T_*^2\).
Compute coefficients through \(N=13\). Majorize both values and
variations by pairs of absolute sums, with pair multiplication
\((x,d)(y,e)=(xy,xe+dy)\). Let \(\mathcal B\) be the quadratic
terms of (4) with coefficients replaced by absolute values, in
bilinear form, omitting the factor \(u\). Let \(A\) sum the known
coefficients and \(B\) sum their majorized products of total index
at least \(N\). For a proposed tail \(E\), put
\[
 W=B+\mathcal B(A,E)+\mathcal B(E,A)+\mathcal B(E,E).
\]
Require \(E\) to dominate the following array componentwise, in
the indicated order, for both members of the pair.
\[
 \begin{aligned}
 b_j&=fW_j/(2N+2) &&(j=q,L,J),\\
 b_a&=(fW_a+b_L+b_J/2)/(2N+4),\\
 b_r&=(fW_r+b_q+(b_L+b_J)/4)/(2N+5).
 \end{aligned}
\]
Indeed a coefficient of index \(n>N\) uses products of index
\(n-1\), then the displayed same-index linear terms. Induction on
the partial tail sums proves convergence and the error bound.
The enclosure therefore includes the regular solution and its
first variation at the cut.

## 3. Keeping the parameter dependence through the flow

Use four coordinates \(\zeta\) for displacements of \(X,t,m,\sigma\).
For the second test in §1, at fixed volume, the fourth width is zero.
For (3) let the slope range independently over its computed enclosure.
The mean value theorem on this rectangle bounds the jets and their
variations. In particular the partial derivative of the variation
with respect to \(\sigma\) is the \(X\)-partial of the original jet.
There is no derivative of a slope field in the variational equation.

The [coefficient arithmetic](gap_flow.cpp) retains these four columns
through every step. For state and variation the representation is
\[
       Y=C+A\zeta+B e,\qquad \delta Y=D+H_1\zeta+B f_1 .
\]
Here \(B\) is a common moving basis for two independent error boxes.
At an intermediate scalar coefficient \(i\), add local residual
radii \(r_i,d_i\). Write \(Y_i^*,D_i^*\) for the full deviations
from the two centers \(x_i,y_i\) and \(\omega_i\) for the state
deviation with the four parameter terms omitted. For a product of
coefficients \(i,j\) keep the constant and parameter-linear terms
of both expressions and propagate the homogeneous frame with
\(x_i B_j+x_j B_i\). The new residuals are bounded by
\[
\begin{aligned}
 r&=|x_i|r_j+|x_j|r_i+Y_i^*Y_j^*,\\
 d&=|x_i|d_j+|x_j|d_i+|y_i|\omega_j+|y_j|\omega_i+
                          D_i^*Y_j^*+Y_i^*D_j^* .
\end{aligned}
\]
These follow by expansion and the product rule. In particular
the state error multiplied by the center of the variation is
charged to the variation residual. Parameter-linear parts of
this product are kept with their signs.

The degree-13 interior recurrence and tail test use the same
[field and majorant](MIDDLE_FLOW.md#6-arithmetic-and-replay) as
the upper-volume calculation. At each [frame change](gap_frame.cpp)
enclose the inverse of the proposed basis by interval elimination.
Apply it to the propagated columns and the residual box for each
of the two errors. The four parameter columns stay in the original
coordinates. The numerical choice of basis only affects efficiency.

Apply the [stable-state inequalities](MIDDLE_FLOW.md#3-excluding-states-that-cannot-be-stable)
and the [positive cone tests](MID_CONE.md) to the resulting enclosures.
When restricting \(p\), isolate each of the nine scalar coordinates
using the original bounds of the other eight. Recenter both state
and variation for shifts of \(\zeta\). Shifts in \(e\) affect only
the state center. The interval inverse encloses the errors from
both translations. This intersects the enclosure with a necessary
condition at a stable point. No derivative inequality is inferred
by differentiating that condition.

## 4. Closing the initial-data cover

The [volume floor](FLOOR.md) gives \(t>51/1024>3/64\).
Since \(P_i\le16/3,\ g<1\), this implies \(1/4<X<13\).
For \(3/64\le t\le1/8\), the [exterior check](gap_exterior.py)
uses the six-dimensional polynomial flow of the floor proof
to exclude all stable shots outside \(5/8\le X\le5/2\).
For \(3/64\le t\le1/16\) it also proves \(|c|<3/16\).

Here are the additional tests. Set \(r=t^{3/16}\).
At a trial axis \(g'=sg\) of the same volume one has
\(P_i'=P_i/s^2,\ D_i'=sD_i\). The sign of
\(2(1-g')(P_i'-g')-D_i'\) on \(0<g'<1\) is positive below
the affine root, zero at it and negative above. This follows
from strict decrease while \(P_i'\ge g'\), and negativity
thereafter. Thus \(c\ge3/16\) implies \(\widehat g\ge g/r\)
and requires
\[
      r-g\ge0,\qquad 2(r-g)(P_i r^3-g)-D_i r\ge0 .
\]
Similarly \(c\le-3/16\) implies \(\widehat g\le gr\) and requires
\[
                 2(1-gr)(P_i-gr^3)-D_i r^3\le0 .
\]
The checker may set aside a box inside the retained \(X\)-interval
only if both signs are ruled out or the box begins at \(t\ge1/16\).
It covers the closed rectangles with \(X\)-mesh \(1/4\) and
\(t\)-mesh \(1/256\). The row ending at \(1/16\) applies the sign
tests up to and including that face. There are 1,020 initial boxes.

**Refinement near \(D\).** On the remaining box
\(5/8\le X\le5/2,\ 51/1024\le t\le1/16\) apply three further covers.
Each uses 30 initial \(X\)-intervals of length \(1/16\) and 13
initial \(t\)-intervals of length \(1/1024\). The full angular
band is retained. Put \(\Delta=t-t_D\). The affine equation (2)
gives a direct interval for \(c\) in every test.

1. The [first cover](gap_strip.py) uses the polynomial flow of
   the floor proof. It sets a box aside if its intervals imply
   both \(|c|<23/128\) and \(\Delta>5c^4-1/512\).
   All other boxes must be excluded or subdivided. Thus both
   inequalities hold on every stable shot in the box.
2. The [upper test](gap_bounds.py) uses the proper-distance flow
   in §§2–3. A box is set aside if \(\Delta<1/1024\) or
   \(\Delta-16c^4<1/1024\).
3. The [lower test](gap_bounds.py) in the same flow sets a box
   aside if it violates either necessary bound from step 1 or
   satisfies \(\Delta-10c^4>-1/1024\).

The last two covers disable every cone success. Their remaining
leaves have to contradict a necessary condition for stability
at a finite cut. The two implications prove (1b) without assuming
any monotonic dependence on \(m\) or \(c\).

**Main grid.** The [main driver](gap.py) uses the following cover. Every
tile starts with the entire angular interval. Adjacent closed \(t\)-tiles
have endpoints \(j/512,(j+1)/512\).

| Range of \(j\) | Initial \(X\)-intervals | Tests |
|---|---|---|
| 32–47 | \([5/8,1],[1,3]\) | Both on a common subdivision |
| 48–63 | \([7/16,1],[1,3]\) | Both on a common subdivision |
| 64–255 | \([1/4,1],[1,3],[3,13]\) | Independent covers |

The first two rows overlap the exterior exclusion. On each common
subdivision test the fixed-\(c\) direction first. If that test
excludes stability on the box, neither variation is needed.
Otherwise it has passed a cone test and the fixed-volume test
must also pass or exclude the box. Subdivision always returns
to the initial data. Splits check exact dyadic displacement.
The solver fails on exhausted work or depth limits. The independent
covers test the two directions separately over identical initial
domains.

## 5. From the tests to counts

On every compact subinterval of \(1/16\le t<1\) the stable set
is compact by [the endpoint theorem](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
Indeed \(A\) is at \(t=1\), while \(t_D<.06<1/16\) by substitution
at the lower endpoint of the \(m\)-interval and monotonicity.
There is no affine stable shot between them. The test at fixed
volume makes the projection to \(t\) a local diffeomorphism.
Thus the count on each sign is locally constant, including at
the lower endpoint by restriction. It is one by [the count
above half volume](MIDDLE_FLOW.md). Every shot in this range
lies on the arc continuing to \(A\).

Along each of these graphs the test at fixed \(c\) gives a
nonvanishing derivative of \(c\) with respect to \(t\).
The function \(|c|\) tends to infinity at \(A\), and its value
at \(1/16\) is less than \(23/128\). Section 4 excludes further
solutions of the specified large directions below \(1/16\).
This proves their full count and simplicity.

For the other end use the [small-mode exclusion](SMALL_MODE.md).
At \(t\le1/2\) the condition \(|G_{xx}(0)|\le10^{-5}\) forces
\(|g-(1-2m)|<4\cdot10^{-5}\), where [the enlarged derivative
test](D_ENLARGED.md) applies. The same mode estimate shows
\(|G_{xx}(0)|<6|c|\) for \(0<|c|\le2\cdot10^{-6}\).
Consequently \(0<|c|\le1/600{,}000\) is covered. The local
graph at \(D\) and properness over compact intervals of nonzero
directions give the count there. A nonzero fixed-direction derivative
excludes a positive projected order wherever it has been verified. A separate
component cannot cross either range where the entire fiber
has been accounted for by the known arc.

## 6. Arithmetic and verification

The generated C++ uses the interval primitives and [rounding
assumptions of the face proof](TAIL_FACES.md#7-replay-and-rounding).
Use IEEE binary64, round-to-nearest, correctly rounded square
root, gradual underflow, assertions enabled and the strict flags
in [the compiler driver](middle_flow.py). The accumulators in §3
apply \(2^{-39}\) to the absolute majorants of the signed terms
before widening. The absolute product majorant for a variation
is \(M_i N_j+N_i M_j\) where \(M_i=|x_i|+Y_i^*\) and
\(N_i=|y_i|+D_i^*\). This includes all four parameter columns
weighted by their widths and the five frame columns weighted by
the corresponding radii. The four-term linear variation update
and at most 14 products of each type in degree 13 have fewer
than 128 rounding operations along a signed path including
the coefficient factors. Even a factor of two for the errors
in the absolute sums leaves the accumulated relative allowance
below \(2^{-39}\). The positive tail convolutions have fewer than
4096 operations per path before widening by \(1+2^{-38}\).
The additive allowance is \(2^{-900}\).

For clarity on the underflow allowance, in an interior step
the error weights are at most \(.15,10^4\) by the step gates.
The original parameter widths only shrink. On the main tiles
\(t\in[1/16,1/2],\ X\in[1/4,13]\), the slope interval can
also be bounded very crudely. Both root bounds are in \([0,1]\)
before outward inflation. In the denominator of (3) use
\(3v+mk(v-z)/(1-mk)\), with the root bracket from (2).
Indeed, for \(v_-=\min v\) on the tile, \(v_-\ge .07\)
and \(\max v<1.04v_-\). At every scalar bisection trial
\(a^3\ge1.1v_-\) the interval for \(F(a)\) is strictly negative
by (2). The upper pass ends within \(2^{-22}\) of its last
positive-upper-endpoint trial or its initial left endpoint.
Hence the computed cube enclosure has magnitude below \(1.11v_-\).
It follows that \(mk\) has magnitude below .39, and the denominator
of (3) has lower endpoint above \(1.5v_-\), even bounding
\(|v-z|\) by \(2.16v_-\).

Both logarithms have magnitude below 40 after at most six doublings
of the series with argument of magnitude at most \(1/4\).
For the denominator \(\log t\), four square roots suffice.
The initial relative radius is at most \(1/64\), and each square
root multiplies it by at most .51 plus \(10^{-13}\) additive
roundoff. At the series evaluation the resulting center is at
most .958 and radius below .009, so the atanh argument has
center at most \(-.021\) and radius below .007. The terms
beyond the constant in the even factor have magnitude below
\((1/4)^2/(3(1-1/16))<.023\). Thus the denominator interval
stays at distance above .01 from zero. These bounds give
\(|\sigma|<10^7\) including its radius, well inside the
\(10^{20}\) weight budget in the
[additive error estimate](TAIL_FACES.md#7-replay-and-rounding).

### Replay

Use the earlier [upper-volume proof and cone checks](MIDDLE_FLOW.md#6-arithmetic-and-replay)
and the [bridge estimates](D_BRIDGE.md) as prerequisites.
For the new checks run these commands in the problem directory with
Python assertions enabled. The Python drivers use temporary build
directories. The two sides of the final volume test can also be
run separately with `--side upper` and `--side lower`.

~~~sh
python3 -B floor.py --jobs 4
python3 -B floor_ext.py --jobs 4
python3 -B d_enlarged.py
build=$(mktemp -d)
for unit in small_mode d_enlarged d_enlarged_axis mid_cone
do
  clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math -pthread "$unit.cpp" -o "$build/$unit" || exit 1
  "$build/$unit" || exit 1
done
python3 -B gap_exterior.py --jobs 8
python3 -B gap_strip.py --jobs 8
python3 -B gap_bounds.py --jobs 8
python3 -B gap.py --jobs 8
~~~

For source inspection use `python3 -B gap.py --source FILE` with
a fresh file name. The [replay summary](gap_replay.txt) records
the checks and the batch assembly. The main transversality cover
used 1,216 starting tiles and 5,779,562 terminal boxes. Different
tests can cover the same initial data. These numbers measure
verification work. The counts of solutions follow from §5.
