# Third node and final cap at small angular constant

Use the [central-flux orientation](reversal.md#flux-selected-axis), unit
initial slope and order three. For \(0<K\le 1/2048\) the
[forward calculation](right43_forward.txt) tests the closed squares
\[
            0\le 128g\le 1,\qquad j\le 128q\le j+1,\qquad j=86,87,88 .
\]
Its conclusion is the [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
on every non-affine match there. A box touching \(g=0\) covers arbitrarily
small positive \(g\). All matching arguments require \(K>0\).

## The angular variation

Set \(dx/ds=\sqrt Q\), \(W=G_{xxx}/G\) and
\[
 Y=(G,A,b,U,V)=(G,\sqrt QG_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W),\qquad
 f=Y_s=(A,U-bA/2,B,-bU+GV,-10U+3bV/2)
\]
with \(B=2+b^2/2-6G\). At either unit-slope axis write \(g=G(0)\),
\(p=P(0)\), \(D=K/(2gp)\), \(w=p+D\), \(q=D/w\). Use the variation
\[
  \chi\colon (\delta g,\delta p,\delta D)=(-g,2p,-D)/16,\qquad
  (\delta g,\delta q,\delta w)=(-g,-3q(1-q),(2-3q)w)/16 .
\]
It preserves \(K=2gpD\) and \(g^2p\).

Suppose the angular differential vanishes at a match. By the
[two-cap rank argument](../positive_orders/positive_end.md#the-same-infinitesimal-field-from-both-ends)
the variation from the left is regular to first order at the right end,
fixes its slope and induces a nonzero multiple of \(\chi_R\). This
argument uses the local regular cap germs, independently of the
intervening number of nodes. Consequently derivatives at a moving
node must be proportional, and the variation at fixed \(Q\) remains
bounded at the right axis. We use both consequences.

Write \(\lambda=G_{xx}(0)\), \(u=U/\lambda\), \(v=-V/\lambda\).
On these three squares \(q>2/3\) forces
\(\lambda=D-2(1-g)(p-g)\ge (3q-2)w>0\).
In the following tests the [quadrant count](middle.md#counting-the-zeros)
has reached seven whenever a final segment is required. For
\(\lambda>0\) the final segment has \(U,V>0\). By
[reversal at odd order](lowhigh.md#signs-at-the-returning-axis) both
axes have negative inward \(W\) in this case.

## A test throughout the final cap

The [terminal form](right43_cone.hpp) extends the
[fixed-slope test](../zero_slope_cone.md) to earlier cuts. Require
\[
 \lambda>0,\quad b\ge9/4,\quad B>0,\quad G>.60,\quad
             0<A<.21,\qquad 0<U<.20 .
\]
On a match \(G_x\) increases to the axis. Thus \(G\) increases,
and \(B\) stays positive since at a zero \(B_s=-6A<0\) whereas
\(b\) must tend to infinity. By the
[second guard](lowhigh.md#a-weighted-test-with-no-lower-cutoff-in-k),
\[
  0<j_*=V/U<J(b)=
  \begin{cases}
    12b/(4+b^2)&b\le\sqrt8,\\
    \sqrt8&b\ge\sqrt8.
  \end{cases}
\]
Indeed \(j_*\to0\) at the axis, \(J\) is nonincreasing, and the
equation \(j_{*,s}=-10+5bj_*/2-Gj_*^2\) gives strictly positive
derivative at contact using \(G<\min(1,(4+b^2)/12)\). This yields
\(J<3,\ GJ<b\), so \(U_s<0,\ V<.60\). The upper bound on \(A\)
persists by \(A_s=U-bA/2\).

Take \(y=-\log Q,\ t=1/b,\ \ell=\log\sqrt Q\). Define
\[
 Z=\delta Y+2(\delta\ell)f/b,\qquad M(t)=C_0+(5t-1)C_1 .
\]
The variations on the right side of the first formula are taken at
fixed elapsed \(s\). Then \(Z\) is the variation at fixed \(y\), and
\(Z_y=DZ\) for [the Jacobian](../zero_slope_cone.md#3-comparing-at-fixed-q)
\(D=\partial_Y(f/b)\). The integer matrices in the header satisfy
\[
 D^\top M+MD+5[-t/2+(6G-2)t^3]C_1-\tfrac25 M\succ0 .             \tag{1}
\]
Thus a sample with \(Z^\top M Z>0\) contradicts angular criticality.
Indeed \(e^{-2y/5}Z^\top M Z\) is then increasing. At the axis
\(y\to\infty\) and a bounded \(Z\) would force this expression to
tend to zero. Boundedness follows directly by varying the regular
germ with \(Q\) fixed. The only possible divergent term is
\(\delta\kappa/\sqrt Q\) in \(\delta b\), which vanishes because
the opposite slope \(\kappa\) is fixed.

An [opposite-sign form](right43_flip.hpp) also satisfies (1) with
its own matrices. Here \(\lambda<0,\ b\ge2,\ G<.41,\ - .82<A<0\)
and \(-.82<U<0\) on entry to the final segment. Both \(G_x\) and
\(G_{xx}\) stay negative, so \(G\) decreases and \(B>0\) persists.
At \(j_*=13/5\), \(j_{*,s}\ge-10+5(13/5)-.41(13/5)^2>0\).
Backward comparison yields \(0<j_*<13/5\), so \(Gj_*<b\),
\(|U|\) decreases and \(-2.132<V<0\). The lower bound on \(A\)
persists by \(2|U|/b<.82\). This auxiliary variant is independent
of the three squares above.

**Exact verification.** The [checker](right43.py) reads the two
pairs of integer matrices. For the first form it divides
\([0,4/9]\) at \(1/5,3/10,7/20,3/8\). On a panel with lower
endpoint \(a\), take \(G\) between \(.60\) and
\(\min(1,(4+a^{-2})/12)\), using one as the upper bound when
\(a=0\). For the second form replace the final endpoint by
\(1/2\) and use \(0\le G\le .41\). In each case use the closed
state bounds just proved. The matrix on the left of (1) is affine
in each of \(G,A,U,V\) separately and cubic in \(t\). At every
state vertex the checker recovers the four Bernstein coefficients
on the panel by exact interpolation. Positive definiteness of the
\(5\cdot 16\cdot4=320\) rational coefficient matrices for each
form implies (1) by convexity.

## A sharper scalar bound

On the final segment, for either sign, assume
\(b\ge9/4,\ B>0,\ 9G<1+b^2\). Use the
[energy barrier](orient_energy.md) with \(z=0\). It preserves
\(9G\le1+b^2\) and gives
\[
  h=bV/U\longrightarrow 10/3,\qquad
  h_s/b=3h-10+h(2-(6+h)G)/b^2.
\]
At \(h=c=177/32\), substitute \(G\le(1+b^2)/9\) for \(b^2\le8\)
and \(G\le1\) otherwise. Both lower bounds attain their minimum at
\(b^2=8\), giving \(h_s/b\ge3c-10-c(4+c)/8=31/8192>0\).
Thus \(h<c\) by backward comparison. The [implementation](right43_sharp.hpp)
evaluates \(rv-cu\), \(r=-b\), retaining the common affine columns.

## Opposite variations at the third node

Let \(*\) denote the third zero of \(V\) from the left. It is the
first from the right. Reversal negates \(A,b,V\) and preserves
\(G,U\). For comparison always express \(A_*,b_*\) in the left
orientation. Impose
\[
 .43<G_*<.76,\quad .5<b_*<1.426,\quad A_*<0,\quad U_*<-.009.   \tag{2}
\]
The [reverse sweep](right43.cpp) and [record](right43.txt) prove
that, with both inward signs negative, \(0<K\le1/1024\) and right
warp \(69/128\le g_R\le104/128\), every match satisfying (2) has
\(\delta_R b_*<0,\ \delta_R\ell_*<0\). Thus a left variation with
\(\delta_L b_*>0,\ \delta_L\ell_*<0\) rules out angular criticality.
The additive constant in \(\ell\) from the slope normalization has
zero variation by the rank argument.

**Reverse exclusions.** The right calculation uses the
[ordinary jet and energy bounds](../positive_orders/README.md)
and the required positive inward \(\lambda\). There is no flux choice
at that end. In local inward variables \(r=Q_x/\sqrt Q\), every
propagated sample up to the node test must have \(v>0\), with gaps
less than \(.8\). The [zero spacing](middle.md#counting-the-zeros)
places these samples before the first node. The value \(r\le-3\)
prevents a later \(r=b_*>0\) by \(r_s<4-r^2/2\).

Here \(G_{xxx}<0\) up to the node, and (2) requires the right inward
\(G_x\) to be positive at the node. A sample with \(G_{xx}\le0\)
therefore requires \(G_x>0\) at that sample and thereafter. A sample
with \(G_x\ge0\) also implies \(G\) increases up to the node by
concavity of \(G_x\). Either observation excludes \(G>.76\) at the
sample. At an enclosed first node the solver excludes failure of
(2) or obtains both strict signs. Indefinite outcomes trigger subdivision.

**Locating the node.** The [common routine](right43_node.hpp)
starts at \(U,V<0\) in the local orientation. On the left, index
five and \(u<0,v>0\) force the actual quadrant to be five, since
no later quadrant has these signs. In either direction the routine
uses at most 48 steps of length \(1/256\) on the physical state,
its variation and \(\delta\ell\). Each step encloses the full
trajectory by a strict interval Picard inclusion. It advances the
endpoint with the linear Taylor polynomial and interval second
derivative. Every tube containing zero in its \(V\) component must
have \(U<0\), so each possible crossing is upward and simple. A
strict positive final \(V\) brackets that crossing. At the node the
time shift is \(\eta=\delta V/(10U)\), since \(V_s=-10U\). The
routine takes the hull of the candidate tubes with corrections
\(\delta r+r_s\eta\) and \(\delta\ell+r\eta/2\). The corrected
\(\delta r\) is negated on the left to produce \(\delta b_*\).

### Bounding the opposite warp from a left sample

The [left implementation](right43_gate.hpp) completes the comparison
at a later sample in the final quadrant with \(A,U>0,\ G>.34,\ b\ge9/4\).
Suppose for some \(0<\rho<1/2\)
\[
 B>\rho b^2,\qquad \rho(1-2\rho)b^3>6A,\qquad
                     \rho(1-2\rho)b^4>12U .
\]
Then at this sample
\[
     G+A/b < g_R \le G+\frac{A+U/(3\rho b)}{(\rho+1/2)b}.         \tag{3}
\]
For the lower bound \(Q_{xx}=6G-2>0\) on the rest of the segment,
so the remaining length in \(x\) exceeds \(\sqrt Q/b\), and \(G_x\)
increases. For the upper bound, the same ratio comparison used for
the terminal form shows that \(b\) increases and \(U\) decreases.
Thus \(A\le\max(A_0,2U_0/b_0)\), with subscript zero denoting the
sample. At a first contact \(B=\rho b^2\) we would have
\((B-\rho b^2)_s=\rho(1-2\rho)b^3-6A>0\), which proves persistence.

In fact \(GJ(b)/b\le1-\rho\). Up to \(\sqrt8\) use
\(12G\le4+(1-2\rho)b^2\) and \(2b^2\ge4+b^2\). From \(\sqrt8\)
to \(\sqrt{8/(1-2\rho)}\) the bound
\(\sqrt8(4/b+(1-2\rho)b)/12\) is convex in \(b\), with endpoint
values \(1-4\rho/3,\sqrt{1-2\rho}\). Beyond that interval use
\(G\le1\). Hence \(U_s\le-\rho bU\) and
\((U/b^2)_s\le-3\rho U/b\).

Write \(z=\sqrt Q\). Since \((z/b)_s\le-(\rho+1/2)z\), the
remaining \(x\)-length from any point is at most \(z/((\rho+1/2)b)\).
Integrate \((A/z)_s=U/z\), multiply by \(z\) and integrate again.
Changing the order in the nonnegative double integral gives
\[
 g_R-G_0 \le \frac{1}{\rho+1/2}
   \left(\frac{A_0}{b_0}+\int_{s_0}^{s_R}U/b\,ds\right)
 \le \frac{A_0/b_0+U_0/(3\rho b_0^2)}{\rho+1/2}.
\]
This proves (3). The calculation tests \(\rho=i/64\) for \(1\le i\le31\).

## Computation and replay

The reverse sweep uses the \(128\)-grid in \(g_R,q_R\), with
all \(0\le q_R\le1\) and the [usual 56 intervals](../positive_orders/README.md#3-interval-cover-and-arithmetic)
in \(w_R\). The forward solver uses the same intervals in the tilted
coordinate and the flux-selected [strip bounds](flux.md#order-three-bounds-for-the-entire-lower-band).
Both solvers use the degree-22 initial series with log scale
and the interval arithmetic of the [order-two comparison](../order_two/axis.md#replay).
Subdivision retains both endpoints. In the left solver each split
also requires radius at least \(2^{-45}\), keeping dyadic centers
and endpoints exact even at the depth limit.

Each forward line gives mode, column, subdivisions on each side,
step numerator, two splitting weights, angular endpoints and the
[ordinary 13 counters](middle.md#positive-sign-on-the-adjoining-band).
The paired mode uses the third-node comparison alongside the
[high-\(q\) tests](lowhigh.md). Sharp adds the scalar bound and
cone also adds (1). The reverse record gives the same 13 counters
after PASS and appends the count of successful moving-node tests.

| Calculation | Panels | Terminal boxes | Strict tests | Sampled states | Maximum depth |
|---|---:|---:|---:|---:|---:|
| First node from the right | 35 | 2,934,155 | 1,919,245 | 220,666,220 | 15 |
| Three full squares from the left | 96 | 2,097,002 | 723,375 | 428,663,406 | 32 |

Interval integration generated every panel. Fresh builds reproduced
all counters on right panel 69 and on the first strip of each of
the three left squares. This second run was a sample. The right
strict tests count node signs, and the left strict tests count
angular regularity tests. Neither number counts solutions.

From the project root, the default invocation verifies exact matrix
inequalities, scalar constants, subdivision coverage and counters.
The counters summarize interval runs. Repeating the interval
calculations requires the replay option.

~~~sh
python3 -B research/detached/order_three/right43.py
python3 -B research/detached/order_three/right43.py --demo
python3 -B research/detached/order_three/right43.py --replay sample --jobs 2
python3 -B research/detached/order_three/right43.py --replay all --jobs 6
~~~

The demonstrations toggle one additional test on each of two
dyadic boxes meeting the \(g=0\) face. In column 87 the third-node
comparison settles a box left open by the other paired-mode tests.
In column 88 the fixed-\(Q\) form settles a box in 111 sampled
states that remained open after 138 samples without it. These are
computer-assisted mathematical results, with no Lean replay here.
