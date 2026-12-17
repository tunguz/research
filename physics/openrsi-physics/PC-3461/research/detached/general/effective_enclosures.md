# Validated integration for the all-angle cutoff search

The [search proof](effective_search.md) reduces the lower interval
to two tests. For the termination argument the numerical enclosures
must converge on **each fixed finite regular segment** as boxes
shrink. This note gives those details for the
[implementation](effective_enclosures.py). The model assumes
outward Arb ball arithmetic and arbitrary increases of precision,
integer range, storage and runtime. Finite resource exhaustion
never counts as a proof.

## 1. Inputs and certificates

The program covers the three closed charts of
[the compact domain](effective_search.md#1-compact-input-charts).
It uses exact rational bounds and cycles bisections through the two
jet coordinates and \(\gamma\). After \(b\) bisections on a path set
\[
 l=\lfloor b/3\rfloor,\quad q=128+l,\quad
 \text{precision}=4q+80,\qquad T=8+l .
\]
The initial axis calculation uses [the germ of degree](effective_germ.md)
\(16+l\). It tries the two coordinate variations separately, skipping
a trial if any starting radius exceeds one. Inconclusive calls are
always subdivided in an unrestricted search. The width test eventually
passes at any point of the compact domain by convergence of the germ.

Use the ten coordinates
\(v=(R_f,G,a_f,L,p_f,\delta R_f,\delta G,\delta a_f,\delta L,\delta p_f)\)
at \(x=1/64\). Each initial enclosure is enlarged by \(2^{-q}\)
on every coordinate. The actual state and the corrected state at
this one station need not have identical volume coordinates.
The correction is charged only here. Integrate the whole enclosure
in physical elapsed time using the polynomial field of
[the two tests](effective_search.md#3-soundness-of-the-two-finite-tests)
and its differential. At any certified time before a failed step the
state test or the cone test may close the box. We never impose a
constraint on every point of the enclosure.

For the cone, freeze \(d=\gamma,\ z=d^2,\ m=(1+z)/3\). Write
\(a=3m/(4-2m),\ b_0=a^2/6+1/8,\ t=(2-4m)/(4-2m)\) and
\[
 w=\log(L/(2-2m)),\quad u=3\log(G/m)+w,\quad
 e=-(w+t u)/3,\qquad e_f=-((1+t)p_f-3a_f)/3 .
\]
With \(k=\sqrt2\exp(b_0u-ae)\), the [canonical variables](../../../MID_CONE.md#1-statement)
are
\[
 U=u/z,\qquad E=e/z,\qquad Z=k e_f/z,\qquad
 p=k p_f/(dz),\qquad R=k(R_f+a e_f-b_0p_f)/d .
\]
The code differentiates the last four formulas at fixed \(d\)
with \(\delta k/k=b_0\delta u-a\delta e\). It clears the positive
denominator \(z^2\) in the two angular energy tests. All strict
comparisons are whole-ball comparisons. When only the direction
of a linear variation matters, division of all five tangent entries
by a single positive constant preserves the cone and the linearized
equations.

## 2. Degree-16 Taylor step

Write the ten-dimensional field as \(f(v)=c+Av+B(v,v)\) in
maximum norm. The row sums of the absolute coefficients are at
most 1, 2 and 16, respectively. For the last bound use the sum
\(1+1+3+3=8\) in the pressure equation, doubled in its derivative.
Before a step, divide the variation by the larger of one and its
upper norm. Enclose coefficients \(v_i\) in the variable
\(\theta=\Delta t/h\), through degree \(D=16\), using
\[
             (i+1)v_{i+1}=h[f(v)]_i.
\]
Let \(b_i\) bound \(\|v_i\|_\infty\), with \(b_0\ge1\), and put
\[
 S=\sum b_i,\quad
 E_0=2 b_D+16\sum_{0\le i,j\le D,\ i+j\ge D} b_i b_j,\qquad
 r\ge 2hE_0/(D+1).
\]
For a series supported above degree \(D\), use the sum of the
coefficient maximum norms. On its closed radius-\(r\) ball the
integrated equation projected onto the missing degrees has
Lipschitz constant at most \(h(2+32(S+r))/(D+1)\). Integration
divides every retained term by at least \(D+1\).
The image of zero has norm at most \(r/2\), including the product
terms already known from the polynomial. The code requires the
Lipschitz bound strictly below \(1/2\). Thus there is a unique
tail within the ball. Evaluation at 1 adds independent error \(r\)
to each entry. This proof applies separately to every initial
condition enclosed in the step.

The trial size starts at \(2^{-4-\lfloor\log_2(1+\lfloor l/32\rfloor)\rfloor}\)
and allows four halvings. Time accounting uses integer ticks of
the smallest step. This solver can prove a leaf by itself.
No convergence assumption about repeated wrapping in Taylor
arithmetic is used for termination.

## 3. Convergent fallback

On failure restart from the original enlarged data. Use
\[
               h=2^{-5-\lfloor\log_2(l+1)\rfloor}.
\]
Keep a vector of exact dyadic centers \(c\) and an **exact dyadic
upper bound** \(r\) on the maximum absolute error. For
\(B\ge1+\|c\|_\infty\) set
\[
 F\ge1+2B+16B^2,\qquad J\ge2+32B.
\]
The code requires \(r<1/2,\ hF<1/2\). The solution on this step
then stays in the unit ball around \(c\) by a first-exit argument.
Let \(c'\) be the rounded midpoint of \(c+h f(c)\) and
\(\epsilon\) bound its rounding error by the computed ball radii.
Since \(\|v(t)-c\|\le r+hF\), integration gives
\[
           \|v(h)-c'\|\le r+hJ(r+hF)+\epsilon .
\]
Take a dyadic upper bound on this expression. Arb's internal ball
radius has fixed mantissa length. To avoid repeatedly multiplying
the previous radius by its outward rounding factor, the code
carries the *point* returned by `abs_upper()` between steps. All
right-hand scalar inputs, including the previous \(r\), are
points. Temporary interval radii enter the state tests alone.
No rounded radius from these tests is fed back into the recurrence.

Fix a finite regular segment of the limiting point of nested boxes.
On a fixed compact neighborhood of this segment, \(F,J\) are bounded,
the center and upper-bound updates use finitely many scalar operations
per step, and their additive rounding costs are \(O(2^{-(4q+80)})\).
The working exponent range is unrestricted in this model. Discrete
Gronwall gives a maximum radius through any fixed time \(T_0\)
on the segment of at most
\[
             C(T_0)\left(r_0+h+2^{-(4q+80)}/h\right).
\]
By the [germ convergence](effective_germ.md) and initial padding
\(r_0\to0\). The other two terms tend to zero too. A first possible
loss of the neighborhood or size tests is therefore impossible
on the segment for sufficiently deep boxes. To apply this to a
chart boundary, follow the limiting point whose germ is enclosed
in each closed box. The variation is unscaled in this fallback.
The temporary test radii tend to zero, the time mesh tends to zero
and the tested duration tends to infinity. Every strict witness
on a finite open time interval is eventually detected.
This proves the numerical convergence used in
[the termination argument](effective_search.md#6-termination-and-topology).

## 4. Replay and limits

From the PC-3461 directory use Python with python-flint and assertions.

~~~sh
python3 -B research/detached/general/effective_germ.py
python3 -B research/detached/general/effective_enclosures.py
python3 -B research/detached/general/effective_enclosures.py --depth 4
~~~

The default regression checks both integrators against the explicit
Riccati solution and its initial-value derivative on the homogeneous
orbit. It also tests four three-dimensional boxes in the \(g,P\)
chart, two near \(\gamma=1/2\) and two meeting \(K=0\).
Both a state exclusion and a cone inclusion occur at each center
in \(\gamma\). These examples test the procedure. They do not
establish existence of any matched profile in the boxes.

The depth-four command returned status 2, the expected incomplete
result. It used about 44 seconds on one worker. Here depth four
means up to four bisections in each of the three coordinates.

| Independent jets | Domain exclusions | Open leaves |
|---|---:|---:|
| \(g,P\) | 362 | 1,354 |
| \(g,D\) | 279 | 3,796 |
| \(P,D\) | 256 | 3,840 |
| Total | 897 | 8,990 |

The coarse run closed no leaves by evolution. Counts include
different cell sizes and overlapping chart boundaries. They
are not a fraction of volume or a count of actual solutions.
The unrestricted `--complete` mode has no depth cap. Its cost
can be prohibitive. An open leaf gives **no** upper bound on the
depth required to resolve its descendants. In particular
\(q=132\) at the deepest trial gives no global order bound.
No full-domain completion is claimed.
