# One physical return by two signed integral estimates

[Simplex calculation](verify.py) · [Second calculation](audit.py) ·
[Controls](test_time.py) · [Primary receipt](certificate.json)

## 1. Domain and inputs

Take the normalized characteristic solution on the prescribed
generator and the true RT wave \(f\) at its rising zero. Write
\(e=\|w_{\rm in}-f\|_{C^k}\), using the maximum of the sup norms
of derivatives through order \(k=1,2\) on \([0,1]\). Impose
\(w_{\rm in}(0)=0\). The estimates below concern one turn on the
core. They use the [direct local existence and continuation
argument](../algebra/proof.md) for these norms.
They require neither spectral isolation nor a nonlinear retention
neighborhood.

Fix the initial mean of the primitive error \(u=h-h_*\) at zero once.
Let \(X\) denote the column
\[
 (U,V,W,D,D_2)=(\|u\|_2,\|u\|_\infty,\|w-w_*\|_\infty,
   \|\partial_y(w-w_*)\|_\infty,\|\partial_y^2(w-w_*)\|_\infty).
\]
For \(k=1\) delete the fifth coordinate everywhere. Since
\(|w_{\rm in}(y)-f(y)|\le ey\), integrate to obtain
\(|u(y)-u(z)|\le e|y^2-z^2|/2\). The maximum over \(y\)
of the integral in \(z\) is at an endpoint by convexity in \(y^2\)
and is \(e/3\). Half the integral of the squared difference over the
unit square gives \(U^2\le e^2/45\). Therefore
\[
 X(0)\le e(1/\sqrt{45},1/3,1,1,1).
\]

Use the [coefficient identities](../algebra/proof.md) and the fresh radial
bounds on the connected interval before a possible first contact with
\(W=.002\). A row of the phase table has upper bounds in the order
\[
 (c,k,\lambda,v,w_U,w_V,d_U,d_W,A_b,P_0,t_U,t_W,t_D,\ell).
\]
Here \(k\) denotes the bound for \(b_y\), and \(P_0\) bounds
\(|w_{*,y}(s,0)|\). The last entry bounds
\((1-b)/(1-y)\), so \(1-\max\ell\) is an inward-speed floor.
The comparison matrix is
\[
 A=\begin{pmatrix}
 \lambda&0&0&0&0\\
 v&k&0&0&0\\
 w_U&w_V&2k-1&0&0\\
 d_U&0&d_W&3k-2&0\\
 t_U&0&t_W&t_D&4k-3
 \end{pmatrix}.
\]
Each coordinate satisfies the integrated scalar comparison with
diagonal \(A_{ii}\) and nonnegative lower-row forcing
\(\sum_{j<i} A_{ij}X_j\). In particular, integrating along every
backward characteristic and then taking a supremum retains the sign
of a negative diagonal bound. The stationary cone endpoint is included.
This form does not require classical differentiability of a supremum.
Inducting over the rows gives
\(X(s+t)\le \exp(tA)X(s)\) for nonnegative elapsed time in the slab.

## 2. Covering physical time

The optical phase indexes the *reference* wave at fixed physical time.
The perturbation is evaluated at this same physical time, even when
its optical labels differ. Thus only the reference clock enters this
partition. Let \(n_t\) be the phase count. Use the
[axis calculation](../axis/proof.md)
for \(c_{\min}>0\), \(\phi\in[a,b]\) and
\(2\pi/n_t\in[h,j]\). The verifier checks that \(i=\lfloor a/j\rfloor
=\lfloor b/h\rfloor\). The optical widths from the rising phase to
the opposite phase consist of

* \([(i+1)h-b,(i+1)j-a]\) in row \(i\),
* \(n_t-1\) widths \([h,j]\) in the following rows modulo \(n_t\),
* \([a-ij,b-ih]\) again in row \(i\).

Every width is nonnegative. The last two visits to a given phase a
period apart use scalar reversal. Simultaneously reversing the wave
and its derivatives preserves the absolute estimates and the
symmetric error ball. This statement imposes no periodicity on the
perturbed solution. Multiplying each width by the corresponding
physical clock bounds, intersecting the lower bound with \(c_{\min}\),
gives durations \([l_k,u_k]\). Their sum must enclose the supplied
period interval.

To extend past \(T\) by \(\delta=.0001\) or \(.08\), repeat the
same optical order. For a row preceded by elapsed time in \([L,U]\),
its contribution to the extension lies between
\[
 \min(l_k,(\delta-U)_+),\qquad \min(u_k,(\delta-L)_+).
\]
This follows from monotonicity of the minimum separately in each
argument. Stop when even the lower cumulative duration has reached
\(\delta\). Rows that could start after the requested endpoint have
zero guaranteed duration. This avoids applying damping to omitted
physical time.

## 3. Signed triangular propagation

For a visited duration in \([l,u]\), scale time to \([0,1]\).
Form \(B\) by multiplying every nonnegative entry of \(A\) by \(u\)
and every negative entry by \(l\). Round all entries upwards. For
each admissible actual duration \(d\), the matrix \(B\) dominates
\(dA\) entrywise. Both matrices have nonnegative off-diagonals.
Adding the same sufficiently large scalar multiple of the identity
to both and using the positive exponential series proves
\(e^{tB}\ge e^{tdA}\) entrywise for \(0\le t\le1\).
In a strip cut short by an unknown stopping time, \(d\) is its
scheduled duration and only a prefix of this estimate is used.

Put \(b_i=B_{ii}\). The code checks \(|b_i|\le1\) and \(3u\le1\).
The solution for a nonnegative entering column \(x\) is a finite
sum over directed paths \(i_0<\cdots<i_m\). For the contribution
to row \(i_m\) use
\[
 x_{i_0}\left(\prod_{r=1}^m B_{i_r i_{r-1}}\right)t^m
  \int_{\sum_{r<m}\theta_r\le1,\ \theta_r\ge0}
    e^{t\sum_{r=0}^m b_{i_r}\theta_r}\,
      d\theta_0\cdots d\theta_{m-1},
 \qquad \theta_m=1-\sum_{r<m}\theta_r .
\]
Iterating scalar variation of constants proves the formula. The
\(\theta_r\) are the successive waiting times divided by \(t\).
The ordered integration variables give Jacobian \(t^m\).
At zero the expression is defined by continuity.

Convexity of the exponential bounds the integrand by
\(\sum_r\theta_r e^{tb_{i_r}}\). The simplex has volume \(1/m!\)
and the \(m+1\) coordinates have equal integrals. For \(m\ge1\),
every \(t^m e^{tb_i}\) is increasing on \([0,1]\), since
\(m+tb_i\ge0\). Hence the entire contribution, even at intermediate
times, is at most
\[
 x_{i_0}\left(\prod_{r=1}^m B_{i_r i_{r-1}}\right)
       \frac{\sum_{r=0}^m e^{b_{i_r}}}{(m+1)!}.
\]
For the zero-edge path use \(x_i e^{b_i}\) at the endpoint and
\(x_i\max(1,e^{b_i})\) for the peak. This distinction is essential
when a diagonal is negative. The code passes the endpoint to the
next slab and saves a separate peak over the current slab.

All entries are integer multiples of \(2^{-160}\). Each matrix
entry, path product, final division and initial component rounds up.
The square root uses an integer square root plus one. At \(0\le z\le1\)
the positive Taylor sum through degree 32 is a lower bound for
\(e^z\). Adding another copy of the last term covers the entire tail,
since all subsequent ratios are at most \(1/33\). Evaluate the upper
sum by upward Horner steps. For a negative argument, take an upward
reciprocal of the downward sum for its opposite. No machine elementary
function is used.

## 4. Independent check by a shifted series

[The audit](audit.py) recomputes the schedule from the two input
files. For extensions it forms the prefix sums directly and checks
every clipped duration against the plan. It uses its own propagator,
without importing the primary code, and starts each step from its
own earlier endpoint.

Use the same signs for the duration selection at precision 224 bits.
With \(z\) the upward-rounded \(3u\), set \(H=B+zI\).
Check \(0\le z\le1\) and \(H\ge0\) entrywise. For the entering
vector \(x\) compute
\[
 v_0=x,\qquad v_j=\lceil Hv_{j-1}/j\rceil_{224},\quad 1\le j\le24.
\]
Construct a nonnegative \(p\ge v_{24}\) with \(2Hp\le25p\),
and verify both inequalities. For row \(i\) use the maximum of
\(v_{24,i}\) and the upward-rounded value of
\(2\sum_{j<i}H_{ij}p_j/(25-2H_{ii})\). This works even when
rounding tiny coordinates to one lattice unit would spoil a direct
componentwise ratio test. Induction bounds the term of order
\(24+r\) by \(2^{-r}p\), for \(r\ge1\). Therefore the endpoint
is bounded by \(e^{-z}(\sum_{j=0}^{24}v_j+p)\).

For \(i>j\), the entry \((e^{tB})_{ij}\) is nondecreasing on
\([0,1]\). In its shifted series every term has the form
\(c e^{-zt}t^m\) with \(c\ge0,\ m\ge1\). For the diagonal,
\((e^{tB})_{ii}=e^{tb_i}\). Thus adding
\(x_i\max(0,1-e^{b_i})\) to the endpoint estimate encloses the
peak. Damping factors are bounded by consecutive alternating
polynomials of orders 27 and 28, with outward Horner intervals.
Every one of the resulting endpoint and peak coordinates must fit
in the corresponding primary trace. This second computation shares
the differential inequalities and clock data.

## 5. Closing the turn

All gains are computed per unit \(e\). Multiply the long peak by
the requested radius and check \(W<.002\). The bounds on \(D\)
and on \(D_2\) when requested are finite. At a putative earlier
end the same comparisons apply on all closed prefixes. Strictness
excludes a first guard contact, and bounded \(C^k\) norms allow
continuation. The \(C^1\) argument never uses a fifth-row premise.

At the axis \(2n_s=b(0)w_y(0)-w(0)\). Since \(b(0)\le1\) and
\(|\Delta b(0)|\le A_b U\), the derivative error is at most
\[
 \tfrac12(D+W+A_b P_0 U).
\]
Take the maximum of this expression from the peak of each visited
slab with its own coefficients. Subtract it from the axis proof's
common slope magnitude on the two end windows. Subtract \(W/2\)
from the interior and endpoint velocity margins using \(2n(s,0)=w(s,0)\).
The checks give positive departure slope, positive interior values,
negative arrival slope, and opposite signs at \(T\pm.08\).
The prescribed initial zero and continuity therefore give exactly
one positive-time zero through \(T+.08\), and it is simple and falling.

For timing, let \(m_*>0\) bound the magnitude of the *background*
slope from below on \([T-.0001,T+.0001]\). With the short comparison
wave bound \(W_*\), set \(d=W_*/(2m_*)\). The verifier checks
\(d<.0001\). Integrating the background derivative gives
\(n_*(T-d,0)\ge m_*d\) and \(n_*(T+d,0)\le-m_*d\). Subtracting or
adding \(W_*/2\) gives the required weak signs for the perturbed
wave. By uniqueness \(|s_{\rm turn}-T|\le d\). This last estimate
uses the background derivative alone, while uniqueness still uses
the perturbed slope bound.

## 6. Checked targets and additional radii

The verifier compares rational endpoints with every numerical target
of [the explicit core lemma](../../../paper/four_stage_review/graph.tex)
and the five rows of [the earlier table](../../retention-independent/return.md).

| Input radius | Turn-time upper | Slope lower | Wave upper | First derivative upper | Second derivative upper for \(C^2\) |
|---:|---:|---:|---:|---:|---:|
| \(2\,10^{-27}\) | \(1.93\,10^{-22}\) | 15.599 | \(9.89\,10^{-21}\) | \(1.47\,10^{-18}\) | \(1.36\,10^{-16}\) |
| \(3.5\,10^{-11}\) | \(3.38\,10^{-6}\) | 15.586 | .000173 | .02556 | 2.366 |
| \(10^{-10}\) | \(9.66\,10^{-6}\) | 15.562 | .000495 | .07301 | 6.758 |
| \(3\,10^{-10}\) | \(2.91\,10^{-5}\) | 15.488 | .001483 | .2191 | 20.273 |
| \(4\,10^{-10}\) | .000038768 | 15.451 | .001977 | .2921 | 27.030 |

The inward speed must exceed .06324. The \(3\,10^{-10}\) row
requires the primitive \(L^2\) error below \(1.103\,10^{-5}\),
the slope-field error below .25 and the curvature error below 25.
The first two radii also test the historical numerical conclusions of
[Theorems 1 and 6](../../../paper/choptuik_first_return_and_codim1_stability.tex),
including the actual time brackets, endpoint values, slope and norm
bounds. For the cone use \(a=q_0/\rho\),
\(\epsilon_{\rm cone}=T/(2\pi\nu)-1\) and \(q_0=e^T\rho^2\).
The program tests the stated enclosures for \(T,\rho,a,\epsilon_{\rm cone}\)
and the three gates \(q_0\sqrt{\rho}<.40,\ q_0\rho<.24,\ q_0\rho^2<.09\).
All comparisons use the input intervals before display rounding.

For additional radii write \(G_j\) for the long peak of coordinate
\(j\) per unit \(e\). Take the greatest multiple of \(10^{-13}\)
strictly below each of
\[
 \frac{.002}{G_W},
 \qquad \min\left\{\frac{.002}{G_W},\frac{.25}{G_D},
                    \frac{25}{G_{D_2}},\frac{.00005}{G_U}\right\}.
\]
The certificate entries **single** and **box** must each pass the
full guard, sign, timing and slope tests, with slope exceeding 15
and radius exceeding \(4\,10^{-10}\). The latter must additionally
meet the historical four-component box, transversality and timing
requirements. These are sufficient radii. The cutoff by a strict
rational comparison carries no assertion of optimality.

## Replay

From the repository root, after the independent slab and axis builds,
set the shell variables **slabs** and **axis** to their respective
JSON file paths.

~~~sh
set -e
p=.venv/bin/python
d=review/return-reconstruction/time
w=$(mktemp -d)
"$p" -E -B -S "$d/verify.py" --axis "$axis" --slabs "$slabs" --out "$w/solution"
"$p" -E -B -S "$d/audit.py" --axis "$axis" --slabs "$slabs" --proof "$w/solution"
"$p" -E -B -S "$d/test_time.py" -v
~~~

**plan.json** stores the phase index followed by lower and upper
duration fractions. **trace.json** stores each index, the five
endpoint values and then the five peak values. The units are
\(2^{-160}\). **certificate.json** contains scalar gains and exact
fraction strings for the final enclosures. Its hash links bind the
two inputs, the schedule, the primary trace and its source. The
audit is run separately. The 11 tests check the scalar formulas,
damping and arbitrary prefix maxima, nilpotent and opposing-sign
examples, 90 synthetic matrices, phase and extension coverage, the
first four rows' independence of the fifth and several failure cases.
All time computations use the Python standard library only.
