# Testing the single derivative at a change of selected endpoint

At each of orders **0, 2, 4, 6 and 8**, with \(K=3/125\), there
exists a non-affine match at which \(g_L |W_L|=g_R |W_R|\) in the
unit inward coordinates. The [single derivative](equal_switch.md)
has the required strict sign **in both presentations** there. The
ties are transverse along the fixed-\(K\) curves. The argument proves
a neighborhood of each example and makes no uniqueness claim beyond
the local boxes.

## Interval proof

Use the two [regular halves](equal_switch.md#4-an-interval-test-at-a-switch-of-order-four)
on \([-1,1]\), parametrized by \((g_i,u_i,k_i,e_i)\) in common
volume, with \(u_i=G'_i\) inward and \(e_i=W_i\) inward in *that*
scale. Here \(e_L<0<e_R\). The six equations at the midpoint are
unchanged. For the last two equations prescribe
\[
 B=g_L k_L^3 e_L+g_R k_R^3 e_R=0,\qquad K_L=3/125.
\]
The cubed slopes convert the modes into unit-slope coordinates, so
\(B\) is the right score minus the left score. All five solutions have
\(k_L>k_R\). These ties differ from equal-slope matches.

[The verifier](curvature_search.py) checks positivity, counts the
mode nodes on each half and encloses the eight equations and Jacobian
using Arb. It uses the [Taylor tail proof](../../../ODD_PEAKS.md)
with the same weighted derivative norm. The weight on each derivative
can be any positive number because the Taylor product estimate in
that norm is submultiplicative. Higher orders use a smaller weight
and shorter steps near the midpoint. For the tabulated centers
\(x\), radius \(r\) in max norm, residual \(f\), interval Jacobian
\(J\) and approximate inverse \(C\), each check gives
\[
 \|C f(x)\|_\infty/r+\|1-C J\|_\infty < 1.1\cdot 10^{-6}.
\]
Thus there is a unique zero in each box with invertible Jacobian.
The coordinates \(B,T=\log K\) are regular on the local matching
surface. At fixed \(K\) both signs of \(B\) occur.

For \(U_i=\log(g_i^2p_i)\) and \(h_i=-\tfrac12\log p_i\),
the two tangent solves give \(U_{L,B}<0<U_{R,B}\). Put
\[
 a_i=h_{i,B}/U_{i,B},\qquad b_i=h_{i,T}-a_i U_{i,T}.
\]
As in the [midpoint two-form calculation](variation.md), let
\(\Omega=2\sqrt3 k_R\partial_{h_L}\tau_R
=2\sqrt3 k_L\partial_{h_R}\tau_L\). For jets at end \(i\),
the response starts at the opposite end \(j\) and has
\[
 \dot I_L=-\Omega(a_i+2b_i+1/2)/k_j,\qquad
 \dot I_J=-\Omega b_i/k_j.
\]
Indeed the differential of the cap angle annihilates the graph
\(dh_i=a_i\,dU_i+b_i\,dT\), and its multiplier is given by
\(\Omega\). The test is
\(\mathcal D_i=D_i(\dot I_L-\dot I_J)+2(1-g_i)p_i\dot I_J\)
with \(D_i=K/(2g_i p_i)\). Both presentations satisfy
\(0<\dot I_J/\dot I_L<1\) and \(e_j\mathcal D_i<0\).

The verified error in each displayed response is below \(0.001\).

| Order | Half steps | Degree | Weight | Radius | Left jets | Right jets |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 19 | 92 | \(2^{-16}\) | \(10^{-22}\) | −1.093 | 1.403 |
| 2 | 19 | 92 | \(2^{-16}\) | \(10^{-22}\) | −24.890 | 36.234 |
| 4 | 19 | 92 | \(2^{-16}\) | \(10^{-22}\) | −47.101 | 55.187 |
| 6 | 20 | 132 | \(2^{-32}\) | \(10^{-28}\) | −79.568 | 91.349 |
| 8 | 27 | 132 | \(2^{-42}\) | \(10^{-32}\) | −247.657 | 255.584 |

## Independent numerical search

This separate exploratory calculation holds \((p,D)\) fixed and varies
\(g\), allowing \(K=2gpD\) to change. A crossing in this direction
does not prescribe the sign of the derivative being tested. The
[driver](curvature_search.cpp) searches a linear and geometric grid
with additional points near \(g=1\), the limiting affine family
\(p=(1+g)^2/4,D=(1-g)^3/2\), and the known
[unselected reversal](reversal.md). It brackets increases **and**
decreases in nodal rank. For a jump of several ranks, it tries one
root per intervening order. Close opposite crossings can be missed.

At each polished match the code differentiates the divided terminal
phase \(F\) directly in raw \((g,p,D)\), recording
\[
 R=\frac{F_p+2(1-g) F_D}{|F_g|+|F_p|+|F_D|},\qquad
 A=\frac{g_L|S_L|-g_R|S_R|}{g_L|S_L|+g_R|S_R|}.
\]
The numerator of \(R\) varies \(G'\) at fixed \(G,G''\). Positive
\(R\) is the expected orientation for this phase. The jets are
selected when \(A\ge0\). Each shot uses two-double arithmetic at
degrees 28 and 26 with different steps and end cuts. Diagnostics
require phase residuals and relative conserved-quantity error below
\(10^{-7}\), agreement to that tolerance in the returned data,
including normalized derivatives, and correct relative end signs.

The 1,249 lines gave 365,929 rank probes and 12,254 indicated crossings
at orders 4–16. Of these 1,458 failed polishing and 2,367 failed
the additional diagnostics. Among **8,429 retained presentations**,
6,236 passed the tighter \(10^{-9}\) tolerance.

| End tested | Presentations | Negative derivatives | Smallest \(R\) |
|---|---:|---:|---:|
| Selected | 3,744 | 0 | 0.48558 |
| Other | 4,685 | 12 | −1.00284 |

The 12 reversals were all downward crossings near the order-eight
control. The selected samples reached \(K\simeq 2\cdot10^{-20}\)
and \(g\simeq0.99999895\). The closest selected score comparison
had \(A\simeq0.00291\). Sampling cannot exclude a reversal between
lines, inside a missed bracket or among the rejected probes.

From the repository root, run the interval proof and the numerical
search separately. The proof uses python-flint with assertions enabled.
The scan uses NumPy and clang++.

```sh
python3 research/detached/general/curvature_search.py --certify
python3 research/detached/general/curvature_search.py --jobs 8
```

Neither calculation is formalized in Lean.
