# Independent positive launch transfer

[The verifier](audit_transfer_launch.py) reconstructs both initial directions
from the four pinned integer profiles. It checks the refined launch against
all four arrays of 4,096 allowances. The ordinary first jump uses the older
linear direction and is checked with the other chart jumps. The two
directions agree at \(u=0\) and differ at the end of the cut.

## Launch polynomial

Write \(z=2y-1\), \(x_i=(i-4)/4\), \(s=(1+x)/2\), and
\(u=(24\cdot151000000/10^{13})s\). The reference faces are
\(1\) and \(w_*+uW(N_1)+u^2W(N_2)\), where
\(W(N)=2N+(1+z)\partial_zN\). For each source mode the verifier expands
\(T'_j=jU_{j-1}\) in cosines and uses \(2zT_k=T_{k+1}+T_{|k-1|}\).
In \(U_{j-1}\) the modes \(j-1,j-3,\dots\) have weight two except for
weight one at zero. This computes \(W\) by exact integer additions and
multiplications before division by the specified profile denominator.

At the first cut, alternating integer sums over time powers evaluate
the incoming faces at \(t=-1\). Divide by \(2^{104}\) and subtract the
refined reference. Each radial coefficient of this mismatch \(p(x,z)\)
has phase degree at most eight. For each such coefficient the verifier
interpolates \(8(p(x_i)-p(-1))/i\) at \(i=1,\ldots,8\) by exact divided
differences and checks all eight values after conversion to powers. Thus
\(p=p(-1)+s q\) by agreement at nine distinct nodes. The constant charge
is bounded by the sum of absolute Chebyshev coefficients of \(p(-1)\).
For the slope charge, write \(q=q_0(z)+\sum_{k=1}^7 x^k q_k(z)\). All
terms with \(k>0\) are paid by their coefficient masses since both
variables have absolute value at most one. The \(q_0\) bound below is
local to each closed radial bin.

## Exact radial estimate

For \(q_0=\sum_j c_jT_j\) put \(J_m=\sum_j |c_j|j^m\).
The expansion of \(T'_j\) has mass \(j^2\), so differentiating again
bounds \(\|T''_j\|_\infty\) by \(j^4\). On \(|z|\le r<1\), the equation
\((1-z^2)T''_j=zT'_j-j^2T_j\), obtained by differentiating
\(T_j(\cos\theta)=\cos(j\theta)\), gives the additional bound
\(2j^2/(1-r^2)\).

For endpoints \(a=2k/n-1\), \(b=2(k+1)/n-1\), set \(r=\max(|a|,|b|)\).
Subtracting the linear interpolant of \(q_0\) gives error at most
\((b-a)^2 \sup|q_0''|/8\) by the two-point interpolation remainder
(or twice applying Rolle's theorem). Hence the whole interval satisfies

\[
 |q_0|\le \max(|q_0(a)|,|q_0(b)|)+
 \min\!\left\{\frac{J_4}{2n^2},\frac{J_2}{n^2(1-r^2)}\right\}.
\]

Omit the second option at \(r=1\). The verifier expands the Chebyshev
series as a single integer polynomial divided by a positive denominator.
Horner evaluation at the dyadic endpoints is exact. Starting with
\(n=4096\), a bin is accepted only if this bound plus the higher phase
mass fits its own allowance. Otherwise bisect and require both closed
children to fit the same allowance. A failed endpoint or exhausted depth
terminates verification with an error.

| Field | Relative constant slack, rounded down in units of \(10^{-18}\) | Slope ratio upper bound | Accepted intervals | Finest \(n\) |
|---|---:|---:|---:|---:|
| L | 208 | 0.999975873279833 | 4,118 | 131,072 |
| M | 275 | 0.999593132567036 | 4,164 | 65,536 |

## Inputs and replay

Run from the repository root.

~~~sh
.venv/bin/python -B -S output/verification/reduced/audit_transfer_launch.py
.venv/bin/python -B -m pytest -q tests/test_reduced_audit_transfer_launch.py
~~~

The standard-library verifier decodes [the snapshot](audit_transfer_data/scaled.bin.gz)
by exact binary64 bit arithmetic. It contains the positive transport's four
launch rows (constant L, constant M, slope L, slope M), then three rows of
four early scalar allowances (residual constant and slope, jump constant
and slope). The first two internal jump charges occur on slabs 1 and 2.
On slab 0 the jump costs are zero and both allowances are \(2^{-1074}\).
The same digest as the positive transport binding covers the four launch
rows as little-endian binary64 bytes and the three early rows as canonical
JSON lists of dyadic fraction strings. It fixes the right-hand sides of
the inequalities. No mathematical accuracy claim about the routine that
chose these allowances is needed.

To check the snapshot byte for byte against the actual driver, the
[optional exporter](audit_transfer_export.py) needs NumPy and FLINT.
Passing `--write` also saves the snapshot after digest validation.

~~~sh
.venv/bin/python -B output/verification/reduced/audit_transfer_export.py
~~~
