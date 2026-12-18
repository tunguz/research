# Four finite intervals approaching the vertices

This extends the [offset calculation](tilt_offset.md) in the direction
of each of the four vertex ends. With \(s=t\) near zero and \(s=1/t\)
near infinity, **the derivative with respect to \(s\) is strictly
negative** on all four closed intervals below. Here \(m\) is the
unknown radial jet. The triple is in the order \((g,P_0,D_0)\).

| Index | Curve | Triple divided by \(m\) | \(s\) | Certified interval for \(s\) | Leaves |
|---|---|---|---|---|---|
| 0 | B | \((1,0,s)\) | \(t\) | \([2^{-22},2^{-10}]\) | 384 |
| 1 | C\(_+\) | \((0,1,2s)\) | \(t\) | \([2^{-22},2^{-10}]\) | 384 |
| 2 | B | \((s,0,1)\) | \(1/t\) | \([2^{-22},2^{-8}]\) | 448 |
| 3 | C\(_-\) | \((0,s/2,1)\) | \(1/t\) | \([2^{-22},2^{-6}]\) | 512 |

Thus the derivative with respect to the original \(t\) is negative
on rows 0 and 1 and positive on rows 2 and 3. On these finite
intervals no limit at a vertex is used.

The [replay](ends_passage.py) takes 32 closed cells per dyadic interval.
All 1,728 cells passed without subdivision. Use Python with assertions
enabled and a C++17 compiler from the problem directory.

~~~sh
python3 -B research/detached/general/ends_passage.py --jobs 4
~~~

## 1. Computing the small variable at the first cut

For a regular shot at fixed positive \(s\), use \(G,Q\) on the volume
interval \(0<x\le x_*=1/8\) and write \(P_{\rm w}\) for the metric
function. Near the vertex the expression for \(L=P_{\rm w}/G\)
from the energy involves cancellation even in its radial derivative.
Instead set
\[
  GP_{\rm w}=A x^k\phi(x/x_*),\qquad \phi(0)=1,\qquad
  (k,A)=\begin{cases}
        (1,2gD_0)&{\rm B},\\
        (2,P_0 D_0/2)&{\rm C}.
  \end{cases}
\]
Indeed \(P_{\rm w}'(0)=2D_0\) on B, while \(G'(0)=P_0\) and
\(L(0)=D_0/(2P_0)\) on C. Use the [axis series](tilt_cap.md)
with \(q=Q/x=\sum q_j z^j,\ z=x/x_*\). The flux equation
\(Q(\log GP_{\rm w})_x=2(Q_x-x-c)/3\), with \(c=-1/2,-2\)
on B and C, gives
\[
 z q\,\phi_z=\left(2(Q_x-x-c)/3-kq\right)\phi,\qquad
 a_j=\frac{(2(j+1)-3k)q_j-2x_*\mathbf1_{j=1}}3\quad(j\ge1).
\]
The parenthesis has zero constant term and coefficients \(a_j\).
Compute
\[
 \phi_n=\frac1n\sum_{j=1}^n(a_j-(n-j)q_j)\phi_{n-j},\qquad
 L(x_*)=\frac{A x_*^k\phi(1)}{m^2 (G(x_*)/m)^2}.
\]
In all four cases \(A/m^2\) is exactly a constant times \(s\).

Here is the extra tail bound in [the cap routine](tilt_cap.hpp).
Let \(J\) be the last retained index for \(q\). Let \(e_q,e_r\)
bound the sums of the remaining coefficient norms for \(q,Q_x\)
as in the original routine. For \(j=1,\ldots,J\) use
\(v_j=\|q_j\|+\|a_j\|/(J+1)\), and set
\[
 v_* = e_q+\frac{2e_r+6e_q}{3(J+1)},\qquad
 \mu=v_*+\sum_{j=1}^J v_j .
\]
The code requires \(\mu<0.95\). In the recurrence at \(n>J\) the
multiplier norm is at most \(v_j\), or summably bounded by \(v_*\)
for \(j>J\). Thus the unknown sum of norms of \(\phi_n\) at \(n>J\)
is at most
\[
 \frac{v_*\sum_{i=0}^J\|\phi_i\|+
          \sum_{j=1}^J v_j\sum_{i=J+1-j}^J\|\phi_i\|}{1-\mu}.
\]
Apply the inequality first to every finite partial tail and then
pass to the limit. This works in both algebras of the original
calculation, including the radial derivative in the second one.
The bound on \(m\) is \(5/4,6,60,60\), respectively. Together with
\(0<s<0.02\) these bounds imply the same real cap positivity estimates
as in the [first cut proof](tilt_cap.md#real-cap-positivity-up-to-the-cut).

## 2. Time steps and the verified inverse

Use a fixed real scale \(0<k_i\le1\) on each early time step. This
\(k_i\) is unrelated to the axis exponent above. In the
[passage routine](ends_passage.hpp) take coordinates
\((p,R,l=L/k_i,H)\) and integrate
\[
 p'=Rp-Z,\quad R'=1/2-k_i l/4-R^2+Rp-Z/2,\quad
 l'=lH,\quad H'=1-k_i l-RH,\quad Z=(p^2+pH+H^2)/3.
\]
Time is the one in the [face equations](../../../TAIL_FACES.md).
Each step also integrates \(R-1/2\). In the component max norm the
linear part has norm at most 1 and the quadratic part has bilinear
bound \(5/2\). For the normalized time coefficients through degree
\(N=21\), set \(c_j\) equal to the largest component norm,
\(S=\sum c_j\), \(T=\sum_{i+j\ge N}c_i c_j\) over retained indices.
With time step \(h\) and \(d=h/(N+1)\), the checked tail condition is
\[
 d[c_N+2.5T+e(1+5S+2.5e)]<0.999e .
\]
The proof by partial tails is the same as for the
[original steps](tilt_offset.md#3-enclosing-the-finite-mesh).
The scale integral tail is bounded by \(d(c_N+e)\).

At a mesh point use \(l_{\rm next}=k_i l/k_{i+1}\), or transform
to the original terminal coordinates if the next scale is marked
zero. All later steps use those coordinates. These linear or affine
transformations are included in the step and its differential. The
scales are fixed across each whole complex disk. Their numerical
choice is only a conditioning aid. The [verifier](ends_passage.cpp)
checks adjacent scales agree and the terminal scale is zero.

The remaining proof, including Cauchy control of the first derivative,
uses the [same inverse and terminal test](tilt_offset.cpp) with
the parameter disk taken in \(s\). The arithmetic assumptions are
[unchanged](tilt_offset.md#5-arithmetic-and-replay). In particular
the sign includes the change of the solved radius \(m(s)\).
Uniqueness of the regular limiting cap on each ray identifies the
verified families on the overlapping ends of the closed intervals.
