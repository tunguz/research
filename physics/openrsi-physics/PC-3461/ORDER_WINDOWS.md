# Explicit intervals of feasible orders

Use the negative-Λ normalization of [the transition diagram](TRANSITION_DIAGRAM.md).
Let \(K_j=K_{\rm hom}((1-b_j)/3)\), where
\[
 b_j=\frac{10}{3(j+3)(j+4)-8},\qquad
 K_{\rm hom}(m)=8m^3(1-m)^2(1-2m).
\]
Write \(M_j\) for the supremum of \(K\) on non-affine profiles of
order \(j\). We give an upper bound valid at **every** integer
\(n\ge54\), using only the two explicit phase inequalities. There
is no unspecified onset index in this result.

## Twenty-three exact order lists

Define rational quantities
\[
 C_n=0.54915(n+1)+\frac{5.642}{3.14159},\qquad
 \widehat b_n=\frac1{C_n^2+0.009},\qquad
 U_n=K_{\rm hom}((1-\widehat b_n)/3).
\]
For \(54\le n\le76\) we have
\[
 \boxed{\quad
 K_n\le M_n\le\max_{0\le i\le n} M_i<U_n<K_{n+1}.\quad}
\]
Thus for each of these 23 values of \(n\), throughout the entire
nonempty interval \([U_n,K_{n+1})\), the exact list of feasible
non-affine orders is \(n+1,n+2,\ldots\). For example, the first
interval starts with order 55 and the last with order 77.

Every listed order occurs with **both signs** and two ordered
affine resonances. In particular \(M_{54}<M_{55}<\cdots<M_{77}\).
The upper bounds \(U_n\) are exclusion thresholds. No bifurcation
at a threshold \(U_n\) is asserted.

## A finite bound for every higher order

For every \(n\ge54\), we have
\[
                   \max_{0\le i\le n} M_i<U_n.                 \tag{1}
\]
For a positive integer \(q\), the inequality \(U_n<K_{n+q}\)
holds throughout each indicated range.

| \(q\) | Inclusive range of \(n\) |
|---:|---|
| 1 | 54–76 |
| 2 | 54–466 |
| 3 | 54–850 |
| 4 | 54–1234 |
| 5 | 54–1618 |

Outside the table take any integer \(q\) satisfying
\[
 q>\sqrt{\tfrac{10}{3}(C_n^2+0.884)}-n-\tfrac72.               \tag{2}
\]
On \([U_n,K_{n+q})\) every order through \(n\) is excluded.
All orders starting at \(n+q\) occur with both signs. Only the
\(q-1\) intervening orders can require further investigation.
These statements leave possible extra components within an order
unconstrained. The [asymptotic theorem](HIGH_ORDERS.md) is stronger
at sufficiently large orders, but its onset index is unknown.

## Proof

Since \(C_n\) is increasing, \(\widehat b_n\) decreases, starting
at \(\widehat b_{54}<0.0009767\). This places \(U_n\) above
the lower cutoff \(k=0.043895589\) for the phase inequality of [the explicit strip](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).
Suppose a regular profile with resonances allowed has order
\(i\le n\) and \(K\ge U_n\). Put \(\ell=\int_{-1}^1 dx/\sqrt Q\).
By the upper bound in that strip,
\[
       \ell < 0.54915\pi(i+1)+5.642 <\pi C_n.
\]
On the other hand the [lower bound](PHASE_LOWER.md) with
\(b=\widehat b_n\) gives
\[
 \left(\frac\pi\ell\right)^2
 \le b(1+b^2\log(1+4/b)) < b(1+0.009 b)<1/C_n^2.
\]
Here \(b\log(1+4/b)\) is increasing, by
\(\log(1+x)>x/(1+x)\) for \(x>0\). At \(b=0.001\) it is less
than \(0.009\) since \(e^9>4001\). The last strict inequality
follows from \(1/b=C_n^2+0.009\). This contradicts the upper
length estimate. If the supremum equaled \(U_n\), a sequence at
a fixed one of the finitely many orders would converge along a
subsequence to a profile of that order with resonances allowed,
by [positive-level compactness](COMPACTNESS.md). This proves (1).

On the lower homogeneous branch \(K_{\rm hom}\) is strictly
increasing. Thus \(U_n<K_{n+q}\) is equivalent to
\(\widehat b_n>b_{n+q}\), which after completing the square is
exactly (2). In each row of the table
\[
        [3(n+q+3)(n+q+4)-8]/10 - C_n^2 - 0.009
\]
is a concave quadratic in \(n\), positive at both endpoints
by the [rational checks](verify_order_windows.py). This proves
the full ranges. Finally \(K_j\le M_j\) and both signs occur
at every \(0<K<K_j\) by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Since \(K_j\) is strictly increasing in \(j\), the lower and
upper lists follow. The analytic estimates and interval arguments
remain outside Lean.
