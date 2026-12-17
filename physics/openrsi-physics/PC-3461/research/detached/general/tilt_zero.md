# Small angular constants for the logarithmic slope correction

Use the [modified comparison](hessian_tilt.md) on non-affine matches
of ordered axes. Take the inward slopes to be \((a,h)=(1-h,h)\),
reflect to \(r=\log(h/a)\ge0\), and put
\[
 \mathcal F=\tfrac32 F_1=\log K-\gamma\log K_{\rm aff}-\log(ah),
 \qquad \gamma=\sqrt2,\qquad N=n+1,\qquad
 d(K)=\frac{2\pi\sqrt{3M-1}}{\sqrt{25-35M}},
 \quad K=8M^3(1-M)^2(1-2M),\quad \tfrac13<M<\tfrac12 .
\]
Here \(\gamma\) is the comparison multiplier. The growth rate
denoted by that letter in the long-interval papers will be
\(\lambda=\sqrt{3M-1}\). Use unit inward jets \((g,p,D)\) at each
end with \(K=2gpD\).

**Result.** Suppose there are interior local maxima at arbitrarily
small \(K>0\), allowing all orders. Then along a subsequence
\(n\to\infty\), and the incoming left jet tends to a cap on one
of the last three rows of this table. Let \(B_i(t)\) be the four
[limiting log slope offsets](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip)
on these caps.

| Row | Vanishing jet | \(t\) | \(l\) |
|---|---|---|---:|
| A | \(D\) | \(p/g\in(0,\infty)\) | 0 |
| B | \(p\) | \(D/g\in(0,\infty)\) | 1 |
| C\(_+\) | \(g\) | \(D/(2p)\in(0,1)\) | 2 |
| C\(_-\) | \(g\) | \(D/(2p)\in(1,\infty)\) | 2 |

More precisely, \(t\to t_*\) interior to its row and
\[
 \boxed{\quad B_i'(t_*)=0,\qquad B_i''(t_*)\le0,\qquad
    K/a\to\frac{l}{16(\gamma-1)},\qquad
    a\,e^{Nd(0)}\to e^{-B_i(t_*)}.\quad}                          \tag{1}
\]
The set of candidate \(t_*\) is finite. At every nondegenerate
critical point of a B or C offset there is exactly one nearby
stationary point for every sufficiently large order in the
scaled coordinates of Section 3. A minimum of the offset gives a
saddle, a maximum gives a strict maximum. Even a degenerate local
maximum of the offset gives an actual local maximum at all large
orders.

The [completed sign proof](ends.md) now establishes strict positivity
of \(B_i''\) wherever \(B_i'=0\) on B and both C intervals.
Consequently there are no local maxima in a **common small-\(K\)
interval at every order**. There is one strict B minimum and
neither C curve has a critical point. The common interval width
is existential.
The proof uses earlier written arguments and the interval theorem
on [face transversality](../../../TAIL_FACES.md).

## 1. Two long sides

Bounded orders cannot give the sequence in the result by
[fixed-order compactness](hessian_tilt.md#1-why-this-is-still-a-test-for-detachment).
Now take \(n\to\infty,\ K\downarrow0\). The
[three regimes](../../../TAIL_ZERO.md#how-many-transitions-can-occur)
are distinguished by the limit of \(r-Nd(K)\) after taking
subsequences. The limit \(+\infty\) is already excluded by
[the vertex derivative](hessian_tilt.md#2-exclusion-at-all-three-vertices).

First consider \(r-Nd(K)\to-\infty\). Both ends are near the
affine double end. The two-sided matching coordinates are \((K,r)\)
by [the uniform inverse through zero](../../../TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation).
Write \(U_i=\log(g_i^2p_i)=2\log K+Z_i\), where
\[
    Z_i=-\log(4p_i D_i^2),\quad
    Z_d=-2\log[8M^3(1-M)],\qquad Z_d'(0)=16 .
\]
The endpoint jets \(p_i,D_i\to 1/4,1/2\) make these regular
variables, even when the initial warp tends to zero faster than
any exponential in \(N\). We use
\[
       aZ_L+hZ_R=Z_d+O(e^{-bN})                                  \tag{2}
\]
for some \(b>0\), through any fixed number of \(K,r\) derivatives
with possibly smaller \(b\).

Here are details of the uniformity. Let \(T_i\) be the two passage
times and \(E_i=e^{-\lambda T_i}\). At a real base point use fixed
angle lifts. By the [two-sided equations](../../../FIXED_K_TAIL.md#5-the-two-sided-matching-equations),
\[
  E_L E_R\asymp e^{-Nd(K)},\qquad
  a\asymp E_R/(E_L+E_R),\quad h\asymp E_L/(E_L+E_R).
\]
The normalized amplitude and time corrections in equation (17)
there stay bounded. On a fixed small box in
\(\zeta=N(K-K_{\rm base}),\ v=r-r_{\rm base}\), all derivatives
of fixed orders of the two terminal jet pairs stay bounded. Indeed
use [the differentiated two-sided construction](../../../SLOPE_SUM.md#2-why-the-error-can-be-differentiated),
taking the complex perturbation in \(K\) itself of size
\(O(1/N)\). The rates and the regular end maps are analytic through
zero by [the cap inverse](../../../TAIL_ZERO.md#regular-end-surface-near-the-double-end).
The changes in the exponents and rotating phases are bounded
since \(T_i=O(N)\). With the reference lengths and amplitude
scale frozen, the scaled matching equations thus have the same
uniform higher derivative bounds. Their limiting Jacobian in
(17) is invertible even if one exponential divided by the larger
one tends to zero. The implicit derivatives and the derivatives
of the terminal data are bounded. Only \(Z_i\), never \(\log K\),
is continued in this estimate.

For values on the positive real portion of this box it suffices that
\(Z_i-Z_d=O(E_i)\). To see this directly, use the
[conserved flux on one wing](../../../ADS_ENDPOINTS.md#1-flux-on-an-outward-segment)
at fixed \(K\). From the matched amplitude back to zero keep the
central angle fixed and solve the single divided phase equation,
using the same lift. In the bounded scaled amplitude variable the
central state and its first derivative stay bounded, the derivative
of the phase residual in length stays bounded away from zero, and
the terminal slope with central \(\sqrt Q=1\) is comparable to
\(1/E_i\). These follow from the same wing estimates, valid down
to zero amplitude. The flux at the center is bounded, so
\(\partial Z_i=O(E_i)\) in that variable. At amplitude zero the
affine end differs from the double end by \(O(E_i^2)\) in regular
jets. Indeed in unit slope \(Q=x+(3g-1)x^2+c x^3\), the stationary
value near the double root is the reciprocal squared terminal
slope, and together with \(K\) it gives regular affine coordinates.
The derivative in \(c\) of this stationary value is \(x^3\ne0\)
at the double root, and on the double-root curve \(K'(M)\ne0\)
through \(M=1/2\). This proves the value bound, uniformly for the
real perturbations above. Multiplying by the slope fractions
gives an error \(O(E_LE_R/(E_L+E_R))=O(e^{-Nd(K)/2})\).
Uniform higher derivative bounds and real differences now give
(2). For instance at each differentiation use a step equal to the
square root of the previous exponential bound on a smaller box,
one-sided toward positive \(K\) at zero. Converting back to \(K\)
only costs fixed powers of \(N\).

At fixed \(r\), the [first law](../../../ADS_VARIATION.md) gives
\[
 \ell=2+\tfrac32 K\partial_K(aZ_L+hZ_R)
     =2+24K+O(K^2)+O(K e^{-bN}),                                 \tag{3}
\]
also through fixed \(r\) derivatives. In the affine comparison put
\[
 m=(2\ell-1)/(6\ell),\quad q=(2a-1)/(2\ell),\quad
 K_{\rm aff}=(\ell-2+3a) H(\ell,a),
 \quad H=\frac{8m(m-q)(1-2m)((1-m)^2-q^2)}{3\ell}.
\]
Then \(H(2,0)=1/24\). If \(r\to\infty\), (3) gives
\[
 K_{\rm aff}=K+a/8+o(K+a),\qquad
 \partial_r K_{\rm aff}=-a/8+o(K+a).
\]
Thus \(\partial_r\mathcal F=1+\gamma a/(8K+a)+o(1)>0\).
For bounded \(r\), \(K_{\rm aff}\) stays bounded below as \(K\to0\)
and \(\partial_K\ell\) stays bounded by (2)–(3). Hence
\(K\partial_K\mathcal F=1+o(1)>0\). This excludes even
stationarity throughout the two-sided regime.

## 2. Bounded offsets

Suppose \(r-Nd(K)=O(1)\). The four rows cover the exact matches,
including the divided affine mode on A, in coordinates \(K,t\).
Along a subsequence, \(t\) stays in a compact subinterval of its
open row. This follows from [one-sided matching](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
and [the offset theorem](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip).
Write
\[
 r=Nd(K)+R_n(K,t),\qquad
 U_L=l\log K+Z_L,\quad U_R=2\log K+Z_R .
\]
The integer \(l\) in the table follows by substituting
\(K=2gpD\) in \(U_L=2\log g+\log p\) and eliminating the vanishing
jet. The regular remainders and \(R_n\) have bounded derivatives
of every fixed order in \(K,t\). Moreover on compact subintervals
for small \(K\ge0\),
\[
  Z_R=Z_d(K)+O(e^{-bN}),\qquad R_n(K,t)=B_i(t)+O(K+e^{-bN}) .      \tag{4}
\]
The first estimate holds with fixed \(K,t\) derivatives and the
second with fixed \(t\) derivatives. Indeed the exact graph solves
the one-sided equation by a uniformly nonzero radial derivative
at the limit. The bounded holomorphic extensions there give
all implicit derivative bounds since \(e^{-Nd(K)}\) is uniformly
exponentially small with derivatives. The exponential estimate
for the offset is the cited theorem's (12). For the right jets
use the same [end comparison](../../../TAIL_OFFSETS.md#1-analytic-tests-with-exponential-errors)
before integrating the slope. At the final section the difference
from the affine terminal state is \(O(e^{-bN})\) because the
passage time is comparable to \(N\). The regular end inverse
through zero sends this to the same error for \(p_R,D_R\).
The bounds and differences argument of Section 1 gives the
derivative versions of (4).

Put \(\tau=\log K\). The first law along a curve with \(t\) fixed,
using the actual slopes **at** its point of evaluation, is
\[
 \ell-2+3a=\tfrac32\{l a+K[a\,\partial_K Z_L+h\,\partial_K Z_R]\}.
\]
In particular
\[
 \ell-2+3a=\tfrac32 l a+24K+K\,O(K+e^{-bN}),\qquad
 K_{\rm aff}=K+\tfrac{l}{16}a+K\,O(K+e^{-bN})
                     +l a\,O(K+e^{-bN}).                         \tag{5}
\]
The \(O\) factors have these bounds through every fixed number
of \(\tau,t\) derivatives. In fact \(a=O(e^{-bN})\) including
fixed ordinary derivatives, the first equation uses (4), and
\(H(\ell,a)=1/24+O(K+e^{-bN})\) gives the second. The separate
factor \(K\) in the error when \(l=0\) matters.

Let \(L=l a/16\). Then
\[
 \partial_\tau\mathcal F=
 1-\gamma\frac{K}{K+L}+N Kd'(K)+o(1).                            \tag{6}
\]
Indeed \(\partial_\tau\log(ah)=(2a-1)(N K d'(K)+O(K))\).
In \(\partial_\tau\log K_{\rm aff}\), differentiating the explicit
\(L\) costs at most \(O(NK L/(K+L))=O(N L)=o(1)\). This also
bounds the contribution of that derivative in the error term.
All other errors go to zero by (5).

Since \(d'(0)=-32d(0)/3<0\), row A is impossible at a stationary
point. In either remaining case \(K/(K+L)\le 1/\gamma+o(1)\)
at stationarity, so \(K=O(a)\). This implies \(NK\to0\).
Equation (6) then gives the ratio in (1), while (4) gives the
last limit there. In particular, candidates in these charts
have \(K\asymp e^{-Nd(0)}\), with no such restriction imposed
when deriving (5).

## 3. The limiting Hessian and the one-dimensional test

On rows B and C put \(z=\log(K/a)\). On compact \((z,t)\) sets,
for sufficiently large \(n\), this really gives coordinates in
the exponentially small region. Indeed set \(u=\log K+Nd(0)\).
For bounded \(u\),
\[
 z=u+B_i(t)+O(e^{-bN}),\qquad -\log a=Nd(0)+B_i(t)+O(e^{-bN})
\]
by (4) and \(NK=O(N e^{-Nd(0)})\). These estimates have all
fixed derivatives in \(u,t\), by (4) and bounded ordinary
derivatives of the offsets. The first relation has a unique
local inverse with derivative \(1+O(e^{-bN})\) in \(z\).
Taking a sufficiently large bounded interval of \(u\) covers
the chosen compact sets in \(z,t\). All possible stationary
sequences lie in this regime by Section 2.

Consequently (5) gives, with every fixed number of derivatives,
\[
 \boxed{\quad\mathcal F-\gamma N d(0)=
         f_l(z)+\gamma B_i(t)+O(e^{-bN}),\qquad
         f_l(z)=z-\gamma\log(e^z+l/16).\quad}                     \tag{7}
\]
The unique critical point of \(f_l\) is
\(z_l=\log(l/[16(\gamma-1)])\) with
\(f_l''(z_l)=-(\gamma-1)/\gamma<0\). Thus stationarity and
nonpositive second variation give the two derivative conditions
of (1). At a nondegenerate critical point of \(B_i\), the
limiting Hessian is nonsingular. Uniform \(C^2\) convergence
yields a unique nearby stationary point with the same signature,
for instance by the contraction obtained with the inverse
limiting Hessian. If \(B_i\) has a degenerate local maximum, it
is strict since the offset is real analytic and nonconstant.
The value at \((z_l,t_*)\) of the limiting function exceeds its
maximum on the boundary of a small closed rectangle centered
there. Uniform value convergence gives an interior local maximum
of the exact objective. These profiles are non-affine by the
sign table.

## 4. Finiteness on the open rows

The [offset theorem](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip)
gives analyticity, nonconstancy and properness of the offsets.
For clarity, one can exclude derivative zeros even at arbitrarily
large absolute offsets as follows. Suppose \(B_i'(t_j)=0\) with
\(t_j\) tending to an end of a row. For each \(j\) use (4) on
a compact interval interior to the row containing \(t_j\). Take
positive \(K_j\to0\) and \(n_j\to\infty\) diagonally, so that
exact matches at \(t_j\) have \(r>0\), offsets within \(o(1)\)
of \(B_i(t_j)\), and
\[
        (\partial_{\log t}r)_K=o(1).
\]
The jets can also be chosen arbitrarily close to their limiting
values at each \(t_j\), including relative errors for both
nonvanishing jets.

At the C end \(t\to1\), the offset tends to \(-\infty\). The
two-sided bound of [the interior charts](../../../TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation)
gives bounded \((\partial_r\log t)_K\) because \(p,D\) tend to
\(1/4,1/2\). The product of the two derivatives must equal one,
a contradiction.

At every other end the offset tends to \(+\infty\). Thus we are
in a [vertex chart](../../../TAIL_EXTERIORS.md#the-incoming-scale)
with \(\epsilon\to0\),
\[
 K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
 r=(N-\alpha)d(K)-\log\epsilon+\log B_*+o(1).
\]
Choose the diagonal with the missing jet negligible relative
to the smaller retained one. By the [small jet factors](structural_slope.md#the-other-end-of-the-slope-range),
the two shrinking jets are \(\epsilon(1\pm\rho)\) times positive
units. The third jet has a positive limit. Hence \(|\rho|\to1\),
and the two retained jets are the active one and the larger of
the two shrinking ones. Use the fixed-\(K\) vector
\[
         V=\epsilon\partial_\epsilon+
                        \frac{1-\rho^2}{\rho}\partial_\rho .
\]
The derivative bounds of the chart give \(Vr=-1+o(1)\)
and \(V\log t=O(1)\). The latter uses only the active jet
and a factor proportional to \(\epsilon(1+|\rho|)\).
This contradicts \(Vr=(\partial_{\log t}r)_K V\log t\).
The chain rule holds since the two exact descriptions are
local coordinates on the same matched surface. Thus all
derivative zeros are in compact subintervals of the rows,
and there are finitely many by analyticity.

This also bounds the number of possible critical points of
the modified comparison on the small-\(K\) region at high order.
In a neighborhood of each candidate, solve
\(\partial_z\mathcal F=0\) for \(z\) by (7). The derivative
of the resulting one-variable objective converges with every
fixed number of derivatives to \(\gamma B_i'\). If its limiting
zero has multiplicity \(j\), the \(j\)-th derivative stays nonzero
on a smaller interval for all large orders. Rolle's theorem
bounds the number of distinct stationary points there by \(j\).
The estimates hold on a common rectangle \(n\ge n_0,\ 0<K<K_0\)
by contradiction along sequences, including both orientations.
This last bound concerns high orders only.

[Symbolic checks](tilt_zero.py) verify the coefficients and
the limiting stationary equations. The analytic estimates and
the resulting reduction are outside Lean.

[Explicit terminal bounds](tilt_tail.md) control the stable
graph and the offset of a nonconstant cap beyond a finite cut.
