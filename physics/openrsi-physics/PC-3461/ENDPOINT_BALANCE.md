# A single balance point and the exact counts at small endpoint amplitudes

Fix a closed angular band \(J\subset (0,32/729)\), with ordered
axes. For each sign of \(W(0)\) separately, put
\[
      w_L=k_L^3|W(0)|,\quad w_R=k_R^3|W(1)|,\quad
      S=(w_L^2+w_R^2)^{1/2},\quad
      r=\log(k_R/k_L),\quad W=G'''/G .
\]
These are the two absolute mode values in unit inward slope and
their Euclidean norm. Use \(N=n+1\), the upper-root parameters
\(\gamma,\omega\) and \(\varepsilon=\exp(-N\pi\gamma/\omega)\)
from [the small-gap count](SMALL_ANGULAR_GAP.md).

**Theorem.** At all sufficiently high orders, uniformly for
\(K\in J\), there is exactly one non-affine profile of the
given sign with \(w_L=w_R\). This equality is transverse.
The slope ratio there satisfies \(r=o(1)\). For odd order the
balanced solution is symmetric. For even order reflection gives
the balanced solution of the other sign.

There is a common constant \(s_0>0\) such that the part of the
signed fiber with \(0<S\le s_0\) consists of **three intervals**.
Two go down to \(S=0\) at the two Kerr resonances. The third
contains the balance point and has a single nondegenerate minimum
\(s_*(K,n,\mathrm{sign})\) of \(S\), at \(r=o(1)\), with
\(s_*\asymp\sqrt\varepsilon\). In particular for
\(0<s\le s_0\) the following counts include *every* ordered
profile of that sign and order at the specified \(K\).

| Prescribed value of \(S\) | Number of profiles |
|---|---:|
| \(0<s<s_*\) | 2 |
| \(s=s_*\) | 3 |
| \(s_*<s\le s_0\) | 4 |

All these profiles are attached to Kerr. At even order the
minimum is not asserted to coincide with the balance point.
The statement counts a subset of the signed fiber, and the
three intervals need not stay separate on removing the bound on
\(S\). In particular these counts do not give a counterexample
to connectivity.

**Consequence.** At these orders, any detached profile has
\(S>s_0\) and exponentially unequal endpoint amplitudes, with
\[
 \left|\log(w_L/w_R)\right|=\tfrac12 N\pi\gamma/\omega+O(1).
\]
Moreover each regular fixed-level circle on such a component
must contribute at least two further stationary points of \(S\)
on the large-amplitude part, counting a constant circle as
infinitely many. The proof gives no effective cutoff for the
order or \(s_0\).

## 1. The central part of the fiber

Use the [fixed-level slope theorem](FIXED_K_TAIL.md). For any
sufficiently large fixed \(H\), the entire region
\[
                         |r|\le N\pi\gamma/\omega-H               \tag{1}
\]
is a single arc per sign with regular coordinate \(r\). For
large orders these arcs belong to the attached components by
[the rectangle construction](DETACHED_LEVELS.md#1-identifying-the-closed-surfaces),
enlarging the compact band at the ends as in that argument.

We establish estimates first along arbitrary sequences with
\(N\pi\gamma/\omega-|r|\to\infty\). These are the two-long-side
profiles. Use the notation \(T_i,\theta,t,\rho\) in
[the endpoint analysis, §2](ADS_ENDPOINTS.md#2-the-two-endpoints),
where \(t\) is the increasing angle, and put
\[
 E_i=e^{-\gamma T_i},\qquad k=\omega/\gamma,\qquad
 b=\rho\sin 2t,\qquad d=\sqrt{1-\rho^2}/k,\qquad
 z=\frac{E_L-E_R}{E_L+E_R}.
\]
Uniformly on such sequences, with errors tending to zero also
after two angular derivatives, we have for a common \(C(K)>0\)
\[
 \begin{split}
 w_L^2&=C(K)(1+b)E_L(E_L+E_R)(1+o(1)),\\
 w_R^2&=C(K)(1-b)E_R(E_L+E_R)(1+o(1)),\\
 r&=\log(E_L/E_R)+o(1),\qquad
 E_LE_R\asymp\varepsilon,\\
 (\log E_L)'&=-d/(1+b)+o(1),\qquad
 (\log E_R)'=d/(1-b)+o(1).
 \end{split}                                                      \tag{2}
\]
All primes in the proof are \(t\)-derivatives.

For the first two rows, at the regular outer section the divided
mode vector has fixed limiting direction and nonzero length per
unit of inward mode by [the regular surface construction](FIXED_K_TAIL.md#the-end-surface).
Undo the common invertible end transfer before measuring its
norm. Thus the two squared mode values are a common positive
factor times
\[
        a^2 E_i |D_c e_{\theta_i}|^2 (1+o(1)),
                 \qquad \theta_L=-\theta,\quad\theta_R=\theta ,
\]
with central amplitude \(a\) and central transfer \(D_c\).
By [the quadratic identity](ADS_FOLDS.md#1-monodromy-and-the-quadratic-form-of-the-central-mode)
and [two-sided matching](ADS_ENDPOINTS.md#2-the-two-endpoints),
\(a^2\) is a common positive factor times
\[
   \frac{E_L+E_R}{|D_ce_\theta|^2+|D_ce_{-\theta}|^2}(1+o(1)).
\]
The fractions of the denominator contributed by the left and
right terms are \((1+b)/2\) and \((1-b)/2\). The formulas
continue to hold with the indicated derivatives because the
end inverse is smooth after removing the vanishing radius, and
the transfer and scaled amplitude expansions have the derivative
control of that same two-sided calculation. The estimates hold
uniformly on the compact band by the uniform central charts and
compactness, including when the lengths differ without bound.
The last two rows of (2) are the slope and phase estimates of
those charts.

### Balance

The [scattering calculation](ADS_FOLDS.md) gives
\(|\rho|=\operatorname{sech}(\pi k)\). Since \(k>\sqrt{15}/2\),
\[
 |b|<1/100,\qquad |b'|/d<1/25,\qquad |b''|/d^2<1/8 .             \tag{3}
\]
Indeed \(k^j e^{-\pi k}\) decreases for \(j=0,1,2\) in this
range. Use \(k\ge19/10,\ \pi>31/10\) and
\(|\rho|<2e^{-\pi k}\). We also have \(d\) bounded below
on the compact band.
By (2),
\[
 \begin{aligned}
 (\log(w_L/w_R))'&=\frac{b'-d}{1-b^2}+o(1),\\
                   r'&=-2d/(1-b^2)+o(1).
 \end{aligned}
\]
The log amplitude ratio is strictly increasing in \(r\), with
derivative bounded below away from zero. Also
\(\log(w_L/w_R)=r/2+\operatorname{arctanh}(b)+o(1)\).
These strict estimates and the consequent \(O(1)\) deviation
from \(r/2\) hold throughout (1) for some sufficiently large
\(H\) and all sufficiently large orders. Otherwise choose a
violating sequence with \(H\to\infty\) and \(n\to\infty\),
contradicting (2)–(3). In particular there is exactly one
balance in (1).

At \(r=0\), the two phases obey
\(\psi(\theta)-\psi(-\theta)=j\pi+o(1)\) for some integer \(j\),
since \(T_R-T_L=o(1)\). The left side is strictly increasing
with derivative bounded below and takes value \(j\pi\) at
\(\theta=j\pi/2\) by \(\psi(\theta+\pi)=\psi(\theta)+\pi\).
Thus \(t=j\pi/2+o(1)\), using the column-length definition
of \(t\), and \(b=o(1)\). The balance is therefore at \(r=o(1)\).
At odd order reflection of the balanced profile preserves
the sign, and uniqueness gives symmetry.

### The minimum on the central part

We have \(z'= -d(1-z^2)/(1-b^2)+o(1)\), and
\(z=\tanh(r/2)+o(1)\). Adding the two squared quantities in
(2) gives
\[
  S^2=C(K)(E_L+E_R)^2(1+bz)(1+o(1)).
\]
The log derivative, after multiplication by the positive
factor \((1+bz)(1-b^2)/d\), is
\[
              B=b(1-z^2)-(1-b^2)(2-b'/d)z+o(1).                 \tag{4}
\]
The error here is small in \(C^1\). By (3) the sign is
\(-\operatorname{sgn}z\) for \(|z|\ge1/20\). For \(|z|\le1/10\)
we have \(B'>d\). Indeed with \(P=(1-b^2)(2-b'/d)\),
\(P>1.95,\ |P'|<0.13d\), and
\[
         B' = b'(1-z^2)-(2bz+P)z'-P'z+o(1),
       \qquad -z'\ge0.99d+o(1).
\]
As before these margins imply that for large enough fixed \(H\)
and all sufficiently large orders, \(S\) decreases in \(r\) for
\(r\le-0.15\) and increases for \(r\ge0.15\) throughout (1).
For \(|r|\le0.15\) the derivative estimate in (4) applies and
\(r'<0\); thus there is exactly one stationary point, a strict
nondegenerate minimum. The common phase charts are local but
the estimates apply on overlaps. Equivalently, every zero of
the derivative there has the same strict crossing direction.

At \(r=0\) we saw \(b=o(1)\), and also \(z=o(1)\), so \(B=o(1)\).
The bounds on \(B'\) and \(r'\) put the minimum at \(r=o(1)\),
and (2) gives \(s_*\asymp\sqrt\varepsilon\).
The smooth dependence of this minimum on \(K\) follows from
nondegeneracy and the regular central charts.

## 2. The rest of the fiber

Keep \(H\) fixed as just chosen. In the positive extreme
\(r\ge N\pi\gamma/\omega-H\), the
[one-sided transfer estimates](ANGULAR_GAP.md#2-the-estimate-on-a-long-segment)
give
\[
                w_R/w_L\asymp\sqrt\varepsilon .
\]
Thus there is no further balance. In the negative extreme
interchange the two ends. This proves the global balance assertion.

Moreover, there is a uniform positive lower bound on \(S\) at
the two boundaries of (1). To see this, if \(S\to0\) along a
subsequence there, the small-axis limiting shot would be affine,
hence the constant upper shot. By the
[uniform affine chart](SMALL_ANGULAR_GAP.md#2-a-uniform-signed-parameter-near-either-resonance)
the slope offset at this limit is the offset at the Kerr
resonance up to \(o(1)\), uniformly bounded independently of
the cut. We have taken \(H\) larger than this bound plus one.
This is a contradiction. The same compactness argument puts
all sufficiently small \(S\) in the two extremes on their
respective affine charts, even if there are other components.

On the chart at the positive extreme with signed coordinate
\(\lambda=k_L^3 W(0)\), the signed right mode is
\(\lambda\,O(\sqrt\varepsilon)\) with the same bound for the
first derivative of the **factor**. Indeed the right unit-slope
mode is zero at \(\lambda=0\), and the right section and transfer
estimates of [the differentiated passage](SMALL_ANGULAR_GAP.md#3-uniform-bounds-after-differentiating)
bound its first two derivatives by \(C\sqrt\varepsilon\).
Divide out \(\lambda\) by integrating the first derivative.
Thus \(S=|\lambda|(1+O(\varepsilon))\), with a \(C^1\) error
inside the parentheses. It is strictly increasing with
\(|\lambda|\) on either side. The reflected chart gives the
same result, with the appropriate sign change under reflection.

Take \(s_0\) smaller than the bounds at the two cuts, the
small-chart restrictions and the lower bounds on the chart
edges. For high enough orders \(s_*<s_0\). The two intervals
from these charts and the single interval around the central
minimum give exactly the announced counts. For a detached
profile use the [localization of all possible high-order
components](DETACHED_LEVELS.md#1-identifying-the-closed-surfaces)
and the extreme ratio estimate. At a regular level each extra
circle has extrema of \(S\), proving the final assertion.

The [symbolic checks](verify_small_angular_gap.py) include the
derivative formulas and margins. This proof uses the earlier
central and terminal analyses and is outside Lean.
