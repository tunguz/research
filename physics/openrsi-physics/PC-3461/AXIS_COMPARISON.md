# Bounds from one axis throughout an increasing segment

Here \(\Lambda=-1,\ c=1,\ 0<K<32/729\).
These bounds apply both to regular profiles of **any** nodal order
and to the stable half-lines in the
[high-order test](PERSISTENT_SUPPORT.md). They extend the
[zero-angular-constant energy comparison](CC_MIDDLE_BOUNDS.md)
to a family of directions. They constrain the allowed trajectories
from a given axis without requiring integration up to the other axis.

## 1. Four concrete bounds

Put \(L=P/G,\ J=K/(GP^2),\ U=\log(G^3L)\) and
\(V=6G+L+J-4\). Fix a regular axis and travel inwards as long as
\(U\) is increasing. Write a subscript 0 for the values at this axis.
Use any row in the table. Choose a positive \(\lambda>X_0\) with
\[
       \lambda\ge\max_{V\le0} X,\qquad
                    \Phi(U_0,\lambda)\ge\Phi(U_0,X_0).            \tag{1}
\]
In \(\Phi(u,r)\) evaluate \(V\) at \(U=u,\ X=r\) keeping \(K\)
fixed. These two coordinates determine \(G,L,J\) uniquely.

| \(X\) | \(\Phi(u,r)\) | Meaning of the bound |
|---|---|---|
| \(L\) | \(r^{1/3}V\) | Upper bound on \(P/G\) |
| \(J\) | \(r^{1/3}V\) | Upper bound on \(K/(GP^2)\) |
| \(G^{-3}\) | \(rV\) | Lower bound on \(G\) |
| \((GP)^{-3}\) | \(rV\) | Lower bound on \(GP\) |

Then **\(X<\lambda\)** everywhere on this open segment, and
\(X\le\lambda\) at its limit. In fact a velocity bound holds there
too. Using \(dt=\sqrt{2/Q}\,dx\) in inward volume coordinate \(x\),
\[
 \Phi(U,X)+\tfrac23\,\frac{\Phi(U,X)}{V}
           \left(\frac{d}{dt}\log X\right)^2
                         <\Phi(U,\lambda).                       \tag{2}
\]
The quotient denotes just the positive factor multiplying \(V\)
in the table, including where \(V=0\).
The constraint on the initial value in (1) matters, since the
potential at a small value of \(X\) can already be large.

For the first two rows, \(\max_{V\le0} X\) is the **larger** root in
\((0,4)\) of the respective equation
\[
       K=\frac{X^2(4-X)^4}{2048},\qquad
       K=\frac{16X(4-X)^5}{10^5}.
\]
Indeed fixing \(L\) and maximizing \(G^3L^2J\) on \(6G+L+J=4\)
gives \(G=(4-L)/8\). Fixing \(J\) gives \(G=(4-J)/10\).
Each right side increases to \(32/729\) and then decreases.
The other maxima also exist since \(V\le0\) is compact in the
logarithms at fixed \(K>0\). In every row arbitrarily large
\(\lambda\) satisfy (1).

Every interior point of a nonconstant two-axis solution is covered
from at least one axis, including limits of increasing segments.
Indeed \(U_{xx}=-U_x^2/4-3((\log P)_x/2)^2\le0\).
If \(U_x\) vanishes on an interval the solution is homogeneous,
and the bounds follow directly from the initial data with
nonstrict (2). On the stable half-lines \(U_x>0\) everywhere by
[concavity at infinity](ADS_SPHERE.md#1-every-past-end).
A violation of (1)–(2) as an implication therefore excludes that
shot from the stable test. A violation while the solution is still
increasing can also be checked before reaching a putative second
axis. These are necessary tests, with no assertion of uniqueness.

## 2. A continuum of directions

Set \(\xi=\log L,\ s=\xi+kU\) and choose either
\[
 -1\le k\le0,\quad \sigma=1,\qquad\text{or}\qquad
 1\le k\le2,\quad \sigma=-1 .
\]
The theorem holds for \(X=e^{\sigma s}\) and
\(\Phi(U,X)=e^{c s}V,\ c=(1-2k)/3\). A fixed positive rescaling of \(X\) just rescales the comparison
level, and multiplying \(\Phi\) and both sides of (2) by a positive
constant does not affect the test. This gives the four rows at
\(k=0,1,-1,2\) respectively. In the second row the unscaled
\(e^{-s}=J/K\), so we multiply the coordinate by \(K\) and
the weighted potential by \(K^{1/3}\). At fixed \(U\),
\[
 G=e^{((1+k)U-s)/3},\quad L=e^{s-kU},\quad
 J=K e^{(k-1)U-s}.
\]
Consequently
\[
 \partial_U\Phi=e^{cs}(2(1+k)G-kL+(k-1)J),\quad
 \partial_s\partial_U\Phi=
 \frac{e^{cs}}3\{-4k(1+k)G-2k(2-k)L+2(1-k^2)J\}.
\]
Thus \(\partial_U\Phi\) is strictly increasing in \(X\)
in both ranges. Here and below the partial derivative in \(U\)
keeps \(X\) fixed.

Write \(p=U_t,\ H=\xi_t,\ h=s_t=H+kp,\ R=Q_x/(2\sqrt{2Q})\).
The log fluxes and the energy equation are
\[
 p_t+Rp=V/2,\qquad H_t+RH=1-L+J/2,\qquad
       V=4Rp-\tfrac23(p^2+pH+H^2).
\]
Define the expression on the left side of (2) by
\(B=e^{cs}(V+\tfrac23 h^2)\), and put \(a=(1-k+k^2)/3>0\).
Directly from the last equation,
\[
                 B=2 e^{cs}p(2R-ch-ap).
\]
On differentiating \(B\), the non-friction force in \(h_t\)
cancels the derivative of \(\Phi\) in \(s\). More explicitly
\[
 B_t=p\,\partial_U\Phi(U,X)
       -\tfrac23 e^{cs}h^2(2R-ch) .
\]
This gives a scalar differential inequality without \(R\).
For \(D=B-\Phi(U,\lambda)\), where \(p>0\),
\[
 D_t+\frac{h^2}{3p}D=
 p(\partial_U\Phi(U,X)-\partial_U\Phi(U,\lambda))
 -\frac{h^2}{3p}\Phi(U,\lambda)-\tfrac23 e^{cs}a p h^2 .           \tag{3}
\]
The right side is strictly negative when \(X<\lambda\).
Indeed \(\Phi(U,\lambda)\ge0\) by (1), using continuity and
the definition of the maximum. At the starting axis \(p=h=0\)
and \(D\le0\). No initial estimate for \(1/p\) is needed.
While \(X<\lambda\), a positive interval of \(D\) would have
\(D_t<0\) there and a nonpositive left limit. Thus \(D\le0\).
At interior points (3) makes this strict by the integrating factor
on any closed subinterval with \(p>0\). The same integration up to
a first contact \(X=\lambda\) with \(p>0\) gives \(D<0\), whereas
there \(D=\tfrac23e^{cs}h^2\ge0\). This proves both bounds.

The proof applies unchanged when starting at any interior point
with \(p>0,\ X<\lambda,\ D\le0\). This permits successive bounds
from a finite integration. It also suffices to check
\(\Phi(U,\lambda)\ge0\) on a known range of future \(U\).
For \(X=L\) and \(K=0\), the term \(6G L^{1/3}=6e^{U/3}\)
cancels in \(D\), giving the zero-constant comparison at
\(\lambda=4\) by the same calculation with nonstrict first term
in (3). The separate C–C proof handles its singular axes.

The [symbolic checks](verify_axis_comparison.py) verify (3), the
mixed derivatives, and the optimization formulas. The differential
inequality and stopping argument are analytic, outside Lean.
