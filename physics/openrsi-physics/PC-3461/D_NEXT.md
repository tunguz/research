# A direct transversality test at the incoming cut

Let \(447/1024\le m\le449/1024\), and use the variables of
[the double-end transfer](D_ENLARGED.md#1-the-two-cuts).

**Theorem.** Consider a regular nonconstant shot tending to \(E_+\).
At a finite cut \(i\) suppose
\[
 \begin{gathered}
 -1.1\le R_i\le-.8,\quad |u_i|\le.25,\quad |l_i|\le.125,\\
 .10\le p_i\le.18,\quad A_i\sqrt{p_i}\le.0045 .
 \end{gathered}                                                    \tag{1}
\]
Any fixed-\(m\) variation satisfying
\[
 Y_i=\delta R_i\ne0,\qquad |P_i|=|\delta p_i|\le3p_i|Y_i|,\qquad
 |\delta\alpha_i|\le12 A_i|Y_i|                                  \tag{2}
\]
is transverse to the stable manifold.

The [axis transfer](D_NEXT_AXIS.md) applies this to the derivative
at fixed reciprocal direction \(c\). The amplitude product in (1)
is 18 times the earlier allowance at the incoming cut. This is a
computer-assisted sufficient condition outside Lean. It leaves open
what happens at larger amplitudes.

The key estimates are a lower bound on the **truncated** angular
integral at a hypothetical first large oscillation, and a comparison
of variations with different bounds at different distances from
the zero of \(R\). The argument starts directly from (1). There is
no prescribed later value of \(p\) that the shot has to reach first.

## 1. Local bounds

Equation numbers with a B prefix refer to
[the uniform blocks](ADS_UNIFORM_BLOCKS.md). In particular
\[
 \begin{gathered}
 k^2=h=(3m-1)/2,\quad \sigma^2=3-4m,\quad \rho=\sigma/k,\quad
 q=\mathrm{const}\cdot\sqrt Q,\quad R=q'/q,\\
 u=h^{-1}\log(G^3L/(m^3 L_0)),\quad p=u',\quad l=(L-L_0)/h,\quad
 b=(\log L)'/k,\quad 3z=hp^2+kpb+b^2,\\
 R'=1+F-R^2,\quad F=3(G-m)/(2h),\quad p'=Rp-z,\quad
 4Rp-2z=4u+T,\qquad A=|\alpha|=|(X_a,Y_a)|,\quad W=A+p .
 \end{gathered}
\]
As there \(p>0,\ u\le0,\ A>0\) and \(\int_i^\infty p=|u_i|\).
We use \(k<.398,\ h<.158,\ 1.116<\sigma<1.12,\ \rho>2.8,\)
\(1.123<L_0<1.127,\ .246<J_0<.254\).

At entry \(A_i<.0143\). If \(p_i\le p_*,\ |u_i|\le M\), use
(B7) and the formula for \(X_a\) as in
[the previous proof](D_ENLARGED.md#2-from-the-earlier-cut-to-the-later-one)
to get
\[
 \begin{aligned}
 |b_i|&\le B_i=.91\cdot.0143+.038p_*,\\
 |l_i|&\le .0143+k^3 p_* B_i+
  2k\cdot1.1(.051 B_i/8+.038p_*)+.135M .
 \end{aligned}
\]
Here \(J<.27\) at entry and throughout the rectangle to the origin.
Apply (B4) to \(4|u_i|\le4.4p_*+hp_*^2+B_i^2+T_i\), first with
\(M=.25\), then \(M=.23\), obtaining \(|u_i|<.22\).
For \(p_*=.12\) a single application gives \(|u_i|<.15\).

Continue on the box
\[
 A\le.26,\quad p\le.18,\quad |u|\le.22,\quad |l|\le.30,
                  \qquad |R|\le1.1 .                              \tag{3}
\]
Here \(1.075<L<1.175,\ .42<G<.45,\ .23<J<.28\).
The formulas in (B4) and convexity give
\[
 T_{uu}\le1.1,\quad |T_{ul}|\le.1,\quad T_{ll}\le1.7,\quad
 0\le T\le.60u^2+.90 l^2.
\]
Since \(y=Y_a/\sigma\) satisfies
\(|b|\le.92A+.046p,\ |y-b|\le.051|l||b|+.046p\),
we have \(|l|\le1.07W+.14|u|\) and \(2z\le.41W\).
The energy constraint now gives \(|u|\le1.4W,\ |l|\le2W\).

With the [shear of the bridge](D_BRIDGE.md#2-the-frequency-norm), set
\[
 \begin{gathered}
 X=\sqrt q X_a,\quad Z=\sqrt q(Y_a+RX_a/(2\rho)),\quad
 D=1/2-R^2/4+F/2,\quad \Omega^2=1-(1/2-R^2/4)/\rho^2,\\
 X'=\rho Z+C_1,\qquad Z'=(-\rho+D/\rho)X+C_2,\quad
 \|v\|_\Omega=|(\Omega v_1,v_2)|,\quad E=\|(X,Z)\|_\Omega,\\
 H=\delta\log q,\qquad B_a=|\delta\alpha+(0,X_a Y/(2\rho))|.
 \end{gathered}
\]
The [interval checker](d_next.cpp) proves on (3)
\[
 \begin{aligned}
 |F|&\le.212 A+.31p<.111,\qquad |l|\le.97A+.22p<.30,\\
 \|C\|_\Omega &\le.26 W E,\qquad
 |\langle (X,Z),C\rangle_\Omega|\le.20 W E^2,\\
 \|\delta C\|_\Omega&\le.44 W\|(\delta X,\delta Z)\|_\Omega
                 +E(.36|P|+.26W|Y|+.11W|H|),\\
 |\delta F|&\le.22 B_a+.31|P|+(.31p+.035 A)|Y|,\\
 |\delta l|&\le1.07 B_a+.27|P|+.29W|Y|,\\
 |\delta z|&\le W(.66 B_a+.25|P|+.15W|Y|).                      \tag{4}
 \end{aligned}
\]
The local calculation follows the
[verification of the differentiated equations](D_ENLARGED.md#verification-of-4)
with the box enlarged to (3), the Hessian estimates above and
the same normalization by \(W\). For the new scalar product test
take the dot product of \(C/(\sqrt q AW)\) with
\((X,Z)/(\sqrt q A)\), weighting each first component by \(\Omega\).
The right side after normalization is \(.20 E^2/(q A^2)\).
The checker accepts 62,237 boxes.

At \(R=1.1\) the vector field points inward. The
[lower radial bound](D_TRANSFER.md#the-lower-exit) excludes the
other face since
\[
 \exp\big((h\cdot.22/2+(h\cdot.22+2h\cdot.30/1.075)/6)/2\big)
               +k(.92\cdot.26+.046\cdot.18)/6<1.1 .
\]
Thus only \(A,p\) remain to control.

## 2. Preventing a first large oscillation

Write \(T_0=Z-RX/(2\rho),\ V=q^{-2}\). On (3),
\[
 E\le1.11\sqrt q A,\quad \sqrt q A\le1.15 E,\quad
 |(X,Z)|\le1.04 E,\quad |T_0|\le1.03 E .
\]
These follow from \(\Omega^2>.936\) and the shear bound
\(1.1/(2\rho)\). On any interval with one sign of \(R\),
\[
 |(\log E)'|\le.141,\qquad
 |\log(E(t_2)/E(t_1))|\le.026+\tfrac14\int W .                  \tag{5}
\]
Indeed the pointwise bound uses \(|R'|\le1.111\) and
\(|\partial_R\log\Omega|\le.038\). For the integral use the
[frequency variation argument](D_BRIDGE.md#2-the-frequency-norm).
One traversal and incomplete excursions cost at most
\(1/(8\rho^2\cdot.936)+2\cdot.1\cdot.038<.026\).
Backtracking and the \(F/2\) in \(D\) cost at most
\((.038+1.04/(4\rho))\int |F|\le.042\int W\).
This gives a bound \(\exp(.026+.042\int W)\) for the linear
propagator with \(C\) removed. The scalar product in (4) costs
an additional \(.20\int W\) for \(E\).

Use the [angular identities](D_BRIDGE.md#4-positive-angular-integral)
on the interval from \(i\) to an arbitrary stop \(t\).
\[
 \begin{aligned}
 3\sigma^2 p_i/q_i&\ge I+J_1,\quad I=\int V T_0^2,\qquad
 J_1=\int (B-1)V T_0^2,\\
 2I&=\int V(Z^2+\Theta X^2)-\int V(C_1 Z+C_2 X)/\rho
                      +[V X Z/\rho]_i^t,\qquad
 \Theta=\Omega^2+(R^2-F)/(2\rho^2).
 \end{aligned}                                                    \tag{6}
\]
The inequality drops a positive multiple of \(p(t)/q(t)\).
At infinity it becomes equality and the upper boundary vanishes.
By the [weight formula](D_ENLARGED.md#weight-and-angular-integral)
for \(B\), with \(h|f'|\le.08,\ h|g'|\le.05,\ h/3<.053\),
we have \(1/1.05\le B\le1.05\). Also
\[
 1-.022 W\le\Theta/\Omega^2\le1.10,\quad
 |C_1 Z+C_2 X|/\rho\le.11 W E^2,\quad |XZ|/\rho\le.186 E^2 .
\]
For the last use \(2\Omega |XZ|\le E^2\).

Up to the first zero of \(R\), \(p\) decreases. Stop at that
zero or at the first \(E/\sqrt q=.215\), whichever comes first.
This controls \(A\) strictly on the segment. Let \(g=V E^2\).
Since \(g'\le2.49g\), (6) gives
\[
 6\sigma^2 p_i/q_i \ge
 \left[\left(\frac{1-.132\cdot.44}{2.49}-.186\right)g(t)
                        -.6g_i\right]/1.05 .
\]
Put \(\epsilon=A_i\sqrt{p_i}\) and \(\kappa=\epsilon/p_i\le.045\).
Using \(g_i\le1.11^2 A_i^2/q_i\) yields
\[
 (E/\sqrt q)^2(t)\le42p_i q(t)/q_i .
\]
If the height .215 is reached, then on the preceding segment
\(q(s)/q(t)\ge\cosh(.93(t-s))\) by \(R'=1+F-R^2\).
Use (5) backwards with \(\int_s^t W\le.22+.26(t-s)\) to get
\[
 \int_i^t A\le L_*=
 \frac{1.15\cdot.215\cdot1.415\,e^{.026+.22/4}}{.93/2-.26/4}<.96 .
\]
Now (5) forwards gives
\(E(t)/\sqrt{q(t)}\le1.11 A_i\sqrt{q_i/q(t)}
\exp(.026+(L_*+.22)/4)\).
Multiplication by the previous square-root bound gives
\(.215^2\le1.11\sqrt{42}\,\epsilon\exp(.026+(L_*+.22)/4)<.215^2\).
Thus \(R=0\) is reached, since the limit is \(R=1\).

Translate this zero to time zero, normalize \(q(0)=1\), and write
\(e_0=E(0)<.215\). There is only one zero as long as (3) holds.
On either side, as in [the bridge](D_BRIDGE.md#1-a-rough-enclosure),
comparison with rates \(r=.93,\ s=1.07\) gives, for \(\tau=|t|\),
\[
 r\tanh(r\tau)\le|R|\le s\tanh(s\tau),\qquad
 \cosh(r\tau)\le q\le\cosh(s\tau) .                              \tag{7}
\]
This also compares outward ratios of \(q\).
Then \(|i|>.90,\ p(0)\le p_i/q_i<.133\). Using
\(A(0)\le1.04 e_0\) in \(4|u(0)|=2z(0)+T(0)\)
gives \(|u(0)|<.03\). Hence for positive times
\(p\le.133+1.1\cdot.03<.18\) and
\(A\le1.15\cdot.215\exp(.141t)/\sqrt{\cosh(.93t)}<.26\),
the upper bound decreasing after \(t=.35\).
This closes (3) globally.

## 3. A bound depending on distance from the zero

For clarity let \(\eta=q^{-1/2}\), so \(V=\eta^4\).
For any \(e\ge e_0\), on each side of zero set
\[
 D_*(\tau)=\frac{1.085}{1-1.085\cdot1.15e\int_0^\tau
                                   \eta(\pm t)\,dt/4}.
\]
This bounds both \(E(\pm\tau)/e_0\) and its reciprocal as long
as the denominator is positive. Indeed (5) bounds both by
\(1.085\exp(\tfrac14\int A)\). Differentiate
\(\exp(-\tfrac14\int A)\) and use \(A\le1.15E\eta\).
We may use \(\int_0^\infty\eta(\pm t)\,dt\le2.84/r\) on either
available half, truncating at \(i\) on the negative side.

Let \(d\) bound \(D_*\), \(w\) bound \(q_i^{-1}\), and \(S=.44\).
Equation (6) on the whole half-line gives
\[
 \begin{aligned}
 I/e_0^2&\le d^2 U,\qquad U=(1.10+.11S)/r+.10w^2,\\
 I/e_0^2&\ge I_*=
  (1-.022S)(2-w^2)/(2sd^2)-.11Sd^2/r-.10w^2d^2 .
 \end{aligned}
\]
For the lower integral \(\int V\ge(2-w^2)/s\), use
\(1-\tanh(s|i|)\le\cosh(s|i|)^{-2}\le w^2\). As in the
[previous iteration](D_ENLARGED.md#weight-and-angular-integral),
combine \(e_0\le1.11d\sqrt{q_i} A_i\) with (6) to get
\[
 q_i^{-1}\le1.11d^2\kappa\sqrt{1.05U/(3\cdot1.246)},\qquad
 e_0^2\le1.11d\,\epsilon\sqrt{3\cdot1.254\cdot1.05/I_*}.           \tag{8}
\]
First use \(w=1,\ U<1.35,\ d=1.37\) to obtain \(w=.1\),
then \(U<1.25\). The following steps use that upper bound for
\(U\), replacing \(w\) in \(I_*\) before bounding \(e_0\).

| Starting \(e\) | \(d\) | \(w\) | New \(e\) |
|---:|---:|---:|---:|
| .215 | 1.37 | .057 | .15 |
| .15 | 1.27 | .05 | .14 |
| .14 | 1.28 | .052 | .14 |

We can now use
\[
 p(t)\le
 \begin{cases}
  \min(p_*,.40(de)^2 q(t)),&t\le0,\\
  .35(de)^2/q(t),&t\ge0.
 \end{cases}                                                     \tag{9}
\]
The first uses \(p/q\le p_i/q_i\) and the upper bound on \(I\).
For the second restart (6) at \(t\), using \(|T_0|\le1.03de\) and
\(q(t)\int_t^\infty V\le1/(rq(t))\).
The fresh weight still satisfies \(B\le1.05\) since
\(|l|\le.97\cdot1.15de+.22\cdot.18<.24\) everywhere and
\((.08+.05)\cdot.24+.053\cdot.22<\log(1.05)\).
The resulting positive-side bound is below .12.
Both inequalities in (9) are thus available before the comparison
rates are improved.

### Enclosing the angular integral on subintervals

Divide each side by radius into bins of length \(\Delta=1/64\)
up to radius 8, followed by a single bin for the tail. Portions
earlier than \(i\) make no contribution. Improve (7) to
\(r=.96,\ s=1.04\) by continuation outwards from zero.
The following construction with these rates checks
\(.212A+.31p<.078\) on every bin, including the bins touching
zero. At zero the bound already follows from \(E(0)\le.14\)
and (9). Thus \(.96^2<1+F<1.04^2\) persists and the comparison
is valid to both ends.

Here are the bounds used by the Grid calculation in
[the checker](d_next.cpp). On a bin with radial endpoints \(a,b'\)
write
\[
 \beta(\tau)=\cosh(r\tau)^{-1/2},\quad \beta=\beta(a),\quad
 L_\eta=\Delta\beta,\quad V_u=L_\eta\beta^3,\quad
 V_l=(\tanh(sb')-\tanh(sa))/s .
\]
Use \(L_\eta=2.1\beta,\ V_l=0\) on the tail, since
\(2/(r\tanh(8r))<2.1\). These bound \(\int\eta\) above
and \(\int V\) above and below on full bins.
Let \(D_j\) be \(D_*\) computed using the sum of \(L_\eta\)
through this bin outwards from zero.
Then \(A_j=1.15e D_j\beta\) bounds \(A\). Bound \(p\) by \(p_j\)
using (9) with \(\cosh(sb')\) in the negative half
(\(p_*\) on the negative tail) and \(\beta^2\) for \(1/q\)
in the positive half. Set \(W_j=A_j+p_j\). We use
\(L_W=1.15eD_j L_\eta+\Delta p_j\) for the integral of \(W\),
replacing the last term on the negative and positive tails by
\(M\) and \(2.1p_j\), respectively. Here \(M\) bounds \(|u_i|\).

With \(e=.14,\ d=1.28,\ w=.052,\ M=.22,\ p_*=.18\), the
checker obtains the following lower and upper bounds on \(I/e_0^2\).
Sums run over all bins.
\[
 \begin{aligned}
 \mathrm{lo}
 &=\sum_j V_l(1-.132W_j)/(2D_j^2)-w^2(.5+.10d^2)>.75,\\
 \mathrm{hi}
 &=\sum_j V_u(1.10+.11W_j)D_j^2/2+.10w^2 d^2<1.47 .
 \end{aligned}
\]
The subtraction \(.5w^2\) accounts for any missing negative
portion of the lower integral, since its coefficient is at most
\(1/2\) and the missing comparison integral at most \(w^2/s\).
Use (8) with \(I_*=.75\) to get \(e=.122\), hence \(d=1.24\)
even using \(r=.93\) in the integral for \(D_*\). Repeating gives
\(e=.12\). Use \(U=1.47/d^2\) in (8) for the final \(w\).
The remaining calculations use these two grids.

| \(p_i\) | \(p_*\) | \(M\) | \(e\) | \(d\) | \(w\) |
|---|---:|---:|---:|---:|---:|
| \([.10,.12]\) | .12 | .15 | .12 | 1.24 | .040 |
| \([.12,.18]\) | .18 | .22 | .12 | 1.24 | .034 |

## 4. Testing the variation on the same bins

Suppose the variation is tangent. Keep the initial \(q_i\)
fixed under variation, with \(H=\int_i^t Y\). All times, including
the base zero, are held fixed. Define
\[
 y_*=Y(0),\quad N=\|(\delta X,\delta Z)\|_\Omega/e_0,\quad
 J_r=|Y-y_* V|/\eta,\qquad P_r=|P|/\eta .
\]
These are bounded. In the reduced variables \(R,p,\alpha\)
the linearization at \(E_+\) has eigenvalues
\(-2,1,-1/2\pm i\sqrt{\rho^2-1/4}\), by (B1), (B6)
and the local implicit equations. The stable restriction is
diagonalizable, and along the exponentially convergent shot
the perturbation in stable coordinates is integrable. Variation
of constants on the stable manifold gives
\(Y,P,\delta\alpha=O(e^{-t/2})=O(\eta)\). Also \(H\) is bounded.
These estimates justify differentiating (6) at infinity, either
on the stable manifold or by taking limits of the differentiated
finite identities.

Propose positive caps \(n,j,v\) on \(N,J_r,P_r\) for each bin.
Normalize so the largest of \(|y_*|\) and the suprema divided
by their caps is one, counting empty bins as zero. The following
bounds improve every cap strictly.

In the formulas below we suppress the bin index on \(A_j,p_j,W_j\),
and write \(D_j\) for the bound on the action ratio as before.
The cut lies at radius at least \(3.625\) or \(3.75\), respectively,
by \(q_i^{-1}\le w\) and (7). Use the maximum cap \(j\) over
negative bins reaching at least that radius to set
\[
 y_0=w^{3/2}+\max j,\qquad y_i=\sqrt w\,y_0,\qquad
 n_i=(1.28\cdot12+.19)d\,y_i .
\]
These bound \(|Y_i|/\eta_i,\ |Y_i|,\ N(i)\), respectively,
using (2), \(H_i=0\), and \(1.11\cdot1.15<1.28\).

In chronological order compute the following quantities on each
bin, where a sum with subscript \(\le t\) includes all bins through
the current one.
\[
 \begin{aligned}
 U_y&=\beta^3+j,\quad H_u=\sum_{\le t} L_\eta U_y,\qquad
 U_a=1.15e(n+D_j H_u/2),\\
 f&=.22U_a+.31v+(.31p+.035A)U_y,\\
 g&=pU_y+W(.66U_a+.25v+.15W U_y),\\
 C_*&=.44L_W n+D_j[L_\eta(.36v+.26W U_y)+.11L_W H_u],\\
 I_*'&=.1875 D_j L_\eta(R_u U_y+f)+C_*,
                    \qquad R_u=s\tanh(sb').
 \end{aligned}
\]
Here \(U_y,H_u,U_a\) bound \(|Y|/\eta,|H|,B_a/\eta\) by
\(V=\eta^4\) and variation of the shear. By (4), \(f,g\)
bound \(|\delta F|/\eta\) and \(|pY-\delta z|/\eta\).
The bin integrals of \(\|\delta C\|_\Omega/e_0\) and of the
total forcing of \((\delta X,\delta Z)/e_0\) are bounded by
\(C_*\) and \(I_*'\), respectively. The last uses
\(2\delta D=-RY+\delta F\) and \(1.04/(2\rho)<.1875\).

The checker computes new caps as follows.

* Propagate \(J_r\) **outwards** from zero with initial bound zero
  and source \(f\), using \(Y'+2RY=\delta F\).
* Propagate \(P_r\) **inwards** with source \(g\), using
  \(P'=RP+pY-\delta z\). From the negative side, allow entry
  \(3p_*y_0\) in any possible initial bin. From the positive
  side use boundedness at infinity.
* In both propagations the homogeneous factor after division by
  \(\eta\) is the smaller \(q\) divided by the larger, raised
  to \(3/2\). Across a full bin this is at most
  \((\beta(b')/\beta(a))^3\). Multiply the incoming endpoint
  bound by this factor, take the maximum with any new entry,
  then add \(\Delta\) times the source. For a whole-bin cap omit
  the contraction. In the tail take the maximum of the entry
  and .71 times the source, since
  \(1/(1.5r\tanh(8r))<.71\).
* Propagate \(N\) forwards, starting from \(n_i\) on the negative
  half and the negative bin cap at zero on the positive half.
  Add to the starting bound the cumulative sum of \(I_*'\)
  in that half, then multiply the whole expression by \(1.07\).
  This bounds the linear propagator on any subinterval by §2
  since \(\int W\le M+1.15de\cdot2.84/.93\) on each half.

Starting from zero arrays, 30 iterations followed by multiplication
by \(1.015\) and addition of \(10^{-7}\) propose the caps.
Only the ensuing strict comparison is used as a proof.
The checker verifies all three strict inequalities on all
1,026 bins of each grid. Therefore \(|y_*|=1\). Orient the
variation so \(y_*=1\).

## 5. Varying the angular integral

All bounds here divide by \(e_0^2\). The variation of \(V\)
in the first integral on the second line of (6) gives a negative
contribution. To bound its magnitude from below set
\[
 H_l=\max(0,(1\pm\tanh(s\tau)-w^2)/s)-\sum_{\le t} L_\eta j .
\]
Use the minus sign and the outer bin radius on the negative side,
the plus sign and the inner radius on the positive side.
Indeed \(H=\int_i^t V+\int_i^t(Y-V)\), and (7) applies to \(V\).
On a missing or partly covered negative bin the maximum term
is zero because \(1-\tanh(s|i|)\le w^2\). Thus a lower bound on
the **negative of** the contribution, valid also in those bins, is
\[
 \mathcal L=2\sum\left[
 V_l (H_l)_+(1-.022 W)/D_j^2
       -1.10V_u(-H_l)_+D_j^2\right].
\]
All sums without subscript include all bins on both sides.
Upper bounds for the absolute values of the remaining terms of
\(2\delta I/e_0^2\) are
\[
 \begin{aligned}
 \mathcal X&=2\cdot1.10\sum D_j n V_u,\\
 \mathcal T&=.069\sum D_j^2(3R_u U_y+f)\beta V_u,\\
 \mathcal E&=.40\sum\big[D_j C_* \beta^4+
                 .26W D_j(n+2D_j H_u)V_u\big],\\
 \mathcal B&=.40w^2 d n_i .
 \end{aligned}
\]
These correspond to varying \(X,Z\), varying \(\Theta\),
varying the error integral and varying the endpoint term.
Use \(2\rho^2\delta\Theta=3RY-\delta F\),
\(1.04^2/(2\rho^2)<.069\) and \(1.04^2/\rho<.40\).

For the weight variation set
\[
 \begin{aligned}
 L_\delta&=\beta(1.07 U_a+.27v+.29W U_y),\\
 B_\delta&=1.05\big(.08 L_\delta+.05\cdot.41y_i+
                      .053\sum_{\le t}L_\eta v+.004M\big),\\
 B_1&=1.05\big(.08(.97A+.22p)+.05\cdot.055+.053M\big),\\
 T_u^*&=1.03D_j,\qquad T_\delta^*=1.03n+.19D_j\beta U_y .
 \end{aligned}
\]
By (4) and (2), \(|l_i|<.055,\ |\delta l_i|\le.41y_i\) and
\(|\delta l|\le L_\delta\). The checker verifies \(L_\delta<1\)
on every bin. Differentiating the
[logarithm of the weight](D_ENLARGED.md#weight-and-angular-integral)
gives \(|\delta B|\le B_\delta,\ |B-1|\le B_1\).
Use \(h|\partial_l(c_2^2)|/3\le.004\) in the integral term.
The last two quantities bound \(|T_0|/e_0,|\delta T_0|/e_0\).
Hence \(|\delta J_1|/e_0^2\) is bounded by
\[
 \mathcal J=\sum V_u\big[
 B_\delta(T_u^*)^2+
     2 B_1(H_u(T_u^*)^2+T_u^* T_\delta^*)\big].
\]
Finally, \(|\delta(6\sigma^2p_i/q_i)|/e_0^2\) is at most
\(\mathcal P=6y_i\cdot1.05\,\mathrm{hi}\), by (2) and (6),
using the formula for \(\mathrm{hi}\) with the current grid.

The strict test in the checker gives
\[
 \mathcal L-\mathcal X-\mathcal T-\mathcal E-\mathcal B
                  -2\mathcal J-\mathcal P>.12 .
\]
The computed lower bounds, rounded down, are .1747 and .1392
in the order of the two grids. This contradicts the differentiated
equality in (6) and proves the theorem.

## Replay

The [scalar checks](d_next.py) use exact rationals with the
square-root and exponential enclosures of [the bridge](d_bridge.py).
The [interval checks](d_next.cpp) inherit the arithmetic assumptions
of [the positive-end checker](MID_CONE.md#4-verification-details),
including IEEE binary64, round-to-nearest, correctly rounded basic
operations and square root, no fast arithmetic or contraction,
and assertions enabled. Only dyadic mesh points are used.
The comparison functions are evaluated by repeated multiplication
of enclosures for \(\exp(-r/64)\) and \(\exp(-s/64)\) using
a Taylor polynomial through degree 12, with remainder below
\(2^{-40}\). Floating-point numbers proposed as caps are treated
as exact dyadic rationals in the final interval comparisons.

```sh
python3 -B d_next.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math d_next.cpp -o /tmp/d_next
/tmp/d_next
```
