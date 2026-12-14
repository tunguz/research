# A stronger negative-end test in the intermediate angular range

Use the scaled equations, notation and time of
[the uniform block estimates, §§1 and 3](ADS_UNIFORM_BLOCKS.md),
including \(k^2=h=(3m-1)/2,\ R=(\log\sqrt Q)',\
u=h^{-1}\log(G^3L/(m^3 L_0)),\ p=u',\ l=(L-L_0)/h\).
In particular \(\alpha=(X_a,Y_a)\) is the two-component oscillator
vanishing on the affine solutions, and \(A=|\alpha|\).
All variations fix \(m\). The norm on pairs is Euclidean.

**Theorem.** Let \(.42\le m\le.45\). Consider any nonconstant
regular cap tending to \(E_+\). Suppose at a finite cut \(i\)
\[
 \begin{gathered}
 -1.1\le R_i\le-.8,\qquad |u_i|\le1/4,\qquad |l_i|\le1/8,\\
 0<p_i\le.006,\quad A_i\le.01\sqrt{p_i},\qquad
                         A_i\sqrt{p_i}\le .00002.                \tag{1}
 \end{gathered}
\]
Then a variational field with
\[
 Y_i=\delta R_i\ne0,\qquad
 |\delta p_i|\le3p_i |Y_i|,\qquad
                    |\delta\alpha_i|\le2 A_i |Y_i|             \tag{2}
\]
is transverse to the stable manifold.

The allowance for \(p_i\) grows by a factor of 12,000 over
[the earlier negative-end test](ADS_UNIFORM_BLOCKS.md#1-scaling-and-the-two-tests).
The last two constraints in (2) are tighter. A test in just one
initial direction suffices for a nonzero planar gradient. To exclude
a stationary point of [the projected count](D_TURNS.md), the
direction must specifically hold \(c\) fixed. This is a sufficient
test, outside Lean. Run `python3 -B d_bridge.py` to replay the
[rational estimates](d_bridge.py).

The main changes are to stop the incoming comparison at a ratio
depending on the entering angular amplitude, vary the oscillator
in a frequency norm depending on the actual \(R\), and bound
\(\delta p\) **forwards** up to the zero of \(R\), then backwards
from infinity. This avoids paying for the length of the delay.

## 1. A rough enclosure

In this proof equations numbered with a prefix B refer to
[the earlier estimates](ADS_UNIFORM_BLOCKS.md).
We use
\[
 k<.419,\quad h\le.175,\quad 1.095<\sigma<1.15,\quad
 \rho>2.61,\quad L_0\in[1.1,1.16],\quad J_0\le.32.
\]
As there \(p>0,\ u\le0\), and \(\int_i^\infty p=|u_i|\).
We have \(A>0\) by the affine exclusion in that argument.
Let \(T=4Rp-2z-4u\), with \(3z=hp^2+kpb+b^2\).

At the cut, (B4) and (B7) give
\[
 |b_i|\le.94A_i+.05p_i,\qquad
 |l_i|\le1.01A_i+.07p_i+.18|u_i|.
\]
Indeed \(|l|\le|a|+\max(J)|u|/2\) by integrating
\(a_l=1+J/(2L),\ a_u=J/2\), using the maximum over the rectangle
from the origin. In \(a=X_a+k^3pb+2kR(y-b)\) use
\(y-b=(hlb+2(L-1)kp)/D_0,\ D_0=L_0+2,\ y=Y_a/\sigma\).
Then \(b_i^2+1.3 l_i^2\le.001 p_i+.085u_i^2\).
Apply \(4|u|=-4Rp+2z+T\), with \(2z\le hp^2+b^2\)
and (B4) twice, first obtaining \(|u_i|\le1.21p_i\), then
\(|u_i|\le1.12p_i\le.00672\).

Continue while \(|l|\le.5,\ R\le1.2\). On this box
\[
 T\ge.4l^2-u^2,\qquad
 |F|\le.235(|u|+|l|)\le.12 .
\]
For \(T\), (B4)'s formula gives \(T_{ll}\ge1.25 e^{-.175\cdot.00672}/1.08^3>.98\)
relative to its center bound. Also \(|T_{ul}|\le.35\) by
\(J\le.35,\ G\le.463,\ L>1\). For \(F=3(G-m)/(2h)\),
use \(F_u=G/2,\ F_l=-G/(2L)\). Since \(p'\le1.2p\),
\(p\le(1+1.2\cdot1.12)p_i\). The inequality
\[
 .4l^2+b^2/2\le4Rp+4|u|+u^2
\]
prevents exit at \(|l|=.5\), and \(R'=1+F-R^2\) prevents the
other exit. Thus \(|R|\le1.07\) by comparison and the positive
limit, and \(p\le(1+1.07\cdot1.12)p_i<.014\).
There is just one zero of \(R\). Translate it to time zero and
normalize \(q=\mathrm{const}\cdot\sqrt Q\) to be one there.
On either side, with \(r=|t|\),
\[
 .93\tanh(.93r)\le |R|\le1.07\tanh(1.07r).
\]
More generally if \(|F|\le f<1\) throughout, the two rates may be
replaced by \(\sqrt{1\mp f}\). This also compares \(q\) to the two
corresponding hyperbolic cosines, including ratios taken outwards
on each side.

## 2. The frequency norm

Put \(W=A+p\). On the part where \(A\le.08\), we have
\[
 \begin{aligned}
 |b|&\le.93A+.05p,& |l|&\le1.02 A+.27p,\\
 |u|&\le1.09p+.63 A^2,& |F|&\le.24A+.31p.                     \tag{3}
 \end{aligned}
\]
For details, first use \(|b|\le.95 A+.07p\) by (B7). In the
formula for \(a\) above this gives
\(|l|\le1.006 A+.071p+.18|u|<.085\) by absorption.
Now (B4) applies. Square the last two preliminary bounds using
\(l^2\le1.114 A^2+.112p^2+.72u^2,\ b^2\le A^2+.054p^2\)
and repeat the \(4|u|\) estimate from §1. This proves (3) by
(B7) and \(|F_u|\le.227,\ |F_l|\le.21\) on the smaller box.

Use (B6) as a matrix equation
\[
 \alpha'=\begin{pmatrix}0&\rho\\-\rho&-R\end{pmatrix}\alpha+
       \mathcal E\alpha,\qquad
 \mathcal E\alpha=(f_0,\sigma g_0),\quad
 \begin{cases}
 g_0=-kl(X_a+2kRy)/D_0-k(kp-b)y/3,\\
 f_0=-2k(Fy+R g_0).
 \end{cases}
\]
In \(\mathcal E\) the coefficients include \(b\). The \(g_0\)
row has norm at most \(.31 A+.12p\) since the row for
\(X_a+2kRy\) has norm at most \(1.31\). Thus
\(\|\mathcal E\|\le .69W\). Also \(|\zeta|\le.18W\) for the
coefficient in (B7).

As in (B11)–(B12), use the sheared variables, now with a
frequency depending on \(R\),
\[
 \begin{gathered}
 X=\sqrt q X_a,\quad Z=\sqrt q(Y_a+R X_a/(2\rho)),\quad
 C=(F_1,F_2)=\sqrt q(f_0,\sigma g_0+R f_0/(2\rho)),\\
 D=R'/2+R^2/4,\quad
 \Omega^2=1-(1/2-R^2/4)/\rho^2,\quad E^2=Z^2+\Omega^2 X^2.
 \end{gathered}
\]
Then \(X'=\rho Z+F_1,\ Z'=(-\rho+D/\rho)X+F_2\) and
\(D=1/2-R^2/4+F/2\). By \(1\ge\Omega^2>.926\) and the shear
of size \(\le.206\),
\[
 E\le1.13\sqrt q A,\quad \sqrt q A\le1.17E,\quad
 |(X,Z)|\le1.05E,\quad \sqrt q |Y_a|\le1.03E,\quad
 |C|\le1.13\sqrt q\cdot.69 WA .
\]
For any two times on one interval with \(A\le.08\),
\[
          E(t_2)/E(t_1)\le
       \exp\!\left(.038+1.12\int_{\min t_j}^{\max t_j} W\right).        \tag{4}
\]
Indeed the log derivative costs at most
\(1.13\cdot1.17\cdot.69W+1.05|F|/(4\rho)\) apart from the
frequency term. Either the positive or the negative variation of
\(\log\Omega\) is at most \(.038+.043\int|F|\). Its derivative
in \(R\) is bounded by .043. Within \([-1,1]\) the decrease
of \(R\) costs at most \(\int |F|\), so one traversal pays at
most \(\log(\Omega(1)/\Omega(0))<.022\) per sign, plus that
backtracking cost. Outside, increases of \(R\) cost at most
\(\int |F|\) there, and any excursion past either endpoint
returns through the same endpoint. For the negative end this
uses \(R(0)=0\) and for the positive end \(R\to1\).
For a subinterval that starts or ends outside \([-1,1]\), add
a possible incomplete traversal from \(1\) to \(1.07\) in
absolute value on each end, costing at most
\(2\cdot.07\cdot.043\). This still fits .038.
The estimate holds as well for the forward linear propagator
of the sheared system with the source \(C\) removed.

## 3. Stopping the incoming comparison

Write \(\kappa=A_i/\sqrt{p_i}\), \(\epsilon=A_i\sqrt{p_i}\).
On the negative half stop at \(q_i/q=1/\kappa\), or at time zero
if earlier. Throughout this segment
\[
                 A\le2 A_i\sqrt{q_i/q}\le2\sqrt\epsilon<.009 .
\]
Indeed under this bound \(\int A\le3.05\cdot.009\) by integrating
the bound backwards from the stop, since
\(q(s)/q(t)\ge\cosh(.93(t-s))\) for \(s\le t\le0\).
We have \(\int p\le.00672\), so (4) improves the factor 2
strictly. The same estimate by continuation works on the whole
half-line if \(q_i<1/\kappa\), with twice that integral allowance.

Otherwise, at the stop \(s\) we have \(p_s\le\epsilon\) by
monotonicity of \(p/q\), so \(|u_s|\le3.7\epsilon\) by (3).
On the entire remainder \(p\le5\epsilon\) as in §1 and
\(.4l^2+b^2/2\le37\epsilon\). This implies \(A\le.06\).
Indeed \(|a|\le1.175|l|+.175|u|\), and the corrections to \(X_a\)
and \(Y_a\) in the formulas above give
\(A\le1.86\sqrt{.4l^2+b^2/2}+.001\) on that set by
\(|l|\le.044,\ |b|\le.039\).
Consequently \(W\le.08\) everywhere. Apply (4) from zero,
using \(E(0)\le1.13\cdot.06\) and
\(q^{-1/2}\le\sqrt2 e^{-.93|t|/2}\). This gives
\(\int W\le.75\) and \(M=\sup E<\infty\).

## 4. Positive angular integral

Use the exact [angular identities (B12)](ADS_UNIFORM_BLOCKS.md#4-a-positive-angular-integral)
\[
 \begin{gathered}
 B=c_1^2 e^{\int_i^t\zeta},\quad c_1=D_0/(L+2),\quad
 V=q^{-2},\qquad T_0=Z-RX/(2\rho),\\
 I=\int V T_0^2,\qquad J_1=\int(B-1)V T_0^2,\quad
       3\sigma^2 p_i/q_i=I+J_1,\\
 2I=\int V(Z^2+\Theta X^2)
       -\int V(F_1Z+F_2X)/\rho - V_i X_i Z_i/\rho,\\
 \Theta=\Omega^2+(R^2-F)/(2\rho^2).
 \end{gathered}                                                 \tag{5}
\]
All unqualified integrals extend from \(i\) to infinity. The
frequency norm changes only the expression of \(\Theta\).
Suppose \(\int W\le L_*,\ W\le S_*\). Put
\[
 \begin{aligned}
 D_*&=e^{.038+1.12 L_*},\quad
 B_*=\frac{e^{.18L_*}}{(1-.07\cdot1.1 S_*)^2},\quad
 r_\pm=\sqrt{1\pm.31 S_*},\\
 w&=1.13\cdot.01 D_* \sqrt{1.03 B_*}.
 \end{aligned}
\]
Here \(B_*^{-1}\le B\le B_*\). Since
\(M/E_i\le D_*\) and
\(p_i/q_i\le1.03 B_* M^2\) by \(|T_0|\le1.03M\)
and \(\int V\le2/r_-\), we have \(1/q_i\le w\).
The lower comparison gives \(\int V\ge(2-w^2)/r_+\), using
\(q_i\le\cosh(r_+i)\) to bound the omitted tail. Thus
\(I\ge I_* M^2\), where
\[
 2I_*=\frac{(1-.039 S_*)(2-w^2)}{D_*^2 r_+}
                    -.48 S_*\frac2{r_-}-.25 w^2.
\]
Indeed \(\Theta/\Omega^2\in[1-.039S_*,1.12]\), and the error
integrand after removing \(V\) is bounded by
\(1.13\cdot1.17\cdot.69\cdot1.05 S_* M^2/\rho\).
Now \(q_i M^2\le3\cdot1.32 B_*p_i/I_*\). Multiply this by
\(M^2/q_i\le(1.13 D_* A_i)^2\) to obtain
\[
 M^2\le1.13 D_*\sqrt{3\cdot1.32 B_*/I_*}\,\epsilon,\qquad
 \int W\le1.17\cdot5.66 M/r_-+.00672 .
\]

The checker iterates these bounds with \(W\le1.17M+.014\).

| \(L_*\) | \(S_*\) | upper bound on \(M\) |
|---:|---:|---:|
| .75 | .08 | .0181 |
| .13 | .036 | .0083 |
| .063 | .024 | .0078 |
| .063 | .0155 | .008 |

For the last row use \(p\le.006\), already true up to time zero.
From time zero onwards use the first identity for \(I+J_1\)
starting at each time \(t\ge0\) and
\(q(t)\int_t^\infty V\le1/(q(t) r_-)\) to get \(p(t)\le M^2\).
Hence the third row implies the hypotheses of the fourth. Keep
these bounds for the remainder.
\[
 \begin{gathered}
 M\le.008,\quad q_i\ge75,\quad D_*\le1.115,\quad B_*\le1.014,\quad
 |R|\le1.01,\quad r_->.997,\quad \int V\le2.01,\\
 \|R-R_c\|_\infty\le.006,\quad
 \|R-R_c\|_1\le.023,\quad e^{-.023}\le q/q_c\le e^{.023},
 \quad R_c=\tanh t,\quad q_c=\cosh t .
 \end{gathered}                                                 \tag{6}
\]
Indeed use the kernel of (B11)'s proof for
\(r=R-R_c,\ r'+2R_c r=F-r^2,\ r(0)=0\). Its two integral
bounds are one. Apply continuation to the sup bound, then
integrate using \(\int |F|\le.31 L_*\).

## 5. Variations

Assume now the variation in (2) is tangent to the stable manifold,
so the field decays exponentially. Put \(P=\delta p,\ Y=\delta R,\)
\(\Delta=|\delta\alpha|\). We use the estimates
\[
 \begin{aligned}
 |\delta l|&\le1.04\Delta+.27|P|+(.26p+.07A^2)|Y|,\\
 |\delta F|&\le.26\Delta+.32|P|+(.32p+.02A^2)|Y|,\\
 |\delta z|&\le W(.3|P|+.75\Delta+.04 W|Y|),\\
 \|\delta\mathcal E\|&\le.65\Delta+.45|P|+.60 W|Y|,\\
 |\delta\zeta|&\le.25(\Delta+|P|)+.2W|\delta l|,
 \qquad |\delta\log c_1|\le.07|\delta l|.                      \tag{7}
 \end{aligned}
\]
For details use the implicit differentiation in
[the variations (B10)](ADS_UNIFORM_BLOCKS.md#variations-of-the-error-terms).
Equation (B7) first gives
\[
 |\delta b|\le.93\Delta+.05|P|+.06W|\delta l|,
 \quad |\delta(y-b)|\le.058|l|\Delta+.05|P|+.06W|\delta l|.
\]
Thus \(|\delta z|\le W(.17|P|+.60\Delta+.038 W|\delta l|)\).
By (B4), \(|T_u|\le.018,\ |T_l|\le1.68W\). Differentiating
\(X_a\) and \(4Rp-2z=4u+T\), respectively, gives
\[
 \begin{aligned}
 .999|\delta l|&\le1.003\Delta+.046|P|+.17|\delta u|
                                +(.05p+.06A^2)|Y|,\\
 |\delta u|&\le1.02(p|Y|+|P|)+.31W\Delta+.44W|\delta l| .
 \end{aligned}
\]
Substitute and absorb for (7), using the two partials of \(F\)
in (3)'s proof. The variation of the \(g_0\) coefficient row
is at most
\[
 G_* = .136(1.31|\delta l|+.77 |lY|)
                       +.14\cdot.915(.419|P|+|\delta b|).
\]
For the \(f_0\) row use
\(.838(.915|\delta F|+(.31A+.12p)|Y|+1.01G_*)\).
Combine the two row bounds in Euclidean norm after multiplying
the \(g_0\) row by \(\sigma\), separately for
\(\Delta,|P|,p|Y|,A|Y|\). This gives the matrix bound in
(7). The last bounds follow by differentiating (B7).

Vary at fixed time, keeping \(q_i\) fixed. Define
\[
 H=\delta\log q=\int_i^t Y,\quad y_*=Y(0),\quad
 N=\sup_t\sqrt{\Omega^2(\delta X)^2+(\delta Z)^2}/M,\quad
 j=\max(\|Y-y_*R_c'\|_\infty,\|Y-y_*R_c'\|_1).
\]
The norms are finite as in the proof of (B14). In particular
the sheared linear propagator is bounded by (4), the variation
of its coefficient \(D\) is integrable and the terms from
(7) have integrable coefficients. Normalize so the maximum of
\[
                 |y_*|,\quad N/.41,\quad j/.05,\quad
                                    |Y_i|/.008                 \tag{8}
\]
is one. We show the last three entries are strictly smaller.
We have \(\|Y\|_\infty\le1.05,\ \|Y\|_1,\|H\|_\infty\le2.05\),
and \(\|H-y_*(1+R_c)\|_\infty\le.0502\) by (6).
Varying the shear gives
\[
 \sqrt q\,\Delta\le1.17M (N+|H|/2+.20|Y|).
\]
Thus \(\|\Delta\|_\infty<.0155,\ \|\Delta\|_1<.056\).
For the latter integrate against \(q^{-1/2}\), using
\(\int_{\mathbb R} q_c^{-1/2}\le5.66\) and oddness of
\(R_c q_c^{-1/2}\) on the full line after bounding
\(|H|\le1+R_c+.0502\).

**Integrate \(P\) in opposite directions on the two halves.**
Since \(p/q\le p_i/q_i\), we have
\[
 \int p|Y|\le.006\cdot3.3/75+.00672j\le.00061
\]
by \(\int q R_c'\le e^{.023}\pi\). Integrate
\(P'=R P+pY-\delta z\) forward to zero and backward on
\([0,\infty)\). The absolute kernel before including \(\delta z\)
is the ratio \(q(t)/q(v)\le1\) from source time \(v\) to time \(t\)
nearer zero. Its integral in \(t\) is bounded by
\(\pi/(2r_-)<1.59\) by the ratio comparison of §1. Indeed
the ratio is at most \(1/\cosh(r_-(t-v))\).
By scalar Gronwall with (7) we obtain
\[
 \max(\|P\|_\infty,\|P\|_1/1.59)\le
 e^{.3L_*}\left(3p_i|Y_i|+\int p|Y|
       +.75 L_*\|\Delta\|_\infty+.04 S_*^2\|Y\|_1\right).
\]
Here the two halves use disjoint sources and only the negative
half has an initial cost. The checker substitutes the unrounded
bounds throughout, giving
\[
 \|P\|_\infty<.00153,\quad\|P\|_1<.00243,\qquad
 \|\delta F\|_\infty<.0071,\quad \|\delta F\|_1<.0161.
\]

For \(Y'+2RY=\delta F\), the response away from zero has
kernel \((q(v)/q(t))^2\) of integral at most \(1/r_-<1.02\)
in **either** variable by the same comparison. Thus
\[
 |Y_i|\le q_i^{-2}+1.02\|\delta F\|_\infty<.008,\qquad
 j\le1.02(\|\delta F\|_1+4\|r\|_\infty)<.05 ,
\]
using \(\delta F-2y_* r R_c'\) for the second source.
Consequently \(\|\delta D\|_1\le(1+j+.023\cdot1.05+
\|\delta F\|_1)/2<.546\), by \(2\delta D=-R Y+\delta F\).

**Vary the sheared angular system.** In varying \(C\), combine
the scale variation with the angular vector before estimating,
\[
 |\delta(\sqrt q\,\alpha)|\le1.17M(N+.20|Y|).
\]
Hence by the matrix bound in (7),
\[
 \begin{aligned}
 \|\delta C\|_1/M
 &\le1.13\cdot1.17\big[
 .69(L_* N+.20S_*\|Y\|_1)
 +.65\|\Delta\|_1+.45\|P\|_1+.60 S_*\|Y\|_1\big]\\
 &\hspace{12mm}+.20\cdot.69\cdot1.17 S_*\|Y\|_1<.109 .
 \end{aligned}
\]
The initial varied norm divided by \(M\) is at most
\(2.92 |Y_i|\) by (2) and \(H_i=0\). Since \(\Omega^2>.926\),
\(|X|/\rho\le1.04M/2.61<.40M\). Integrating with the
linear propagator in (4) gives
\[
 N\le1.115(2.92|Y_i|+.40\|\delta D\|_1+\|\delta C\|_1/M)<.41 .
\]
Thus (8) forces \(|y_*|=1\). Reverse the field if necessary so
\(y_*=1\).

## 6. Varying the integral

We now differentiate (5). The bounds above give integrable
majorants, or one can use truncated integrals as in the proof
of the earlier negative-end test. The following estimates are
in units of \(M^2\).

* The variation of \(V\) in the first integral of the second
  identity for \(2I\) is less than \(-2.84\). Use
  \(\delta V=-2HV,\ H\ge1+R_c-.0502,\)
  \(\int V(1+R_c)\ge(2-.001)e^{-.046}\), and
  \((1-.04 S_*)/1.115^2\le (Z^2+\Theta X^2)/M^2\le1.12\).
* Varying \(X,Z\) costs at most \(2\cdot1.12\cdot2.01N<1.85\).
  Also \(2\rho^2\delta\Theta=3RY-\delta F\) and
  \(\int|RY|\le1+j+(2+j)\|r\|_\infty\) using
  \(Y=y_*R_c'+(Y-y_*R_c')\) and
  \(\int|R_c R_c'|\le1\). The cost is below .26 by
  \(|X|\le1.05M\).
* The error integral costs less than
  \(.46(\|\delta C\|_1/M+1.13\cdot.71\cdot1.17 L_*
                   (2\|H\|_\infty+N))<.174\).
  The boundary term costs less than .002 using \(q_i\ge75\).
* Finally \(I/M^2<1.14\) by the second line for \(2I\) in (5).
  Differentiating \(B\) costs
  \[
   \|\delta B\|_\infty\le1.014\big[
     (.14+.2L_*)\|\delta l\|_\infty+
                    .25(\|\Delta\|_1+\|P\|_1)\big]<.018 .
  \]
  In \(\delta J_1\) the remaining cost is bounded by
  \[
   .014\left(2\|H\|_\infty I/M^2+
        2\sqrt{2.01 I/M^2}(1.05N+.23\|Y\|_\infty)\right)
  \]
  using \(|\delta T_0|\le(1.05N+.23\|Y\|_\infty)M\).
  This gives \(|\delta J_1|/M^2<.114\).

Therefore \(2\delta(I+J_1)/M^2\) is strictly below \(-.056\).
But the derivative of \(6\sigma^2p_i/q_i\) has magnitude
at most \(2\cdot3 |Y_i|\cdot1.014 I<.056 M^2\).
This contradiction proves the theorem.

