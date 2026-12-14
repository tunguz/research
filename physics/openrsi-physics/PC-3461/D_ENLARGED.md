# A larger fixed-direction exclusion at the affine double end

**Theorem.** Fix \(447/1024\le m\le449/1024\). On any nonconstant
regular stable shot in the box
\[
    |g-(1-2m)|\le4\cdot10^{-5},\qquad |G_{xx}(0)|\le10^{-5},
                                                               \tag{1}
\]
the derivative of the stable test at fixed \(m,c\) is nonzero.
Here \(x\) is unit inward volume, \(g=G(0)\), and \(c\) is the
[reciprocal direction](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
In particular the local \(J\)-discriminant order vanishes.

Both half widths are 40 times the uniform ones in
[the earlier transfer](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data).
The theorem is local to the double end. See also the
[small mode estimates](SMALL_MODE.md) for the complement.
The proof is computer-assisted and outside Lean.

## 1. The two cuts

Use [the bridge notation](D_BRIDGE.md), including
\(h=k^2=(3m-1)/2,\ \sigma^2=3-4m,\ \rho=\sigma/k,\)
\(R=(\log\sqrt Q)',\ p=u',\ \alpha=(X_a,Y_a),\ A=|\alpha|\).
Use \(P=\delta p,\ Y=\delta R\) for the fixed-\(m\) variation,
and \(W=A+p\). Equations with a B prefix below are from
[the uniform tests](ADS_UNIFORM_BLOCKS.md).
At either cut require
\[
  -1.1\le R_i\le-.8,\quad |u_i|\le.25,\quad |l_i|\le.125,
  \quad Y_i\ne0,\quad |P_i|\le3p_i|Y_i|.
\]
The two alternatives are

| Cut | \(p_i\) | \(A_i\sqrt{p_i}\) at most | \(\lvert\delta\alpha_i\rvert\) at most |
|---|---:|---:|---:|
| earlier | \([.10,.15]\) | .00025 | \(8A_i\lvert Y_i\rvert\) |
| later | .006 | .0004 | \(2A_i\lvert Y_i\rvert\) |

Either alternative on a nonconstant regular stable shot suffices
for transversality. The proof follows the sequence of estimates
in [the transfer](D_TRANSFER.md) and [the bridge](D_BRIDGE.md).
The main improvements are a bound on the nonlinear angular forcing
in the sheared norm, a closed expression for its integral weight
and separate linear response bounds on either side of \(R=0\).
This permits a twentyfold increase of the amplitude product at the
later cut. Section 6 reaches the earlier cut from (1).

## 2. From the earlier cut to the later one

As in the transfer \(u\le0,\ p>0,\ A>0\).
Here \(k<.398,\ h<.158,\ 1.116<\sigma<1.12,\ \rho>2.8\),
\(1.123<L_0<1.127,\ .246<J_0<.254\).
On \(|l|\le.125,\ |u|\le.25,\ |R|\le1.1,\ p\le.16\),
\[
 \begin{gathered}
 |F|\le.222|u|+.201|l|,\quad |b|\le.91 A+.038p,\quad
 |y-b|\le.051|l||b|+.038p,\\
 |l|\le.93 A+.04p+.13|u|.
 \end{gathered}                                                \tag{2}
\]
For the last bound use the exact formula
\(a=(1+J_0/(2L))l+\bar J u/2\), where \(\bar J\) averages
\(J(v,l)\) from \(v=0\) to \(v=u\).
Use \(J\le.27,\ G\le.443\) and the defining formula for \(X_a\).

Continue for \(-1.1\le R\le-.8,\ .006\le p\le.15,\ |l|\le.125,\)
\(A\sqrt p\le.0004\). Here \(A\le.0052,\ A\le.87p,\ A\le.067\sqrt p\).
The identity \(4|u|=2z+T-4Rp\) with (B4) and (2) gives
\[
 |u|\le1.23p,\quad |l|\le.93 A+.20p,\quad
 |F|\le.19 A+.32p,\quad z/p\le.02 .
\]
For the angular matrix of the bridge, the row for \(g_0\)
has norm at most
\(g_*=1.28k|l|/3.123+k(kp+|b|)/(3\sigma)\), so
\(\|\mathcal E\|\le.55 A+.34p\).
Use \(N_R(x,y)^2=x^2+y^2+(R/\rho)xy\), as in
[the earlier cut proof](D_TRANSFER.md#1-the-incoming-segment).
The same log derivative estimate holds with
\[
       D=.125|R'|+1.25(.55 A+.34p).
\]
Here \(\int p\le.15/.8\), \(\int |R'|\le.3+2\int|F|\),
and \(\int A\le.013\) by integrating the bound
\(.0004/\sqrt p\) backwards using \(p'/p\le-.8\).
Thus \(A\sqrt p\le1.25 A_i\sqrt{p_i}\exp(\int D)<.0004\).

The [lower exit argument](D_TRANSFER.md#the-lower-exit)
applies unchanged, with \(|b|\le.011\).
For the upper exit, continue from \(R=-.8\) towards \(R=.08\)
while \(p\le.16,\ A\le.03,\ A/\sqrt p\le.22,\ |l|\le.125\).
As in [the upper exit proof](D_TRANSFER.md#the-upper-exit),
\(R'>.91-R^2\) by (2), the duration is at most 1.75,
and \(p<.16\). Also \(|b|<.035,\ |l|<.125,\ z/p<.04\),
and \(\|\mathcal E\|<.11\) by the same row norm bound.
The integral of \((-R)_+\) is at most
\(\log(.91/.27)/2<.62\). Integrating the two log derivatives,
\[
 A\le.0052 e^{.62+.11\cdot1.75}<.03,\qquad
 A/\sqrt p\le.067e^{.93+.13\cdot1.75}<.22 .
\]
At the target \(4Rp=2z+T+4u\le.08p+2.6(.93A+.04p)^2<.32p\),
a contradiction. Hence the later cut is reached.

For clarity the tangent estimates use the cone
\[
      |P|\le3pY,\qquad
      S=N_R(\delta\alpha)/(Y N_R(\alpha))\le10,\qquad Y>0,
\]
reversing orientation if necessary. It gives
\(\Delta=|\delta\alpha|\le12.5 A Y\).
The table bounds variations in units of \(Y\).
It uses the two differentiated equations in (B10)'s proof.

| \(p\) at most | \(\lvert\delta l\rvert\) | \(\lvert\delta u\rvert\) | \(\lvert\delta F\rvert\) | \(\lVert\delta\mathcal E\rVert\) | \(D\) |
|---:|---:|---:|---:|---:|---:|
| .15 | .19 | .70 | .20 | .22 | .12 |
| .04 | .10 | .18 | .06 | .08 | .068 |

Concretely, take \(Y=1\), and bound \(\delta b,\delta(y-b)\)
by respectively
\(.91\Delta+.038|P|\) and \(.052|l|\Delta+.038|P|\), each
plus \(h(|b|+2kp)|\delta l|/3.103\).
Use \(3\delta z=(2hp+kb)P+(kp+2b)\delta b\).
First bound \(\delta u\) in terms of \(|\delta l|\) using
\(|T_u|\le1.1|u|+.6|l|,\ |T_l|\le.6|u|+1.6|l|\), then
substitute into the differentiated \(X_a\) equation and absorb.
For \(\delta\mathcal E\) use the bound for \(g_*\) with
the varied inputs in absolute value, adding
\(2k^2|l|/(3.123\sigma)\) for the varying row. The same estimates
give \(|\delta z|/p<.12\) using \(A/p\le.87\).

Thus \(Y'/Y\ge1.4\) and the \(P\) boundary points inward by
\(1+.12+3(.02-1.4)<0\). As in
[the tangent cone proof](D_TRANSFER.md#2-the-tangent-cone),
\[
       S'\le -(1.6-|\delta F|/Y-2D)S
                   +1.25(1+\|\delta\mathcal E\|/Y).
\]
This is at most \(-1.16 S+1.53\), preserving the cone.
The time to \(p=.04\) is at least .8 by \(-p'/p\le1.12\),
so \(S<5\) there. For at least 1.68 more time units the
bound is \(-1.4S+1.35\), yielding \(S<1.6\) at \(p=.006\).
This proves the later tangent hypotheses.

## 3. Local oscillator estimates for the later cut

The rough argument in [§1 of the bridge](D_BRIDGE.md#1-a-rough-enclosure)
applies with \(|u_i|<.007\). Indeed use \(1.23p_i\) once in
(2) and (B4) to obtain this stronger bound. The same continuation
gives \(|R|\le1.07,\ p\le.015\), one zero of \(R\), and the same
cosh comparison. Translate the zero to time zero and set
\(q(0)=1,\ q'/q=R\). While \(A\le.13\), (2) prevents
exit through \(|l|=.125\). Here
\[
 \begin{gathered}
 |u|\le1.08 p+.425 A^2,\quad |l|\le.94 A+.19p,\quad
 |F|\le.205 A+.29p,\\
 A^2\le2.9(2z+T)+.67u^2+.07p^2 .                            \tag{3}
 \end{gathered}
\]
Indeed \(.431<G<.443,\ .24<J<.264\).
From (B4) the Hessian bounds are \(T_{uu}<.56,\ |T_{ul}|<.06,\)
\(1.23<T_{ll}<1.41\). Hence
\(.57l^2-.1u^2\le T\le.32u^2+.8l^2\) and (2) proves the first
line as before. For the last line use \(2z\ge b^2/2\) and
\(A\le1.14\sqrt{l^2+b^2}+.132|u|+.056p\) from the formulas
for \(X_a,Y_a\).

Use the [sheared oscillator](D_BRIDGE.md#2-the-frequency-norm)
\[
 X=\sqrt q X_a,\quad Z=\sqrt q(Y_a+RX_a/(2\rho)),\quad
 \Omega^2=1-(1/2-R^2/4)/\rho^2,\qquad
 E^2=\Omega^2 X^2+Z^2 .
\]
For any pair let \(\lVert v\rVert_\Omega=|(\Omega v_1,v_2)|\).
Write \(C=\sqrt q(f_0,\sigma g_0+R f_0/(2\rho))\) as there.
In this section \(D=R'/2+R^2/4\). In a variation put
\[
 H=\delta\log q,\quad
 B_a=\left|\delta\alpha+(0,X_a Y/(2\rho))\right|.
\]
The following local estimates hold.
\[
 \begin{aligned}
 \lVert C\rVert_\Omega &\le.28 W E,\\
 \lVert\delta C\rVert_\Omega
 &\le .48 W\lVert(\delta X,\delta Z)\rVert_\Omega
    + E(.36|P|+.28W|Y|+.12W|H|),\\
 |\delta F|&\le.22 B_a+.31|P|+(.31p+.035 A)|Y|,\\
 |\delta l|&\le1.07 B_a+.27|P|+.29W|Y|,\\
 |\delta z|&\le W(.66 B_a+.25|P|+.15W|Y|).                  \tag{4}
 \end{aligned}
\]

### Verification of (4)

The [local checker](d_enlarged.cpp) uses the
[interval primitives of the positive cone](MID_CONE.md#4-verification-details).
Let \(n=A/W,\ (x,y_0)=\alpha/A\) on the unit circle.
Use interval variables for \(0\le n\le1\),
\(-1.071\le R\le1.071\), and the angle by four rational
quarter rotations. The program encloses \(p/W=1-n\) and
bounds \(W\) by \(A\le.13,\ p\le.015\). The normalized
\(u/W,l/W\) start in \([-2,2]\) by (3). Refine five times,
using (B7), the formula for \(l\) in (2)'s proof and
\(u=Rp-z/2-T/4\). For \(T/W\) use nonnegativity and Taylor's
upper bound with the absolute Hessian entries \(1.1,.1,1.6\).
Bound \(F/W\) by integrating its gradient to the origin.

For the variations take the two unit directions in \(\alpha\),
then the \(p\) direction, and finally the \(R\) direction holding
\((X_a,Y_a+R X_a/(2\rho))\) fixed. In the last direction the
change of \(Y_a\) is \(-X_a/(2\rho)\). Solve the same two
differentiated equations as in §2, now without taking absolute
values until the end, dividing the fourth column for \(l,u,F\)
by \(W\) and all columns for \(z\) by one additional \(W\).
This gives the last three lines of (4).

For the first two lines, divide \(C\) by \(\sqrt q AW\).
For its first two directional derivatives at fixed \(q\) divide
by \(\sqrt q W\), for the third by \(\sqrt q A\) and for the
fourth by \(\sqrt q AW\). All these expressions are regular on
the closed parameter box. The coefficient .48 is checked by
the largest singular value of the first two columns composed
with the inverse shear and scaled by the norm weights.
The coefficients .36 and .28 use the third and fourth columns.
For the last coefficient subtract the first two normalized
columns applied to \((x,y_0)\) from the normalized forcing.
This is the coefficient of \(H/2\), by varying \(\sqrt q\) at
fixed \(X,Z,R,p\). The three vector bounds use
\(E/(\sqrt q A)\) as the reference norm. Both \(\Omega\)
and the normalization factors here are applied **after**
differentiation. Subdivision in \(n,R\) and the circle parameter
gives 18,411 accepted boxes.

## 4. Bounds on the whole half-line

Since \(\Omega^2>.936\) and the shear is at most .192,
\[
 E\le1.11\sqrt q A,\quad \sqrt q A\le1.15 E,\quad
 |(X,Z)|\le1.04E,\quad |Z-RX/(2\rho)|\le1.03 E.
\]
For any two times while \(A\le.13\), (4) gives
\[
 E(t_2)/E(t_1)\le\exp\left(.024+.33\int W\right),           \tag{5}
\]
integrating over the span of the two times. Indeed the frequency
term costs at most \(.024+.037\int |F|\) per sign by the
one-traversal and backtracking argument in
[the bridge](D_BRIDGE.md#2-the-frequency-norm). The remaining
terms cost \(.28 W+1.04|F|/(4\rho)\) per unit time. The bound
also holds for the linear propagator with \(C\) removed.

Set \(\epsilon=A_i\sqrt{p_i},\ \kappa=\epsilon/p_i\).
On the negative half, stop at \(q_i/q=1.5/\kappa\), or at
time zero if earlier. By (5)
\[
        A\le1.5 A_i\sqrt{q_i/q}\le1.5\sqrt{1.5\epsilon}<.037 .
\]
Indeed under this bound \(\int A\le3.05\cdot.037\) by integrating
backwards, using \(2\sqrt{2}/.93<3.05\). Also
\(\int p\le.007\), improving the factor 1.5.
If the indicated ratio was reached, then at the stop
\(p_s\le\epsilon/1.5\) and \(|u_s|\le2.16\epsilon\) by (3).
After it, \(p\le p_s+1.07(|u_s|-|u|)\). Thus
\(Rp+|u|\le1.07p_s+1.07^2 |u_s|\), and the last inequality
of (3) prevents exit at \(A=.13\). At time zero it gives
\(E(0)\le A(0)<.101\) since \(R=0\). If time zero came first,
\(E(0)<.037\), and the next estimate directly prevents the
positive-side exit.

Write \(e=E(0)\), with \(d\) an upper bound for (5) on
each half separately. Using \(q\ge\cosh(r_-t)\) and
\(\int_{0}^{\infty}q^{-1/2}\le2.84/r_-\), the test
\[
       \exp(.024+.33(2.84\cdot1.15 d e/r_-+.007))<d
\]
verifies \(d\) by continuation. Initially \(r_-=.93,\ d=1.25\).

### Weight and angular integral

Use (5) of [the bridge proof](D_BRIDGE.md#4-positive-angular-integral),
including \(I,J_1,\Theta,V=q^{-2}\) and \(B=c_1^2\exp(\int_i^t\zeta)\).
By (B7) there is an exact simplification
\[
 \begin{aligned}
 3\zeta &= h(1-c_2^2)p+(1-2c_2)(\log L)',\\
 \log B &= f(L)-f(L_0)-g(L_i)+g(L_0)+\tfrac h3\int_i^t(1-c_2^2)p,\\
 f(L)&=\log L-4\log(L+2),\qquad g(L)=\log L-2\log(L+2).
 \end{aligned}                                                \tag{6}
\]
Thus \(1/1.015\le B\le1.015\) by
\(h|f'|\le.067,\ h|g'|\le.045\).

For clarity let \(s\) bound \(W\), with comparison rates
\(r_-,r_+\) as in [the rough enclosure](D_BRIDGE.md#1-a-rough-enclosure).
We have
\[
  p_i/q_i\le.63 d^2 e^2,\qquad
  q_i^{-1}\le w=1.11\sqrt{.63}\,d^2/15,
\]
by \(3\sigma^2 p_i/q_i=I+J_1\), \(\int V\le2/r_-\),
\(e\le1.11 d\sqrt{q_i}A_i\) and \(\kappa\le1/15\).
Using the averaged identity for \(2I\) in the same proof,
\(I\ge I_* e^2\), where
\[
 2 I_* = (1-.022s)(2-w^2)/(r_+ d^2)
                       -.11 s d^2\cdot 2/r_- -.20 w^2 d^2.
\]
Here \(\Theta/\Omega^2\ge1-.022s\), the error integrand after
removing \(V\) has magnitude at most
\(1.04^2\cdot .28 s d^2 e^2/\rho\), and the boundary uses
\(|XZ|\le1.04^2 E^2/2\).
As in the bridge, multiply the resulting bound on \(q_i e^2\)
by \(e^2/q_i\le(1.11dA_i)^2\) to get
\[
        e^2\le1.11d\sqrt{3\cdot1.254\cdot1.015/I_*}\,\epsilon .
\]
This gives the following iteration.

| Starting bound on \(e\) | \(d\) | \(s\) | \(r_-\) | \(r_+\) | New bound on \(e\) |
|---:|---:|---:|---:|---:|---:|
| .101 | 1.25 | .145 | .93 | 1.07 | .047 |
| .047 | 1.11 | .080 | .98 | 1.02 | .034 |
| .034 | 1.09 | .049 | .99 | 1.01 | .034 |

Use each previous \(r_-\) when verifying the next \(d\).
The last row uses \(p\le.006\) on the negative half and
\(p\le.63(de)^2\) on the positive half by starting (6) at any
positive time \(t\) and using
\(q(t)\int_t^\infty V\le1/(q(t)r_-)\). For the last row keep
\[
 \int_\pm W\le.13,\quad q_i^{-1}\le.075,\quad
 \|R-R_c\|_\infty\le.011,\quad
 \int_\pm|R-R_c|\le.03,\qquad R_c=\tanh t.
\]
Here \(\int_-,\int_+\) denote the two halves from \(i\) to
zero and from zero to infinity. The last two inequalities
use the kernel of the bridge applied to
\((R-R_c)'+2R_c(R-R_c)=F-(R-R_c)^2\).

## 5. Linear response

Assume tangency. As in the bridge, hold \(q_i\) fixed, so
\(H=\int_i^t Y\). Use the finite norms
\[
 N_\pm=\sup_\pm\lVert(\delta X,\delta Z)\rVert_\Omega/e,
 \quad y_*=Y(0),\qquad
 j_\pm=\max_{b=1,\infty}\lVert Y-y_*R_c'\rVert_{L^b(\pm)} .
\]
The finiteness follows as in [§5 of the bridge](D_BRIDGE.md#5-variations)
using (4)–(5). Normalize the maximum of
\[
 |y_*|,\quad N_-/.25,\quad N_+/.525,\quad j_-/.04,\quad
                  j_+/.075,\quad |Y_i|/.018
\]
to one. We show all but the first have strict slack.

The [rational checker](d_enlarged.py) evaluates the following
bounds before rounding. In a half with caps \(n,j\) for
\(N_\pm,j_\pm\), set \(b=1+j,\ v_- = .04+.006,\ v_+=v_-+.075\),
\(u_-=1+v_-,\ u_+=2+v_+\), and take \(v,u\) from that half.
These are auxiliary bounds, distinct from the state variables.
Then
\[
 \|Y\|_1,\|Y\|_\infty\le b,\qquad
 |H-y_*(1+R_c)|\le v,\quad |H|\le u .
\]
Indeed \(1+R_c(i)\le e^{.06}/q_i^2\le.006\).
For the following formulas take \(e=.034,\ d=1.09,\ s=.049,\)
\(a=1.15de,\ L=.13,\ r=.99,\ p_*=.006\).
By varying the shear,
\[
 B_a\le D_u/\sqrt q,\qquad \int_\pm B_a\le D_l,\qquad
 \begin{aligned}
 D_u&=1.15e(n+du/2),\\
 D_l&=1.15e\left(2.84(n+dv/2)/r+d C_\pm\right),
 \end{aligned}
\]
with \(C_-=.35,\ C_+=2.84/r\). On the negative half use
\(\int_-(1+R_c)\le\log 2\). In estimates divided by the actual
\(E(0)\), always cancel this factor before using its upper bound.

Integrate \(P'=RP+pY-\delta z\) towards zero on either side as
in [the bridge proof](D_BRIDGE.md#5-variations). Bound
\(\int_\pm p|Y|\) by \(m_- = 1.65 p_*\cdot.075+.007j\) or
\(m_+=.63(de)^2 b\), respectively. On the first side use
\(p/q\le p_i/q_i\) and
\(\int_-q R_c'\le\pi e^{.03}/2\). Put \(y_-=.018,\ y_+=0\).
Then \(\|P\|_\infty\le P_u,\ \|P\|_1\le P_l\) with
\[
 \begin{aligned}
 P_u&=e^{.25L}\left(3p_* y_\pm+m_\pm+
               .66(1.60a+.007)D_u+.15s^2 b\right),\qquad
 P_l=1.60P_u.
 \end{aligned}
\]
Here use \(\int_\pm q^{-1}\le\pi/(2r)<1.60\) in
\(\int W B_a\). By (4) take the sup and integral bounds
\[
 F_u=.22D_u+.31P_u+(.31p_*+.035a)b,\quad
 F_l=.22D_l+.31P_l+.31m_\pm+.035ab
\]
for \(\delta F\). The kernel estimate for \(Y'+2RY=\delta F\)
gives \(j_\pm\le1.02(F_l+.022)\) and, on the negative half,
\(|Y_i|\le.075^2+1.02F_u\). Also
\[
 \begin{aligned}
 \int_\pm |\delta D|&\le D_l^*=(.5+j+.011b+F_l)/2,\\
 \int_\pm\lVert\delta C\rVert_\Omega/E(0)
     &\le C_l=.48Ln+d(.36P_l+.28 s b+.12 L u).
 \end{aligned}
\]
For the first use \(2\delta D=-RY+\delta F\).
By (5), \(N_\pm\le d(n_i+.375dD_l^*+C_l)\) with entering
values \(n_i=2.8d\cdot.018\) and \(n_i=.25\), respectively.
This uses \(H_i=0\) and the variation condition at the later cut.
The new bounds are
\[
   N_-<.242,\quad N_+<.510,\quad j_-<.037,\quad j_+<.070,
                  \qquad |Y_i|<.0175.
\]
Thus \(|y_*|=1\). Reverse the variation if necessary to have
\(y_*=1\).

### Strict variation of the angular integral

Differentiate the same identities as in
[§6 of the bridge](D_BRIDGE.md#6-varying-the-integral).
All costs here are in units of \(E(0)^2\). Write
\(x_l=(1-.022s)/d^2,\ x_u=1.10d^2,\)
\(n_v=(.25+.525)/r\), and let \(\Sigma\) sum bounds
over the two halves. These \(x_l,x_u\) bound
\((Z^2+\Theta X^2)/E(0)^2\) by the final row of §4.

* The variation of \(V=q^{-2}\) in the leading term of \(2I\)
  is at most \(-2(2-.075^2)x_l/1.01+
    2x_u(v_-+v_+)/r<-2.87\).
  Use \(V\ge\cosh(1.01t)^{-2}\) against \(1+R_c\),
  extending to both tails and subtracting the missing negative
  tail, whose integral is bounded by \(.075^2/1.01\).
* Varying \(X,Z\) costs at most \(2\cdot1.10d n_v<1.88\).
  For \(\Theta\) use \(2\rho^2\delta\Theta=3RY-\delta F\)
  and \(\int|RY|\le1+.115+2.115\cdot.011\).
  With \(|X|\le1.04d E(0)\) this costs less than .285.
* The error integral costs at most
  \(.40(d\Sigma C_l+.28ds(n_v+4du_+/r))<.122\).
  The boundary costs less than .001 by \(.40\cdot.075^2 d\cdot.25\).
* The same averaged formula gives \(I/E(0)^2<1.328\).
  From (6), \(|B-1|<.004\) by \(|l|<.043,\ |l_i|<.0061\).
  Bound \(\lvert\delta l\rvert\) on each half by
  \(l_*=1.07D_u+.27P_u+.29s b\). Then
  \[
   \|\delta B\|_\infty\le1.004\big[
     (.067+.004\cdot.007)\max l_*+.045l_{*,-}+.053\Sigma P_l\big]<.009.
  \]
  Here \(\lvert(c_2^2)_l\rvert h/3\le.004\) by direct
  differentiation. Use
  \(\lvert\delta(Z-RX/(2\rho))\rvert/E(0)\le1.03n+.19 d b\).
  Thus in addition to varying \(B\), the cost for \(J_1\) is
  bounded by
  \[
     .004\left(2u_+ I/E(0)^2+
        2\cdot1.03d(1.03(.25+.525)+.19d\cdot2.115)/r\right).
  \]
  With the unrounded estimates the total cost for \(J_1\)
  is below .046.

It follows that \(2\delta(I+J_1)/E(0)^2\) is below
\(-2.87+1.88+.285+.122+.001+2\cdot.046=-.490\).
But the derivative of \(6\sigma^2 p_i/q_i\) has magnitude
at most \(6\cdot.018\cdot1.004\cdot1.328 E(0)^2<.145E(0)^2\).
This contradiction proves both finite-cut tests.

## 6. From the axis to the earlier cut

Use [§3 of the previous transfer](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data)
for all variables in this section. In particular
\[
 a=3m-1,\quad d=g-(1-2m),\quad \lambda=G_{xx}(0),\quad
 \mu=(v-a^2+3ad)/a^2,\quad w=ax,\quad D=aQ .
\]
We give all modifications of that proof here.

The same normalization \(\delta\mu=1\) works with
\(|\delta\lambda|\le60|\lambda|\), now using a radius of
\(10^{-4}\) in \(h_i\) at fixed volume. The bounds on the
jet and the three partials still hold. In particular
\[
 \mu_c\le-.098/(5\cdot.15)+10(.6+5/4+2.3)\cdot.000011<-.12 .
\]
The [axis checker](d_enlarged_axis.cpp) verifies the same
initial inequalities except for the enlarged \(|\mu|\le.0006\).
Start the interval propagation at \(w=1/1024\), using
\[
 .997\le Y\le1,\quad -3.37\le W\le-3.28,\quad
 |\delta Y|\le.003,\qquad |\delta W|\le.06
\]
in the normalized scalar mode of that proof.
For the bootstrap, the four-integral formulas now give
\(.998w\le D\le1.001w,\ |\delta D|\le.002D\),
\(0<G<.17,\ |\delta G|<.16\). The same integral identity
for \(W\) and its derivative improve both intervals, and
integration of \(Y_w\) closes the bootstrap.

**Additional recentering.** Put \(\nu=\mu+4\lambda\).
Along the segment from the double end in \((d,\lambda)\)
apply the scalar mean value theorem to \(\mu\) as in the
previous proof. With the two coefficients taken at a common
intermediate point, this gives
\[
      d=-\frac{a^2 F_v}{N}\nu
        +\frac{4a^2 F_v-2gP_0}{N}\lambda .
\]
This is an enclosure formula for the values. The derivatives
still use the actual jet at the cut's axis. In the two expressions
for \(D,D_w\) in (5) of the previous proof, replace
\[
 \mu w^3+6\lambda H_4/a^3
     =\nu w^3+\lambda(6H_4/a^3-4w^3)
\]
and use its derivative in \(w\). This isolates a small
remainder near the final cut. Use exactly the interval transfer,
derivative enclosures, basis changes and threshold conversion
of that proof.

**Stopping tests.** A passing cell either satisfies the earlier
cut inequalities in §1, or fails a necessary condition for
stability. The three necessary conditions used are
\[
 \mathcal V=G^3L/(m^3L_0)\le1,\quad p\ge0,\quad
 R-\frac{3m}{2-m}\left(\frac{ap}4-\frac H2\right)>
    -\max\left(1,\left(\mathcal V\frac{GL}{mL_0}\right)^{-1/4}\right).
\]
Here \(H=(\log G)'\) in the scaled time of the cut. The last
condition follows from the [radial estimate](MID_RADIAL.md#1-a-bound-on-the-logarithmic-rate-of-approach-in-volume)
as in the lower exit proof, with \(hp+2kb=3hp-6H\) and
\(0<3m/(2-m)<1\).
A failed step or failure to reach a decision by \(w=1+1/128\)
requires subdivision. No cell is accepted from a solver failure.

The checker uses 16 equal bins of the angular band and a dyadic
cover in \(\nu\) starting with \([-2^{-11},2^{-11}]\),
verified to contain all possible values. Subintervals disjoint
from the original enclosure can be discarded. The step size is
dyadic, a power of two depending on the cell width multiplied by
the largest power of two below or equal to
\(\min(w,\max(1-w,1/256))\). The stopping tests are applied
on a subset of the mesh, and a moving cut is valid by tangency
of the flow to the stable manifold. Of 980 attempts, 167 cells
passed the earlier cut, 346 failed the volume or slope condition
and 409 failed the radial condition. The other attempts led to
subdivision. This proves (1).

## Replay

The numerical assumptions for the
[local coefficient checker](MID_CONE.md#4-verification-details)
and [axis transfer](D_TRANSFER.md#interval-propagation-and-replay)
are the same as for those earlier checks, including IEEE binary64,
round-to-nearest, correctly rounded elementary operations and square
root, no fast arithmetic or contraction, and assertions enabled.
The [rational estimates](d_enlarged.py) use the exponential and
square-root upper bounds from [the bridge checker](d_bridge.py).

```sh
python3 -B d_enlarged.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math d_enlarged.cpp -o /tmp/d_enlarged
/tmp/d_enlarged
c++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math d_enlarged_axis.cpp -o /tmp/d_enlarged_axis
/tmp/d_enlarged_axis
```
