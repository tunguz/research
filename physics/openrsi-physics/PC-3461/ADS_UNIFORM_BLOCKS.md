# Two uniform tests for transversality of stable caps

Use the notation of [the half-line test](TAIL_STABILIZATION.md)
and the upper homogeneous root \(m\). This note gives explicit
open tests at either end of the central passage. Their constants
apply on the **whole** range \(1/3<m\le1/2\), including the
zero-constant faces with \(J=0\). They are sufficient conditions
on a single finite cut of a solution tending to \(E_+\).
No uniform approach time is assumed. [Exact algebra checks](verify_ads_uniform_blocks.py) cover the differential identities and several numerical margins.

## 1. Scaling and the two tests

Put
\[
 k=\sqrt{(3m-1)/2},\quad h=k^2,\quad L_0=2(1-m),\quad
 J_0=2(1-2m),\quad \sigma=\sqrt{1+J_0},\quad \rho=\sigma/k .
\]
Thus \(0<k\le1/2,\ 1\le\sigma\le\sqrt{5/3},\ \rho\ge2\).
Write \(q=\sqrt Q,\ x_s=q,\ t=\sqrt2 k s\), with \(x\)
the volume coordinate. Primes denote \(t\)-derivatives. Set
\[
 \begin{aligned}
 L&=P/G,\quad J=K/(G^3 L^2),\qquad
 u=h^{-1}\log\frac{G^3 L}{m^3 L_0},\\
 R&=(\log q)',\quad p=u',\quad b=(\log L)'/k,\quad
 l=(L-L_0)/h,\quad j=(J-J_0)/h,\quad a=l-j/2,\\
 z&=(h p^2+kpb+b^2)/3,\qquad d=4Rp-2z.
 \end{aligned}
\]
The [energy and equations](TAIL_ZERO.md#1-complete-limiting-trajectories)
give
\[
 \begin{aligned}
 d&=(6G+L+J-4)/h^2,\qquad F=-(l+j)/4+hd/4,\\
 R'&=1-R^2+F,& p'&=Rp-z,\\
 a'&=\sigma^2 b/k+k(l+j/2)b+Jp/2,& b'&=-a/k-R b,\\
 j'&=-J(p+b/k),& l'&=L b/k .                            \tag{1}
 \end{aligned}
\]
In particular \(E_\pm\) have \(R=\pm1\) and \(u,p,a,b=0\).
We always assume that the cap tends to \(E_+\). Hence \(p/q\)
decreases to zero, so \(p\ge0,\ u\le0\). A nonconstant cap
has \(p>0\) by the equation for \(p\) and uniqueness. We test
a variational field \(\delta\) at **fixed \(m\)**. A field
tangent to the stable manifold must decay in (1).

**Positive-end test.** Write
\[
 c=J_0/(1+J_0),\qquad w=j+c a,\qquad
                  S(a,b)^2=a^2+\sigma^2 b^2+kR ab.
\]
Suppose
\[
 |R-1|\le0.1,\quad p\le0.08,\quad S(a,b)\le0.08,\quad
                   |u|\le1/4,\quad |l|\le1/8,               \tag{2}
\]
and
\[
 0<|\delta p|,\qquad
        \max(|\delta R|,|\delta w|,S(\delta a,\delta b))\le|\delta p| .
\]
Then the field is transverse to the stable manifold.

**Negative-end test.** Define \(D_0=L_0+2\), and
\[
 y=\frac{(L+2)b+2(L-1)kp}{D_0},\quad
 X_a=a-k^3p b-2kR(y-b),\quad Y_a=\sigma y,\quad
 \alpha=(X_a,Y_a),\qquad A=|\alpha|.
\]
Here and below \(|\cdot|\) on a pair is the Euclidean norm.
Suppose at some time \(i\)
\[
 \begin{gathered}
 -1.1\le R_i\le-0.8,\quad |u_i|\le1/4,\quad |l_i|\le1/8,\\
 0<p_i\le5\cdot 10^{-7},\qquad A_i\le0.0005\sqrt{p_i},         \tag{3}\\
 Y_i=\delta R_i\ne0,\quad |\delta p_i|\le20p_i|Y_i|,\qquad
                           |\delta\alpha_i|\le10 A_i|Y_i|.
 \end{gathered}
\]
Then the field is transverse to the stable manifold. In particular
the time until \(R\) becomes positive can be arbitrarily large.
The factors \(p_i,A_i\) on the right of the last two inequalities
are essential to this test.

### Elementary neighborhood bounds

In \(|u|\le1/4,\ |l|\le1/8\) write
\[
 G=m e^{hu/3}(1+h l/L_0)^{-1/3},\qquad
 J=J_0 e^{-hu}(1+h l/L_0)^{-1},\qquad d=4u+T(u,l).
\]
Then \(T\) vanishes to second order and
\[
 \begin{aligned}
 &0\le T_{uu}=2G/3+J\le1.1,\qquad
 |T_{ul}|=|J-2G/3|/L\le0.6,\\
 &1\le T_{ll}=(8G/3+2J)/L^2\le1.6,\\
 &0.4l^2-u^2\le T\le1.3(u^2+l^2),\qquad T\ge0.             \tag{4}
 \end{aligned}
\]
Indeed \(0.96m\le G\le1.04m,\ 0.90J_0\le J\le1.10J_0\),
\(31/32\le L/L_0\le33/32\). At the center the second
\(l\) derivative is \((3-4m)/(3(1-m)^2)\in[5/4,4/3]\).
Each of the two nonlinear terms in \(T\) is convex, being
an exponential of a convex function with nonnegative multiplier.
Also \(j_l=-J/L,\ j_u=-J\), so
\[
 |l|\le |a|+0.375|u|,\quad |j|\le0.76|l|+0.74|u|,\quad
                \max(|l+j|,|l+j/2|)\le|l|+0.74|u| .                       \tag{5}
\]

## 2. Proof of the positive-end test

In (2), \(|a|,|b|\le1.05 S\) by completing squares.
By (4) and \(4|u|=2z+T-4Rp\),
\[
 |u|\le\frac{h p^2+b^2+1.3l^2}{4-1.3/4}<0.009,\qquad
   |l|<0.088,\quad |j|<0.074.
\]
Use (4) again to obtain \(d<0.011\) and hence
\(p\le(d+h p^2+b^2)/(4R)<0.006\).
Also \(|F|<0.026\) and \(|R'|<0.24\).
Both boundary faces in \(R\) point strictly inwards.
For \(S\),
\[
 (S^2)'=-R S^2+kR'ab+
             (2a+kR b)(k(l+j/2)b+Jp/2).
\]
At \(S=0.08\) the right side is negative by
\(|2a+kR b|\le2S\), (5) and these bounds.
Hence the block persists by continuation, since \(u\le0,\ p\ge0\)
throughout on the stable cap.

Normalize \(\delta p=1\) at any point of the cone, reversing
sign if needed. The equation for \(p\) gives
\((\delta p)'>0.80\). Indeed
\[
 |\delta z|\le (2hp+k|b|)/3+(kp+2|b|)\cdot1.05/3<0.076.
\]
Also
\[
 |\delta j|\le1.42,\quad
 |\delta l+\delta j|
 =|(1-3c/2)\delta a+3\delta w/2|\le2.55,\qquad
 |\delta l+\delta j/2|\le2.05,\quad
 |\delta F|\le2.55/4+0.25(1.1+0.006+0.038)<0.93 .
\]
Thus the derivative of \(|\delta R|\) at its boundary is
negative. The equation
\[
           w'=-(1-c/2)Jp+k[c(l+j/2)-j]b
\]
gives \(|(\delta w)'|<0.75\), since
\(J\le J_0+0.074 k^2\le2/3\),
\((1-c/2)J\le0.56\) and
\(|c(\delta l+\delta j/2)-\delta j|\le2.44\).
Finally at \(S(\delta a,\delta b)=1\) its derivative is bounded above by
\[
 -0.45+0.07+
 k\big(|l+j/2|\cdot1.05+2.55 |b|\big)
            +J/2+h|\delta j|p/2+\sigma |b|<0.40 .
\]
This follows from the same energy identity with the two source
terms in the varied \(a,b\) equations. The cone is invariant
and \(|\delta p|\) grows exponentially. This proves the test.


## 3. Oscillator at the negative end

The remainder proves (3). The special angular coordinates
remove all forcing when both angular components vanish.
Put \(V=(kp-b)/3\) and
\[
 g=-\frac{kl}{D_0}(X_a+2kRy)-kV y,\qquad
 f=-2k(Fy+Rg),\qquad \eta=(f,\sigma g).
\]
Directly from (1),
\[
 X_a'=\rho Y_a+f,\qquad
 Y_a'=-\rho X_a-R Y_a+\sigma g .                            \tag{6}
\]
For example, the quantities \(B=(X_a+2kRy)/3,\ C=D_0 y/3\)
obey \(B'=C/(2k)-2RB,\ C'=-(L+2)B/k+(R-kV)C\).
These are the affine-vanishing modes, with
\(B=QG_{xx}/(2k^2G)\). In particular \(A>0\) on the present
trajectory. Otherwise \(G\) would be affine on an infinite
volume interval and have a finite limit, giving a constant
solution, contrary to \(p_i>0\).
For use in the \(p\) equation write
\[
 c_1=D_0/(L+2),\qquad c_2=2(L-1)/(L+2),\qquad
 b=c_1 y-c_2kp,\quad z=c_1^2 Y_a^2/(3\sigma^2)+\zeta p ,
\]
\[
              3\zeta=h(1-c_2+c_2^2)p+k c_1(1-2c_2)y .       \tag{7}
\]

### Bounds independent of the delay

First, \(|u_i|\le1.3p_i\). In fact (3) and the formulas for
\(b,X_a\) show
\[
 |b_i|\le1.02 A_i+0.14p_i,\qquad
 |l_i|\le1.01 A_i+0.16p_i+0.39|u_i| .
\]
For the second use \(y-b=(hl b+2(L-1)kp)/D_0\)
and (5). Apply (4) to
\(4|u_i|\le4.4p_i+h p_i^2+b_i^2+1.3(u_i^2+l_i^2)\)
to get the claim. Hence \(\int_i^\infty p\le1.3p_i\).

Continue inside \(|l|\le1/8,\ R\le1.2\), without imposing
a lower bound on \(R\). Here \(p'\le1.2p\) gives
\(p\le2.56p_i\) by integration. As \(T+2z=4Rp-4u\), (4)
and \(z\ge b^2/4\) imply
\[
 0.4 l^2+b^2/2\le17.5p_i,\qquad |F|<0.003.
\]
For the second use (5) and \(-5.2p_i\le d\le12.3p_i\).
In particular neither boundary is reached. The equation for
\(R\) and its limit now give \(|R|\le1.004\). It has exactly
one zero on this part of the trajectory. Translate it to
\(t=0\) and take \(q(0)=1\), so \(i<-1\) by comparison
with \(R'=1.003-R^2\). We have proved
\[
 |u|\le2\cdot10^{-6},\quad |l|\le0.007,\quad |b|\le0.006,
  \qquad p\le3\cdot10^{-6},\qquad A\le0.011 .                \tag{8}
\]
For the last, (5) and \(y-b\) above bound
\(|X_a|\le1.39|l|+0.38|u|+0.15p,\quad
 |Y_a|\le1.30 |b|+0.17p\).
Use \(0.4 l^2+b^2/2\le17.5p_i\).

The following estimates with dependence on the small quantities
will be useful, with \(W=A+p\):
\[
\begin{aligned}
 |b|&\le1.01 A+0.13p,& |l|&\le1.05 A+0.7p,&
 |u|&\le1.1p+0.8 A^2,\\
 |F|&\le0.27A+0.66p,& |\eta|&\le1.12 A W,&
 |\zeta|&\le0.2 W.                                         \tag{9}
\end{aligned}
\]
To verify the first row, start with (7),
\(|y-b|\le0.084|lb|+0.115p\) and
\(|l|\le1.002A+0.15p+0.38|u|\). The latter follows from
\(X_a\) and (5). In
\(4|u|\le4.016p+h p^2+b^2+1.3(u^2+l^2)\)
use \(l^2\le1.10 A^2+4u^2+0.7p^2\)
and \(b^2\le1.12 A^2+0.3p^2\), proving the row by (8).
For \(F\) use (5) and \(|d|\le4.016p+h p^2+b^2\).
In (6) we have
\(|g|\le(0.42 A+0.28p)A,\ |f|\le(0.70 A+0.95p)A\).
For \(\zeta\) use \(-0.005<c_2<0.23\) in (7).

### Variations of the error terms

Let \(Y=\delta R,\ P_1=\delta p,\ \Delta=|\delta\alpha|\).
The bounds we need are
\[
 \begin{aligned}
 |\delta l|&\le1.06\Delta+0.62|P_1|+(0.75p+0.12 A^2)|Y|,\\
 |\delta F|&\le0.30\Delta+0.70|P_1|+(0.8p+0.06 A^2)|Y|,\\
 |\delta z|&\le W(0.4|P_1|+0.9\Delta+0.1 A|Y|)
                          +0.2 W^2p|Y|,\\
 |\delta\eta|&\le3(W\Delta+A|P_1|+AW|Y|),\\
 |\delta c_1|&\le0.1|\delta l|,\qquad
 |\delta\zeta|\le0.25(\Delta+|P_1|)+0.2 W|\delta l| .          \tag{10}
 \end{aligned}
\]
Here are details to track the constants. From (7) and (8),
\[
 \begin{aligned}
 |\delta b|&\le1.004\Delta+0.115|P_1|+0.20 W|\delta l|,\\
 |\delta(y-b)|&\le0.085|l|\Delta+0.115|P_1|+0.20 W|\delta l|,\\
 |\delta z|&\le W(0.26|P_1|+0.69\Delta+0.14 W|\delta l|).
 \end{aligned}
\]
Indeed \(\partial_l b=-h(b+2kp)/(L+2)\), and in the
last line use
\(3\delta z=(2hp+kb)P_1+(kp+2b)\delta b\).
Differentiating \(X_a\) and \(d\) gives
\[
 \begin{aligned}
 (1+J/(2L))\delta l={}&
 \delta X_a-J\delta u/2+k^3\delta(pb)
                 +2kY(y-b)+2kR\delta(y-b),\\
 (4+T_u)\delta u={}&4pY+4R P_1-2\delta z-T_l\delta l .
 \end{aligned}
\]
Using (4), (8), (9) and the preceding bounds gives
\[
 \begin{aligned}
 |\delta l|&\le1.012\Delta+0.12|P_1|+0.38|\delta u|
                       +(0.13p+0.095 A^2)|Y|,\\
 |\delta u|&\le1.02(p|Y|+|P_1|)+0.35 W\Delta
                                     +0.47 W|\delta l| .
 \end{aligned}
\]
For the second line, \(|T_u|\le0.005,\ |T_l|\le1.73W\)
by (4), (8), (9) and the preliminary bound
\(|l|\le1.002 A+0.15p+0.38|u|\). Substitution and absorption give
the stated \(\delta l,\delta z\) estimates and
\[
 |\delta u|\le1.1(p|Y|+|P_1|)+W\Delta+0.06 W A^2 |Y|.
\]
These give \(\delta F\) since
\(|\delta(l+j)|\le|\delta l|+0.74|\delta u|\).
In (6) use
\[
 |\delta g|\le\frac16\left(
  1.42A|\delta l|+|l|(1.42\Delta+A|Y|)
      +(0.5|P_1|+|\delta b|)A+(0.5p+|b|)\Delta\right),
\]
then \(|\delta f|\le|F|\Delta+A|\delta F|+|gY|+1.004|\delta g|\).
This gives (10), with the final two estimates directly
from (7).


## 4. A positive angular integral

Let \(R_c=\tanh t,\ q_c=\cosh t,\ r=R-R_c\). Write
\(\int\) for \(\int_i^\infty\) unless limits are indicated.
The equation and kernel are
\[
      r'+2R_c r=F-r^2,\qquad
      r(t)=\int_0^t\frac{q_c(v)^2}{q_c(t)^2}(F-r^2)(v)\,dv.
\]
The absolute kernel is at most one and its integral in
either variable is at most one, by the same calculation as
in [the face test](FACE_DOUBLE.md#1-bounds-along-the-entire-trajectory)
after rescaling time. Thus \(\|r\|_\infty\le0.0031\)
by continuation. Define
\[
 \begin{aligned}
 X&=\sqrt q\,X_a,& Z&=\sqrt q\,(Y_a+R X_a/(2\rho)),\\
 D&=R'/2+R^2/4,& D_*&=1/2-R_c^2/4,\quad
                  \Omega^2=1-D_*/\rho^2,\\
 E&=(Z^2+\Omega^2 X^2)^{1/2},& M&=\sup E,\\
 (F_1,F_2)&=\sqrt q\,(f,\sigma g+R f/(2\rho)).
 \end{aligned}
\]
Here \(M\) is finite as will follow below.
Use \(7/8\le\Omega^2\le1\) and
\[
 \sqrt q A\le1.4 E,\quad |X|\le1.07 E,\quad
    \sqrt q |Y_a|\le1.28 E,\quad
    |(F_1,F_2)|\le1.3\sqrt q|\eta|.
\]
For the first inequality one may bound a triangular shear
by one plus the absolute value of its entry. Equations (6)
give
\[
 X'=\rho Z+F_1,\qquad Z'=-\rho \Omega^2 X+(D-D_*)X/\rho+F_2,
 \qquad D-D_*=F/2-(R^2-R_c^2)/4.
\]
Consequently
\[
 |(\log E)'|\le|\Omega'|/\Omega+0.54|D-D_*|+2.1 W.            \tag{11}
\]
The frequency term integrates to less than \(0.035\)
on each half. By (8), \(|D-D_*|\le0.0031\) and \(E(0)\le0.011\),
so \(E(t)\le0.011\exp(0.035+0.025|t|)\).
Since \(q^{-1/2}\le\sqrt2\exp(-0.498|t|)\), this gives
\(\|A\|_1\le0.097\).
Thus \(\|F\|_1<0.027,\ \|r\|_1<0.028\) by the kernel
and absorption. We get
\[
    0.96<q/q_c<1.04,\qquad M<\infty,\qquad E\ge0.74M ,
\]
using \(\|D-D_*\|_1\le0.028\) in (11).

Integrate (7) in the equation for \(p\). With
\[
  B=c_1^2\exp\!\left(\int_i^t\zeta\right),\quad
  I=\int Y_a^2/q,\quad J_1=\int (B-1)Y_a^2/q,\quad
  \Theta=1-R'/(2\rho^2)+R^2/(4\rho^2),\quad W_2=q^{-2},
\]
we obtain
\[
 \begin{aligned}
 3\sigma^2 p_i/q_i&=I+J_1,\\
 2I&=\int W_2(Z^2+\Theta X^2)
          -\int W_2(F_1 Z+F_2 X)/\rho-W_2(i)X_i Z_i/\rho .   \tag{12}
 \end{aligned}
\]
The second equality follows by differentiating \(W_2 X Z/\rho\).
We have \(|B-1|\le0.03\) by (7)–(9), and
\[
            0.99\Omega^2\le\Theta\le1.15\Omega^2 .
\]
For the latter use
\(\Theta-\Omega^2=(R^2/2-(D-D_*))/\rho^2\).

The direct bound on \(\sqrt q|Y_a|\) in (12) gives
\(p_i/q_i\le1.3M^2\). Also \(M\le1.7\sqrt{q_i} A_i\)
by the shear formula, so \(q_i>1000\) by (3).
In particular \(1.84\le\int W_2\le2.2\), since the omitted
tail of \(q_c^{-2}\) has integral at most \(q_c(i)^{-2}\).
In the second line of (12) the error integrand divided by
\(W_2\) has magnitude below \(0.014M^2\), by
\(\sqrt q|\eta|\le1.12\cdot1.4M W\). The term at \(i\)
is below \(10^{-6}M^2\).
Thus \(I>0.47M^2\) and \(q_i M^2\le12p_i\), whence
\(M\le0.000078\).

The same bounds now sharpen to
\[
 \begin{gathered}
 \|A\|_1\le0.00065,\quad
 \|F\|_1,\|r\|_1,\|r\|_\infty,\|D-D_*\|_1\le0.00019,\quad
                  0.9998<q/q_c<1.0002,\\
 E\ge0.93 M,\qquad |B-1|\le0.0002,\qquad
 0.84M^2\le3\sigma^2 p_i/q_i\le1.17M^2,\quad
                            q_i M^2\le6p_i .                 \tag{13}
 \end{gathered}
\]
Indeed \(\int q^{-1/2}\le5.8\). Apply (9), integrate
the kernel for \(r\), use also its pointwise bound by one,
and apply (11). This gives the stated bounds on \(q/q_c\)
and \(E\). In particular \(\|A\|_\infty\le0.00011\).
Then \(|c_1-1|\le0.085|l|\le0.000011\) by (9), giving the
bound on \(B\). Now \(1.999<\int W_2<2.001\) and the
bounds for (12) give the last line. All estimates used here
retain strict slack at \(k=1/2\).


## 5. Linear response and proof of the negative-end test

Suppose the field under test decays on the stable manifold.
Use a fixed value of \(q_i\) when taking variations, since
constant scaling does not affect (1). Write
\[
 H=\delta\log q=\int_i^t Y,\quad y_*=Y(0),\qquad
 e=\|Y-y_*R_c'\|_\infty+\|Y-y_* R_c'\|_1,\qquad
 D_Y=2|y_*|+e,
\]
\[
 N=M^{-1}\sup\sqrt{\Omega^2(\delta X)^2+(\delta Z)^2},\qquad
                  B_*=D_Y+N .
\]
Then \(D_Y\) bounds \(\|Y\|_1,\|Y\|_\infty,\|H\|_\infty\).
All are finite. Indeed the field decays exponentially in
the local stable graph. In the varied oscillator the additional
forcing is \((\delta F_1,\delta F_2+\delta D\,X/\rho)\),
where \(\delta D\) is integrable. By (10) its magnitude is
bounded by a fixed integrable function plus an integrable
coefficient times the norm of the varied oscillator, since
\(\sqrt q A\) is bounded. Thus (11) and Gronwall give finiteness
of \(N\). Varying the shear formula gives
\[
       \sqrt q\,\Delta\le1.4M B_*,\qquad
                       \|\Delta\|_1\le0.00065 B_* .           \tag{14}
\]
For the first inequality the \(H,Y\) terms cost at most
\((1.4/2+1.07/4)M D_Y\).

We prove
\[
 \begin{gathered}
 \|P_1\|_1\le0.00002 B_*,\quad
 \|\delta F\|_1\le0.00022 B_*,\quad
 e\le0.00125 B_*,\\
 \|\delta D\|_1\le0.5|y_*|+0.001 B_*,\quad
 \int |(\delta F_1,\delta F_2)|\le0.010 M B_*,\qquad
                                  N\le0.39|y_*| .             \tag{15}
 \end{gathered}
\]
For \(P_1\) solve the varied \(p\) equation backwards.
Absorbing the \(P_1\) term of (10) by the scalar integrating
factor, bounded using \(\int W<0.00066\), gives
\[
 |P_1(t)|\le1.001 q(t)\int_t^\infty
        [1.001p|Y|+W(\Delta+0.1 A|Y|)]/q .
\]
One can also obtain this by the scalar Gronwall inequality.
On \(i\le t\le0\) the integral is at most
\(29(p_i/q_i) B_*\). Indeed \(p/q\le p_i/q_i\),
\(\int\Delta\le0.00065 B_*\), and
\(\int A(\Delta+0.1 A|Y|)/q\le
1.1\cdot1.4^2 M^2 B_*\int W_2\). Apply (13).
Also \(\int_i^0 q/q_i\le1.001\).
On \(t\ge0\), \(q(t)\int_t^\infty W_2\le1.001/q(t)\)
and the first integral of (12) from \(t\) gives
\(p(t)\le M^2/q(t)\), using the direct bound on \(Y_a\).
Thus \(|P_1|\le6 M^2 B_*/q\) on this part and
\(\int_0^\infty 1/q<2\). This proves the first estimate.

Integrating (10) gives the second by (13) and (14).
For the third use
\[
 (Y-y_*R_c')'+2R_c(Y-y_*R_c')=-2rY+\delta F .
\]
The solution vanishes at zero, so both kernel bounds give
\(e\le2(2\|r\|_\infty D_Y+\|\delta F\|_1)\).
Since \(\delta D=(-RY+\delta F)/2\) and
\(\int_{\mathbb R}|R_c R_c'|=1\), the fourth follows.
For the fifth, (10) and (14) give
\[
 \int\sqrt q|\delta\eta|
 \le 4.2 M \left(\|W\|_1 B_*+\|P_1\|_1+\|W\|_1D_Y\right).
\]
Multiply by 1.3 and add at most
\((1.3/2+1/4)D_Y\int\sqrt q|\eta|\)
for variation of the scale and shear. This is less than
\(0.010M B_*\).

Finally the initial varied oscillator norm is at most
\(19M|Y_i|\), using (3), (14)'s unvaried counterpart
\(\sqrt{q_i} A_i\le1.4 M\) and \(H_i=0\).
Also \(|Y_i|\le0.000002|y_*|+e\) since \(q_i>1000\).
The linear oscillator propagator has norm below \(1.08\)
in the varying energy norms by (11) without its \(W\) term.
Hence
\[
 N\le1.08\left(19|Y_i|+0.54\|\delta D\|_1+0.010 B_*\right)
                         \le0.292|y_*|+0.038 B_* .
\]
Using the estimate on \(e\) gives the last inequality in
(15), and \(B_*\le2.40|y_*|\). In particular \(y_*\ne0\).

### Variation of the integral

Normalize \(y_*=1\), so \(D_Y\le2.003,\ |Y_i|\le0.0031\).
Then \(\|H-(1+R_c)\|_\infty<0.0031\) by the integral
of the error in \(Y\). Vary (12) at fixed \(i\).
One may first vary truncated integrals and use decay on the
stable graph to pass to infinity. The estimates above also
bound the differentiated terms absolutely.

The \(W_2\) variation in the main integral contributes
\[
          -2\int W_2 H(Z^2+\Theta X^2)<-3.36 M^2
\]
by \(\int W_2(1+R_c)>1.999\), (13) and the bounds on
\(\Theta\). Variations of \(X,Z\) contribute in absolute
value at most \(2\cdot1.15\cdot0.39\cdot2.001M^2<1.80M^2\).
Further,
\[
  \delta\Theta=(3RY-\delta F)/(2\rho^2),\qquad
       \int|RY|\le1+e+\|r\|_\infty D_Y .
\]
Consequently \(\|\delta\Theta\|_1\le0.38\) and its term
has magnitude at most \(0.44M^2\).

The absolute variation of the second integral in the second
line of (12) is less than \(0.04M^2\). Indeed
\(\int |(F_1,F_2)|\le0.0014 M\) by (9) and (13).
Use the fifth estimate in (15), the bounds
\(W_2\le1.001,\ |\delta W_2|\le 2D_Y W_2\),
\(|(X,Z)|\le1.07 M,\ |(\delta X,\delta Z)|\le1.07 M N\)
and \(\rho\ge2\). The absolute variation of the initial term
is below \(10^{-5}M^2\). We get \(\delta I<-0.53 M^2\).

Also \(\|\delta B\|_\infty<0.001\) by (7), (10),
(14) and (15). For this estimate use
\(\|\Delta\|_\infty\le0.00011 B_*\) and
\(\|P_1\|_\infty\le0.00002 B_*\) from the pointwise bounds.
Thus \(|\delta J_1|<0.02M^2\) using
\[
 \int W_2 (1.4M)^2
              [0.001+0.0002(2B_*+D_Y)] .
\]
But the left side of (12) has absolute derivative at most
\(20|Y_i|\cdot1.17M^2\le0.073 M^2\) by (3) and (13).
This contradicts the two variation bounds, proving the
negative-end test.
