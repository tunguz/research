# An explicit small-curvature exclusion with the angular constant free

For the [simultaneous contact problem](slope_contact.md), put
\(v=G_x(0),\ \lambda=G_{xx}(0)=-S,\ g=G(0)\) in unit inward
slope. Let \(X\) vary \(v\) at fixed \(g,\lambda\), so in raw jets
\(X=\partial_P+2(1-g)\partial_D\). Here \(P=v+2g(1-g)\) and
\(K=2gP[\lambda+2(1-g)(P-g)]=8m^3(1-m)^2(1-2m)\)
with \(1/3<m<1/2\).

**Theorem.** For every regular stable half-line with \(0<K<32/729\),
\[
                  |S|\le10^{-5000}\quad\Longrightarrow\quad X\Phi>0 .
\]
Thus each prescribed pair in this region has at most one solution
by [the two-point theorem](halfline_order.md). This makes the strict
sign in [the small-curvature theorem](slope_double.md) effective.
Its separate asymptotic description of the existence intervals
may require a smaller neighborhood. [Quadratic curvature transfer](interior_curvature.md)
now gives the larger uniform width \(7.83\cdot10^{-11}\).
The bound here is very small.
Its purpose is to remove an unquantified edge of the contact test.
The proof uses existing computer-assisted exclusions outside Lean.

The main issue is the time spent near the negative equilibrium.
Varying \(m\) changes the frequency, so even in a normalized
oscillator the first variation can grow linearly with elapsed time.
We move the cut according to \(|\lambda|\), bound the delay by
a logarithm and retain a linear weight in the late-time estimate.

## 1. Where the small-curvature solutions start

Write \(a=3m-1\). The [upper strip](contact_upper.md) covers
\(a\le1/256\). The constant shot has strict sign, and every stable
shot with \(\lambda=0\) is constant by the scalar mode equation
and boundedness. Suppose henceforth \(a\ge1/256\) and take
\[
          \epsilon=|\lambda|^{1/100}\in(0,10^{-50}] .
\]
For \(g>3/5\), \(g^2P<2m^3(1-m)\le1/8\) implies \(g-P>1/4\).
Thus \(\lambda>2(1-g)(g-P)>(1-g)/2\), which puts the shot in
[the large warp region](slope_double.md#1-an-explicit-strip-at-large-initial-warp).
Assume \(g\le3/5\).

Here we rescale the [finite comparison at the double end](../../../POLAR_STABLE.md#6-a-lower-bound-on-the-initial-mode).
Use its \(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\),
\(\widehat G=g+vx,\ \widehat Q=x+(3g-1)x^2+v x^3\). Start at
\(x=1/10\), where \(0.3\le Y\le1,\ |W|\le7\), with the same
estimates up to that point. Continue to \(X_*=10^{40}\) or the
first subsequent cut \(Q=\theta=\epsilon^{20}\). Bootstrap
\(|G_{xx}|\le\epsilon^{30}\). Integration using \(X_*\le\epsilon^{-1}\)
gives
\[
 |G_x-v|\le\epsilon^{29},\quad |G-\widehat G|\le\epsilon^{28},\quad
 |Q_x-\widehat Q_x|\le6\epsilon^{27},\quad
 |Q-\widehat Q|\le6\epsilon^{26}.
\]
For \(\mu=\epsilon^{23},\ E=Y^2+Q(G+\mu)W^2/10\), start with
\(E(1/10)<10\). The log derivative bound there gives
\[
 \log(E/10)\le1+\log(2/\mu)+1+
                   5\big(\log(3\epsilon^{-2}/\theta)+1\big).
\]
Indeed \(X_*\sqrt{10\mu/\theta}<1\). The wrong signs of
\(G_x\) relative to \(v\), and \(Q_x\) relative to
\(\widehat Q_x\), cost at most
\(X_*\epsilon^{29}/\mu\) and \(6X_*\epsilon^{27}/\theta\),
respectively, before the factor 5. The quadratic \(\widehat Q_x\)
is negative on at most one positive interval and \(Q\le3\epsilon^{-2}\).
Thus \(E<\epsilon^{-134}\) and \(|G_{xx}|<\epsilon^{33}\), closing
the estimate.

If the cut is never reached, the second case of that finite
comparison applies unchanged. In detail, \(|v|<1.01\cdot10^{-40}\)
from boundedness at \(X_*\), \(g\ge1/3-10^{-20}\) by \(Q>0\) at
\(10^{20}\), and \(g\le1/2+10^{-38}\) by \(D>0\). Clamping \(g\)
to \([1/3,1/2]\) and using the jet formula and (15) there gives
\(|g-m|<10^{-11}\). Hence
\(\log(2m^3(1-m)/(g^2P))<10^{-8}<a/10000\),
covered by [the small gap test](halfline_comparison.md).

Otherwise at the first cut \(x_*\),
\(-3\sqrt\theta\le Q_x\le0\) by the radial inequality there.
Put \(r=1/x_*\le10\). Then
\[
 |\widehat Q_x|\le4\epsilon^{10},\quad
 |\widehat Q/x_*|\le20\epsilon^{20},\quad
 |v-r^2|\le500\epsilon^{10},\quad
 |3g-1+2r|\le100\epsilon^{10}.
\]
Use \(v x_*^2=1+\widehat Q_x-2\widehat Q/x_*\).
Since \(g>0\), clamping \((1+r)/3\) at \(1/2\) gives a point
\(t\in[1/3,1/2]\) with the two jet differences from
\((1-2t,(3t-1)^2)\) at most \(10^4\epsilon^{10}\) each.
The jet polynomial has first derivatives below \(10^3\) on this
box, and \(|K(t)-K(m)|\ge10^{-4}|t-m|\) by (15) there.
In particular
\[
        |g-(1-2m)|,\ |v-a^2| \le\epsilon^9.                    \tag{1}
\]

## 2. The initial conditions for the long passage

Use the variables, identities and numbering of
[the two uniform tests](../../../ADS_UNIFORM_BLOCKS.md), denoted
by U below. In particular from here \(t=\sqrt2 k s,\ k^2=h=a/2\),
\(s\) is proper distance, \(R=(\log\sqrt Q)'\), and \(p\) is
the derivative of the scaled log-volume. U's \(a\) in its
oscillator variables is distinct from \(3m-1\). Denote by
\(\alpha=(X_a,Y_a)\) its affine-vanishing pair, \(A=|\alpha|\).
Use a moving cut \(1-(3m-1)x=\epsilon\) on the base profile.
Take variations at fixed scaled time from the initial axis, using
the same numerical time of the cut on all neighboring trajectories.
Thus the volume coordinate of the varied point is allowed to move.

By [the regular-axis estimates](contact_germ.md), (1) gives the
state bounds of U(3) at this cut, denoted by \(i\), with
\[
  8\epsilon\le p_i\le21\epsilon,\qquad
        \epsilon^{103}\le A_i\le10^8\epsilon^{96}.
\]
For the variation \(\delta=(3m-1)^2 X\) and the entire segment
from it to the normalized fixed-\((K,c)\) variation there,
\[
 Y_i=\delta R_i\ge .49/\epsilon^2,\quad
 |\delta p_i|\le20p_i Y_i,\quad
 |\delta\alpha_i|\le10 A_i Y_i,\quad |\delta m|\le10^7 .       \tag{2}
\]
The use of \(Y\) from now on is for \(\delta R\).

We prove transversality on this segment by contradiction.
Assume one of these variations is tangent to the stable surface.
In the moving \(m\) chart the equilibrium is fixed, so its state
variation decays exponentially, by differentiability on the
[local stable graph](../../../TAIL_STABILIZATION.md).
The following estimates allow \(m\) to vary. They use U through
its state inequalities (13) and do not assume its fixed-parameter
transversality conclusion.

## 3. State bounds and variable frequency

As in U, translate the base zero of \(R\) to \(t=0\), put
\(q(0)=1,\ q'=Rq\), and hold \(q_i\) fixed for the variation.
This \(q\) is a constant multiple of the physical \(\sqrt Q\).
Write \(q_c=\cosh t,\ R_c=\tanh t,\ r=R-R_c\),
\(W=A+p\), and use the sheared oscillator \(X,Z,\Omega,E,M\)
of U §4. Here \(X\) denotes the oscillator component only.
All integrals and norms run from \(i\) to infinity unless specified.
U gives
\[
 \begin{gathered}
 .9998<q/q_c<1.0002,\qquad .93M\le E\le M,\qquad
 \sqrt q A\le1.4 M,\quad M\le1.7\sqrt{q_i} A_i,\\
 .84 M^2\le3\sigma^2p_i/q_i\le1.17M^2,\qquad
 q_i M^2\le6p_i,\qquad p/q\le p_i/q_i,\quad
 \int p\le1.3p_i,\quad \sup p\le2.56p_i .
 \end{gathered}                                                \tag{3}
\]
Consequently \(10^6<q_i<\epsilon^{-104}\). Indeed
\(\sqrt{p_i}\le2 q_i A_i\) and \(q_i A_i\le4\sqrt{p_i}\).
In particular \(|i|\le106\log(1/\epsilon)\), so
\[
       (1+|i|)|\delta m|\le10^{-70}|Y_i|.                      \tag{4}
\]
This follows from (2) and monotonicity of
\(\epsilon^2(1+106\log(1/\epsilon))\) in this range.

In the following, \(p_i<10^{-48},\ M<3\cdot10^{-24}\),
\(\|W\|_1+\|W\|_\infty<10^{-21}\) by (3) and
\(\int q^{-1/2}\le5.8\). Also \(\|r\|_1+\|r\|_\infty<10^{-19}\)
by U(9) and the kernel for \(r\), using first
\(\|r\|_\infty\le.00019\) to absorb \(r^2\).

For use with U(10) let \(P_1=\delta p,\ \Delta=|\delta\alpha|\),
\(Y=\delta R\), and put
\[
                     L_*=\Delta+|P_1|+W(|Y|+|\delta m|).
\]
The following coarse bounds suffice:
\[
 \begin{split}
 |\delta F|+|\delta c_1|+|\delta\zeta|&\le10^8 L_*,\\
 |\delta z|&\le10^8 W L_*,\\
 |\delta\eta|&\le10^8(W\Delta+A|P_1|+AW(|Y|+|\delta m|)).
 \end{split}                                                  \tag{5}
\]
Here \(F,z,c_1,\zeta,\eta\) are the **state coefficients** in U,
unrelated to the shooting residual. For fixed \(m\) use U(10).
For the additional parameter derivative hold \(R,p,X_a,Y_a\)
fixed and denote \(\partial_m\) by a dot. The following details
also verify these are regular coordinates on the energy surface.

* \(1/23<k\le1/2,\ |\dot k|<18,\ |\dot\sigma|\le2,\
  |\dot\rho|<2\cdot10^4\), with \(\rho=\sigma/k\).
  At fixed \(u,l\), \(|\partial_m j|\le10^3 W\) and
  \(|\partial_m T|\le10^4 W^2\). Indeed \(j(0,0)=0\),
  \(T=d-4u\) vanishes to second order. Differentiate \(j_u,j_l\)
  and the three Hessian entries in U(4) on the segment to the origin.
  The two derivatives for \(j\) have magnitude below 30 and the
  three for \(T\) have magnitude below 300, using
  \(|\partial_m G|,|\partial_m J|,|\partial_m L|\le10,\ L>.99\)
  from their explicit formulas and \(|u|,|l|\le2W\).
* Use \(y=Y_a/\sigma,\ b=c_1y-c_2kp\). Before varying \(l\),
  \(|\partial_m b|\le200W,\ |\partial_m z|\le10^3W^2\)
  by U(7), while \(|b_l|\le W,\ |z_l|\le 3W^2\).
  The equations
  \[
   X_a=l-j/2-k^3pb-2kR(y-b),\qquad
   4u+T=4Rp-2z
  \]
  now give
  \[
  .99|\dot l|\le|\dot u|+10^4 W,\qquad
  3|\dot u|\le10W|\dot l|+2\cdot10^4 W^2 .
  \]
  For the first diagonal use \(1+J/(2L)\ge1\) before the
  \(b_l\) terms. For the second use U(4) and \(|u|,|l|\le2W\).
  This proves invertibility and
  \(|\dot l|\le2\cdot10^4 W,\ |\dot u|\le10^5 W^2\).
* Hence \(|\dot b|\le201 W,\ |\dot z|\le2\cdot10^3 W^2\),
  \(|\dot j|\le4\cdot10^4 W\). Substitution into U(1), (6), (7)
  gives \(|\dot F|,|\dot c_1|,|\dot\zeta|\le10^6 W\) and
  \(|\dot\eta|\le10^7 AW\). In the last estimate use
  \(c_1=1-hl/(L+2)\), \(|\dot y|\le2A\) and the factor \(X_a+2kRy\) or \(y\)
  in every term of U's \(g\). This proves (5).

## 4. The weighted variation

Put \(w(t)=1+10^{-5}|t|,\ y_*=Y(0),\
 H=\delta\log q=\int_i^t Y\). Define
\[
 \begin{aligned}
 e&=\|Y-y_*R_c'\|_\infty+\|Y-y_*R_c'\|_1,\qquad
 D_Y=2|y_*|+e,\\
 N&=\sup_{t\ge i}\frac{\sqrt{\Omega^2(\delta X)^2+(\delta Z)^2}}{M w(t)},
 \qquad B_*=D_Y+N .
 \end{aligned}
\]
Then \(\|Y\|_1,\|Y\|_\infty,\|H\|_\infty\le D_Y\). The norms are
finite. For \(N\), use the oscillator of U §4 in the form
\[
 X'=\rho Z+F_1,\qquad Z'=(-\rho+D/\rho)X+F_2,\qquad
           D=1/2-R^2/4+F/2 .
\]
Its homogeneous propagator has norm below 1.08 by U(11), omitting
the \(W\) term. In the variation the \(\delta\rho\) source is
bounded, and \(\delta D\) is integrable by stable decay in the
moving chart. The remaining terms by (5) and the shear formula
are bounded by an integrable function plus an integrable coefficient
times the varied oscillator norm. Gronwall therefore gives at most
linear growth. This is where the weight matters.

Use throughout
\[
 \begin{gathered}
 \int w/\sqrt q<7,\quad \int w/q^2<2.01,\quad
 \int Ww<10^{-21},\qquad \sqrt q\,\Delta\le4M w B_* .          \tag{6}
 \end{gathered}
\]
The first two follow by comparison with \(q_c\) and
\(q_c\ge e^{|t|}/2\) for the first moments. For the third use (3),
\(p_i\le21\epsilon,\ |i|\le106\log(1/\epsilon)\) on the negative
part, and \(p(t)\le M^2/q(t)\) on the positive part by U §5.
For the last vary
\(\sqrt q\,\alpha=(X,Z-RX/(2\rho))\), using (4),
\(\rho\ge2,\ |\delta\rho|\le2\cdot10^4|\delta m|\).

We claim
\[
 \begin{aligned}
 \|P_1\|_1+\|P_1\|_\infty&\le10^{14}p_i B_*,\\
 \|\delta F\|_1&\le10^{-11}B_*,\qquad e\le10^{-9} B_*,\\
 \|\delta D\|_1&\le .5|y_*|+10^{-8} B_*,\\
 \int|(\delta F_1,\delta F_2)|&\le10^{-10} M B_* .             \tag{7}
 \end{aligned}
\]
First solve the variation of \(p'=Rp-z\) backwards from infinity.
The term \(10^8W|P_1|\) in (5) costs a factor below two by (3).
Thus
\[
 |P_1(t)|\le 2q(t)\int_t^\infty
 \frac{p|Y|+10^8 W(\Delta+2W B_*)}{q}.
\]
On \(t\le0\) the integral is at most \(10^{11}(p_i/q_i) B_*\).
Indeed \(\int p|Y|/q\le(p_i/q_i)B_*\), all terms with \(p\)
in \(W\) use \(p/q\le p_i/q_i\) and \(\int\Delta\le28M B_*\).
The remaining integral of \(A(\Delta+2A B_*)/q\) is at most
\(10 M^2 B_*\int w/q^2\), and \(M^2\le6p_i/q_i\).
Use \(\int_i^0 q/q_i<2\). On \(t\ge0\), use \(W\le3M/\sqrt q\)
and
\(\int_t^\infty w/q^2\le4w(t)/q(t)^2\)
by \(q(s)/q(t)\ge.499e^{s-t}\) for \(s\ge t\ge0\). This gives
\(|P_1(t)|\le10^{11}M^2 w(t) B_*/q(t)\). These estimates give
the first line. Hence \(\|L_*\|_1+\|L_*\|_\infty<10^{-20}B_*\).

Use (5) and the U §4 kernel on
\[
 (Y-y_*R_c')'+2R_c(Y-y_*R_c')=-2rY+\delta F
\]
with zero value at \(0\). Both kernel bounds and
\(\delta D=(-RY+\delta F)/2,\ \int|R_c R_c'|\le1\)
give the next two lines. For the last, (5)–(6) imply
\[
 \int\sqrt q\,|\delta\eta|
 \le10^8 M\left(7B_*\int Ww+1.4\|P_1\|_1\right).
\]
Differentiate
\((F_1,F_2)=\sqrt q(\eta_1,\eta_2+R\eta_1/(2\rho))\),
using \(|\eta|\le1.12 AW\) and (4). This proves (7).

At the cut the varied oscillator norm is at most \(20M|Y_i|\)
by (2)–(4) and \(H_i=0\). Also
\(|Y_i|\le 2\cdot10^{-12}|y_*|+e\) since \(q_i>10^6\).
The \(\delta D\) source is bounded by \(.54 M|\delta D|\).
The \(\delta\rho\) source is bounded by \(4M|\delta\rho|\), so
its integrated contribution divided by \(Mw(t)\) is at most
\(4|\delta\rho|(|i|+10^5)\le10^{-58}B_*\).
The propagator therefore gives
\[
 N\le1.08(20|Y_i|+.54\|\delta D\|_1+10^{-9} B_*).
\]
With (7) this implies \(N\le.30|y_*|,\ B_*\le2.31|y_*|\).
In particular \(y_*\ne0\), since (2) excludes the zero variation.

## 5. Variation of the positive angular integral

Rescale the field by \(1/y_*\), so \(y_*=1\),
\(B_*\le2.31,\ |Y_i|<10^{-8}\), and
\(\|H-(1+R_c)\|_\infty<10^{-8}\).
All homogeneous estimates, including (4), use absolute values of
the varied quantities after rescaling. U(12) reads
\[
 \begin{aligned}
 3\sigma^2p_i/q_i&=I+J_1,\\
 I&=\int Y_a^2/q,\qquad J_1=\int(B-1)Y_a^2/q,\qquad
 B=c_1^2\exp\left(\int_i^t\zeta\right),\\
 2I&=\int W_2(Z^2+\Theta X^2)
   -\int W_2(F_1 Z+F_2 X)/\rho-W_2(i)X_i Z_i/\rho ,
 \end{aligned}
\]
where \(W_2=q^{-2},\ \Theta=1-R'/(2\rho^2)+R^2/(4\rho^2)\).
These identities can be varied on finite intervals before passing
to infinity. The endpoint terms there vanish by (3), (6)–(7)
and exponential growth of \(q\). The varied identities hold for a
tangent by varying in a local stable family.

For precision the following estimates are in units of \(M^2\).

* The variation of \(W_2\) in the main integral gives less than
  \(-3.36\) by \(\delta W_2=-2HW_2\),
  \(.99\Omega^2\le\Theta\le1.15\Omega^2\), \(E\ge.93M\),
  and \(\int W_2(1+R_c)>1.999\) from (3). The \(X,Z\)
  variations contribute at most \(2(1.15)(.30)(2.01)<1.39\).
* The part of \(\delta\Theta\) with \(\rho\) fixed is
  \((3RY-\delta F)/(2\rho^2)\), of integral norm below .38
  by (7) and \(\int|R_cR_c'|\le1\). The additional term
  \((R'-R^2/2)\delta\rho/\rho^3\) has supremum below \(10^{-60}\)
  by (4). Their total contribution is below .45.
* The other integral and the initial product together cost less
  than .01. Use (7), \(|(F_1,F_2)|\le3M W\), (6),
  \(|(X,Z)|\le1.07 M,\ |(\delta X,\delta Z)|\le1.07M N w\)
  in the integral, and the initial varied norm bound of §4
  with \(W_2(i)<10^{-12}\) for the product.

Consequently \(\delta I<-.7M^2\). Also \(|B-1|\le.0002\) by U(13)
and \(\|\delta B\|_\infty<10^{-6}\) by (5), (7) and the bound
on \(L_*\). Thus \(|\delta J_1|<.03M^2\) by (6), since it costs
at most
\[
 M^2\int W_2
 \left[1.4^2\cdot10^{-6}
       +.0002(2\cdot1.4\cdot4 B_* w+1.4^2 D_Y)\right].
\]
But \(q_i\) is held fixed and the variation of \(3\sigma^2p_i/q_i\)
has magnitude at most
\(1.17 M^2(20|Y_i|+4|\delta m|)<10^{-5}M^2\).
This is a contradiction.

Finally the fixed-\((K,c)\) variation in the segment has
\(\delta\log(g^2P)<0\) by the normalization in
[the polar estimate](../../../POLAR_STABLE.md#1-a-direction-in-the-axis-plane).
Thus it pairs positively with the differential of the residual
\(V-V_*(K,c)\), where \(V=\log(2m^3(1-m)/(g^2P))\).
By the [common orientation](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign)
and transversality on the whole segment, the same holds for
\((3m-1)^2 X\). This proves the strict sign.

The [margin checks](contact_small.py) verify scalar inequalities
in this argument. The trajectory bounds and passage argument are
written proofs. To check the new scalar and algebraic estimates from
the problem root, run

~~~sh
python3 -B research/detached/general/contact_germ.py
python3 -B research/detached/general/contact_small.py
~~~
