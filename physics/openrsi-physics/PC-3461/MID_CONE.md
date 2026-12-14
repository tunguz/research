# Finite positive-end tests in the intermediate region

Consider any regular stable shot in the sense of
[the upper estimate](UPPER_DISCRIMINANT.md), at any \(1/3<m<1/2\).
The following sufficient tests for transversality work at finite
cuts. They use the angular energy and the derivative of the
constraint, with the tangency obstruction checked by a two-variable
quadratic on a circle. The [interval checker](mid_cone.cpp)
is independent of the finite-time solver used to reach the cuts.

## 1. Statement

Use [the canonical variables](ADS_CANONICAL.md#1-coordinates-and-criterion).
For clarity, with proper distance \(s\) and a subscript for its derivative,
\[
\begin{aligned}
 z&=d^2=3m-1,\quad L=P/G,\quad L_0=2-2m,\quad J_0=2-4m,\\
 a&=3m/(4-2m),\quad b=a^2/6+1/8,\quad \Omega^2=6-8m,\qquad
 u=\log(G^3L/(m^3L_0)),\\
 e&=-\left(\log(L/L_0)+\frac{J_0}{4-2m}u\right)/3,\qquad
 \chi=a e-bu,\\
 U&=u/z,\quad M=-U,\quad E=e/z,\quad Z=e^{-\chi}e_s/z,\quad
 p=e^{-\chi} u_s/d^3,\quad
 R=e^{-\chi}\left((\log\sqrt Q)_s+\chi_s\right)/d .
\end{aligned}
\]
At the cut set \(S(x,y)^2=\Omega^2 x^2+y^2+dRxy\)
and \(s_0=S(E,Z)\). Fix one row of the table.

| \(r\) | \(s_*\) | \(C\) | \(D_*\) | \(k\) |
|---:|---:|---:|---:|---:|
| .80 | .20 | .40 | .75 | 2.80 |
| .45 | .09 | .45 | .75 | 5 |
| .60 | .14 | .45 | .75 | 4 |
| .87 | .24 | .40 | .50 | 2.80 |
| .80 | .15 | .65 | 1 | 2.80 |
| .80 | .10 | .80 | 1.50 | 2.80 |

**Computer-assisted theorem.** Suppose a stable shot at the cut satisfies
\[
               M\le .30,\qquad r\le R\le1.25,\qquad s_0\le s_* .
                                                               \tag{1}
\]
Then throughout the future of the shot,
\[
     0\le M\le3.2s_0^2,\quad 0\le p\le k s_0^2,\qquad
                       (s_0^2)'\le-.01 s_0^2 .                \tag{2}
\]
Here primes denote differentiation in time \(dt=d e^\chi ds\).
If a variation at fixed \(m\) satisfies the linearized energy constraint
and at the cut
\[
 \delta p\ne0,\qquad |\delta R|\le D_*|\delta p|,\qquad
 S(\delta E,\delta Z)\le C|\delta p|,                           \tag{3}
\]
then it is transverse to the stable manifold. For variations propagated
from regular axes by the exact ODE the constraint is automatic. The cut
may vary, since a change along the flow preserves tangency. Thus (3)
can be applied directly to data varied at fixed proper distance or at
fixed volume. The criterion does not assert that every trajectory will
be enclosed accurately enough to pass a test. This is outside Lean.

## 2. The invariant region

Let \(D\) be the canonical potential and \(F=D_U/2\). Then
\[
 R'=F-R^2,\quad U'=p,\quad p'=Rp-3Z^2,\qquad
 d E'=Z,\quad Z'=-RZ-D_E/(6d),\quad 2Rp=D+3Z^2 .
\]
On a stable shot \(M,p\ge0\) and \(M\) decreases weakly, so
the \(M\) condition of (1) persists. Write \(h=s_0\) in the following
calculation. Use
\[
 \alpha=dR/(2\Omega),\quad B=\sqrt{1-\alpha^2},\quad g=\alpha/B,\qquad
       E=h x,\quad Z=h y,\qquad
 x=\frac{v}{\Omega B},\quad y=w-gv,\quad v^2+w^2=1 .
\]
Indeed \(v=\Omega B E/h,\ w=(Z+dR E/2)/h\). In particular
\(|E|\le.24/(\Omega B)<.19\). The checker first verifies \(F>0\)
on \(0\le M\le.30,\ |E|\le.19\), independently of (2).
If \(h=0\) the constraint and monotonicity of \(D\) in \(U\)
force \(p=M=0\). Such a shot has these four variables identically
zero, by uniqueness. The formulas involving normalized directions at
\(h=0\) may therefore use any unit pair with the parameter \(\mu=0\)
below.

For \(h>0\) set \(\mu=M/h^2\). At \(\mu=3.2\) the checker verifies
\((D+3Z^2)/h^2<0\) at all the allowed \(h,v,w,d,R\).
Since \(3.2h^2\le.30\), monotonicity and \(2Rp\ge0\)
force \(\mu<3.2\). The remaining calculations cover
\(0\le\mu\le3.2\). Cells with strictly negative
\((D+3Z^2)/h^2\) may now be dropped. In all other cells the
checker verifies
\[
 p/h^2\le k,\quad .8\le F\le1.5,\quad
         R-dR'xy+2 w H\ge.01,\qquad H=\frac{D_E-6\Omega^2 E}{6dh}.
\]
The last expression on the left is precisely \(-(h^2)'/h^2\)
by differentiation. The two \(R\) faces point strictly inward because
\(r^2<.8,\ 1.25^2>1.5\). Continuation proves (2).

## 3. The cone calculation

Normalize \(\delta p=1\) at the moment tested, reversing sign if
necessary. Write
\[
 X=\delta U,\quad Y=\delta R,\quad \epsilon=\delta E,\quad \zeta=\delta Z,
 \qquad A=D_{UU}/2,\quad B_1=D_{UE}/(6d),\quad B_2=(D_{EE}-6\Omega^2)/(6d).
\]
Then
\[
 X=(R+pY-D_E\epsilon/2-3Z\zeta)/F,\qquad
 P_1=(\delta p)'=R+pY-6Z\zeta,\qquad
 Y'=-2RY+A X+3dB_1\epsilon .
\]
The norm \(N=S(\epsilon,\zeta)\) satisfies, at \(N>0\),
\[
 N'=-RN/2+dR'\epsilon\zeta/(2N)-
          \frac{\zeta+dR\epsilon/2}{N}(Y Z+B_1X+B_2\epsilon).
\]
Inside (3), \(|\zeta|\le C/B\), so the checker verifies \(P_1\ge.01\)
by \(R-pD_*-6|Z|C/B\ge.01\).

To check the two \(Y\) boundaries put \(Y=iD_*,\ i=\pm1\),
and parameterize the disk of angular variations by
\[
 \epsilon=e_1 j,\qquad \zeta=C(l-gj),\qquad
 e_1=C/(\Omega B),\qquad j^2+l^2\le1 .
\]
Then
\[
 \begin{array}{lll}
 X=X_0+X_jj+X_ll,& X_0=(R+pY)/F,&
 X_j=(-D_E e_1/2+3Z C g)/F,\quad X_l=-3Z C/F,\\
 P_1=R+pY+P_jj+P_ll,&&P_j=6Z C g,\quad P_l=-6Z C .
 \end{array}
\]
The expression \(D_*P_1-iY'\) is affine in \(j,l\).
Its constant coefficient \(D_*(3R+pY)-i A X_0\)
is checked to exceed the Euclidean norm of its two linear coefficients
\(D_*P_j-i(A X_j+3dB_1 e_1),D_*P_l-i A X_l\).

At the remaining boundary \(N=C\), take \(j^2+l^2=1\).
The expression \(C P_1-N'\) is affine in \(Y\), so it suffices
again to take \(Y=\pm D_*\). It becomes the quadratic
\[
 \begin{aligned}
 C(1.5 R+pY)&+C P_j j+(C P_l+Y Z+B_1 X_0)l\\
 &+dR'e_1g\,j^2/2+\big[(B_2-dR'/2)e_1+B_1 X_j\big]jl+B_1 X_l l^2 .
 \end{aligned}
\]
The checker verifies strict positivity by subtracting the norm of the
linear part and adding the smaller eigenvalue of the symmetric quadratic
matrix, or by directly enclosing the polynomial on sectors of the circle.
Thus (3) persists with growth of \(|\delta p|\) at rate at least .01.
A tangent at fixed \(m\) to the stable manifold in these coordinates
decays, as in [the canonical test](ADS_CANONICAL.md#1-coordinates-and-criterion).
This is a contradiction and proves the theorem.

## 4. Verification details

Use \(v_i,c_i,f_i\) of the [canonical exponential sum](ADS_CANONICAL.md#2-the-slow-equations)
and \(\eta=6m(1-m)/(2-m)\). Set
\(\lambda_i=f_i x-c_i h\mu,\ y_i=z h\lambda_i\),
\(\phi_j(y)=\sum_{n\ge0}y^n/(n+j)!\).
In the following sums use the linear functional
\(T(G)=\sum_{i=1}^4 v_i G_i\), with \(\phi_j\) evaluated at \(y_i\).
From the central moment identities one obtains
\[
\begin{aligned}
 (D+3Z^2)/h^2&=3(1-dRxy)-2\mu+\eta(h\mu)^2/2+
                           z h T(\lambda^3\phi_3),\\
 F&=1+h^2(-\eta\mu+zT(c\lambda^2\phi_2))/2,\qquad
 H=d h T(f\lambda^2\phi_2)/6,\qquad D_E=6\Omega^2hx+6dhH,\\
 2A&=\eta+zhT(c^2\lambda\phi_1),\qquad
 B_1=dhT(cf\lambda\phi_1)/6,\qquad B_2=dhT(f^2\lambda\phi_1)/6 .
\end{aligned}
\]
These formulas avoid interval division by \(h\) or \(d\).
The initial monotonicity check uses just \(F\) with the algebraic
substitution \(h=1,\ \mu=M,\ x=E\).

From this folder run

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math mid_cone.cpp -o /tmp/pc3461-mid-cone-check
/tmp/pc3461-mid-cone-check
~~~

The calculation assumes IEEE binary64, round to nearest with gradual
underflow, and correctly rounded square root. All assertions are required.
For each elementary interval operation the program checks that the
unexpanded endpoints have magnitude at most \(512\), then expands each
by \(2^{-40}\). This dominates both the rounding error of the operation
and that of the expansion, each below \(2^{-42}\) even at the largest
result. Division uses an outward reciprocal followed by multiplication.
A square-root argument with an interval lower bound below zero uses its
intersection with the nonnegative half-line. The arguments \(y_i\) have
magnitude at most one on every tested cell by assertion, so the tail in
\(\phi_3\) after degree 12 is bounded by \(2/16!<2^{-40}\).
Use \(\phi_j=1/j!+y\phi_{j+1}\) for the other two functions.

The first check of \(F\) uses 16 equal bins in each of
\(d\in[0,184/256]\) and \(E\in[-.19,.19]\). The remaining tests
use eight initial \(d\) bins in the same range. The interval
includes all \(0<d<1/\sqrt2\). A circle is covered by
\(((1-t^2)/(1+t^2),2t/(1+t^2))\) for \(-1\le t\le1\)
and the four quarter rotations. The repeated coverage is harmless.
The state direction uses eight initial bins before subdivision.
The quadratic fallback uses 16 bins per rotation. Clamp the circle
components to \([-1,1]\) and use \(|y|\le 1/B\). Every adaptive split
uses the same internal floating-point value in both child intervals.
A depth or work overrun fails the test.

The six rows above used respectively 6,628, 349, 765, 15,988, 525
and 306 successful leaf boxes, in addition to the 256 monotonicity
boxes. These are inequalities conditional on the cut. They provide
no coverage of the initial data before the cut.

## 5. A necessary bound through the negative end

The following estimate tests states on both sides of \(R=0\).
Near \(R=-1\) it subtracts the first radial correction, so the
remaining angular amplitude allowed on a stable shot becomes small.
In particular it supplies a rejection test when that amplitude is
too large to apply a transversality test near the double end.

**Computer-assisted theorem.** Suppose \(.40\le m\le.45\).
At a cut on a stable shot suppose
\[
       M\le.004,\qquad p\le.005,\qquad |R|\le1.1,\qquad |E|\le.1.
\]
Write \(h=S(E,Z)\), \(Y=p+1.5dEZ+.75zR E^2\),
\(a_0=\eta/6\) with \(\eta\) as in §4.
For **both** pairs \((\kappa,C_0)=(.8,.125),(.95,1)\), put
\[
       W=1+R-a_0 p+C_0p^2 .
\]
At this cut and for the whole future the following bounds hold.
\[
      W\ge0,\qquad WY\ge\kappa h^2,\qquad
               h^2\le\frac{Wp}{\kappa-.30 W}.                 \tag{4}
\]
Here \(C_0\) is a comparison coefficient, independent of the
angular level. In particular if \(1+R-a_0 p\le p^2\), the first
pair requires \(h<1.2p^{3/2}\) for nonconstant shots.

### Controlling the future

Use [the second checker](mid_cone_return.cpp) with the same interval
arithmetic as in §4. For \(d\in[7/16,19/32]\), covering this
\(m\) range, the checker verifies on \(M\le.004,\ |E|\le.10\)
that
\[
 \begin{gathered}
 .97<F<1.03,\quad .35<D_{UU}(U,0)/2<.60,\qquad
 |D_E(U,0)|\le.30 M^2,\quad
 2.45<D_{EE}/(2\Omega^2)<3.90 .
 \end{gathered}
\]
Use 16 bins in \(d\) and 16 in \(E\) and the remainders of §4.
In particular \(D_E(U,0)=z M^2 T(f c^2\phi_2)\)
at arguments \(-z M c_i\). For \(|R|\le1.1\),
\(|\alpha|\le.215,\ .75d/(\Omega B)\le.30\).
Thus in the coordinates \(x,y,v,w\) of §2,
\[
 V_1=1-dRxy=\Omega^2x^2+y^2\in[.81,1.28],\qquad
        Y=p+\theta h^2,\qquad \theta=1.5d x w,\quad |\theta|\le.30.
\]
From \(M+Rp=(D+2M+3Z^2)/2\) we obtain
\[
                h^2\le M+Rp\le2.6 h^2+.35 M^2 .             \tag{5}
\]
Indeed the contribution of the constant and linear terms in \(E\)
to the right hand expression for \(M+Rp\) lies in
\([.16,.315]M^2\). For the angular part use
\(1/(1+|\alpha|)\le V_1\le1/(1-|\alpha|)\).

The \(M\) bound persists by monotonicity. While \(|E|\le.10\),
\(R'\le1.03-R^2\), so \(R\le1.1\) and \(p'\le1.1p\) imply
\(p\le.005+1.1\int p\le.0094<.01\). Here the integral begins
at the cut and is bounded by the initial \(M\). Regardless of
a lower bound for \(R\), the potential estimates imply
\(2.45\Omega^2 E^2\le2M+2Rp\le.030\), closing the continuation
in \(E\). Now the positive limit of \(R\) forces \(R\ge-1.1\),
since otherwise it could never return. In particular \(|W|\le2.11\).
The constant case of (4) follows at once, with \(R\ge1\) for
the regular constant solution.

### The barrier derivative

For the nonconstant case \(p>0\). Write
\(\mathcal B=WY-\kappa h^2\),
\(H_*=(D_E-6\Omega^2 E)/(6d)\). Exact differentiation gives
\[
 \begin{aligned}
 Y'&=RY-1.5h^2+.75 z (R'-R^2) E^2-1.5d E H_* ,\\
 (h^2)'&=-R h^2+d R' E Z-2h w H_* .
 \end{aligned}
\]
At sufficiently late times \(R\to1,\ R'\to0\), (5) gives
\(p,M=O(h^2)\), and \(H_*=O(h^2)\) by the Taylor bounds.
Here \(h>0\) as \(R>0\). Since \(W\to2,\ W'\to0\), we have
\((\mathcal B'-R\mathcal B)/h^2\le-3+2\kappa+o(1)<0\).
Integrating with the positive integrating factor from infinity
gives \(\mathcal B>0\) at late times. It suffices to prove
\(\mathcal B'<0\) at any zero. Indeed that prevents crossing
to positive values in forward time. Once \(\mathcal B\ge0\),
\(Wp\ge(\kappa-W\theta)h^2\), giving (4).

The derivative check retains small terms even as \(p,h\to0\).
At a zero \(Wp=(\kappa-W\theta)h^2\) implies \(W\ge0\).
Set
\[
 n=\max(\sqrt p,h/\sqrt p),\quad X=\sqrt p/n,\quad L=h/(n\sqrt p),
 \quad u_*=n^2 X,\quad\mu=M/p,\quad Q_*=\mu X .
\]
Here \(L\) is a local parameter in this calculation only. Then
\(0<X\le1,\ 0\le L\le1,\ \max(X,L)=1,\ p=n^2X^2,\ h=u_*L\).
If \(h=0\) take any unit \((v,w)\) for the angular direction.
Use the contact relation and the following scaled expressions.
\[
 \begin{gathered}
 l_2=n^2L^2=\frac W{\kappa-W\theta}\le
          \frac{2.11}{.8-.30\cdot2.11}<16,\quad
 D_1=Y/p=1+\theta l_2=\kappa/(\kappa-W\theta),\\
 w_0=W/n^2=\kappa L^2/D_1,\qquad
 b=w_0+(a_0-C_0p)X^2=(1+R)/n^2 .
 \end{gathered}
\]
In particular \(n\le4\), and \(D_1\in[\kappa/(\kappa+.30\cdot2.11),10]\).
By (5), \(\mu\in-R+[1,2.6]l_2+[0,.002](1.1+2.6l_2)\).
Indeed \(.35 M\le.0014\) so dividing by \(1-.35M\) costs
a factor below 1.002. Hence \(\mu<50\) and
\(Q_*\le\sqrt{.004\cdot1.002(1.1+2.6n^2)}/n\le.07/n+.11\).

Now use \(\lambda_i=f_i Lx-c_iQ_*\), with \(\phi_j\)
evaluated at \(z u_*\lambda_i\), and put
\[
 F_2=T(c\lambda^2\phi_2)/2,\qquad H_2=d T(f\lambda^2\phi_2)/6,
 \qquad V_3=T(\lambda^3\phi_3).
\]
Thus \(H_*=u_*^2 H_2\). From the energy and Riccati equations,
\[
 \begin{aligned}
 \mu&=-R+1.5l_2V_1+\eta M\mu/4+z n^2 u_* V_3/2,\\
 r_1=R'/n^2&=(1-R)b-X^2(\eta\mu/2-z n^2 F_2),\\
 W_0=\frac{W'-(1-R)W}{n^4X^2}
 &=a_0 b+C_0(3R-1)X^2+(\eta/2-6C_0p)L^2y^2
       -.75\eta V_1 L^2\\
 &\hspace{6mm}-(\eta Q_*)^2/8+z F_2-z\eta u_*V_3/4 .
 \end{aligned}
\]
The last identity uses \(W'=R'-(a_0-2C_0p)(Rp-3Z^2)\) and
the first identity to cancel the terms linear in \(p\).
It gives the final expression checked to be strictly negative on
every surviving box.
\[
 \begin{aligned}
 \frac{\mathcal B'}{n^6 X^2}
  &=W_0 X^2 D_1+\kappa b L^2
    +w_0\left[(-1.5+.75 z(R'-R^2)x^2)L^2
                        -1.5d u_* Lx H_2\right]\\
  &\hspace{6mm}-\kappa d r_1 L^2xy+2\kappa X L w H_2.
 \end{aligned}
\]
This form is regular even on the added boundaries \(n=0\) and
\(X=0\). They are included only for enclosure.

### Replay of the negative-end bound

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math mid_cone_return.cpp -o /tmp/pc3461-return-check
/tmp/pc3461-return-check
~~~

For \(X=1\) use \(0\le n\le1/8\) since \(p\le.01\).
For \(L=1\) use \(0\le n\le4\). Each starts with bins of width
\(1/16\) in \(n\), eight bins in the free one of \(X,L\), and
the same circle cover as §4. At contact the \(R\) constraint is
reapplied three times, each time enclosing the whole interval
consistent with the previous enclosure. A disjoint intersection
excludes the box. An oversized Taylor argument or failure to
verify negativity requires both child boxes. Under the same arithmetic
assumptions as §4, the two checks completed with 68,078 and 69,254
cells respectively. The proof uses only necessary conditions for a
stable shot and does not guarantee transversality on this part of
the trajectory.

## 6. A larger positive-end test using angular decay

The angular variational cone can widen as the orbit approaches its
limit. This gives larger cuts on the same interval of \(m\) as §5.

**Computer-assisted theorem.** For \(.40\le m\le.45\) take any
of the following rows. With \(h=S(E,Z)\), use exactly (1) at the
cut. The conclusions (2) hold. A variation at fixed \(m\) satisfying
the linearized constraint is transverse if
\[
 \delta p\ne0,\qquad |\delta R|\le D_*|\delta p|,\qquad
          h\, S(\delta E,\delta Z)\le c_*|\delta p| .           \tag{6}
\]

| \(r\) | \(s_*\) | \(c_*\) | \(D_*\) | \(k\) |
|---:|---:|---:|---:|---:|
| .89 | .38 | .16 | .45 | 2.80 |
| .89 | .35 | .16 | .60 | 2.80 |
| .89 | .30 | .16 | .75 | 2.80 |
| .89 | .24 | .16 | 1 | 2.80 |
| .89 | .20 | .16 | 1.50 | 2.80 |
| .85 | .33 | .16 | .55 | 2.80 |
| .85 | .28 | .16 | .75 | 2.80 |
| .80 | .25 | .16 | .75 | 2.80 |
| .80 | .22 | .16 | 1 | 2.80 |
| .80 | .17 | .16 | 1.50 | 2.80 |
| .70 | .19 | .16 | 1 | 3.50 |
| .60 | .15 | .16 | 1 | 4 |
| .55 | .13 | .15 | 1 | 4.20 |
| .50 | .12 | .13 | 1 | 4.50 |
| .45 | .10 | .12 | 1 | 5 |
| .40 | .08 | .10 | 1 | 5.75 |
| .35 | .07 | .09 | 1 | 6.50 |
| .30 | .06 | .07 | 1 | 7.60 |

For example, the second row accepts angular variations of norm
at most \(16|\delta p|/35\) at \(h=.35\), and up to
\(|\delta p|\) at \(h=.16\).

The proof of (2) is as in §2. Now \(d\in[7/16,19/32]\), so
\(.38/(\Omega B)<.26\), and the monotonicity estimate is checked
on \(|E|\le.26\). When \(3.2h^2>.30\), the bound \(\mu<3.2\) is
automatic. All the other computations establishing (2) retain their
form. At \(h=0\) the shot has \(M=p=E=Z=0\) identically as above,
and then \((\delta p)'=R\delta p\) suffices.

For \(h>0\) normalize to \(\delta p=1\) and parameterize
\((h\epsilon,h\zeta)\) by the disk of §3 with \(C=c_*\).
Write \(q_h=-h'/h=(R-dR'xy+2wH)/2\). The normalized angular
derivative at \(hN=c_*\) is
\[
 (hN)'=-(R/2+q_h)c_*+
       dR'(h\epsilon)(h\zeta)/(2c_*)-
       l(hYZ+hB_1 X+B_2 h\epsilon).
\]
Consequently the same two circle tests as in §3 apply after making
the following substitutions.

* In \(X_j,X_l,P_j,P_l\) replace \(Z\) by \(y=Z/h\) and \(D_E\)
  by \(D_E/h=6\Omega^2x+6dH\).
* On the \(Y\) boundaries replace \(3dB_1 e_1\) by
  \(3d(B_1/h)e_1\). Here \(B_1/h=dT(cf\lambda\phi_1)/6\).
* In the angular quadratic replace \(1.5R+pY\) by
  \(1.5R+pY+q_h\), and \(YZ+B_1X\) by \(h(YZ+B_1 X)\), including
  all three coefficients of \(X\).

These strict inequalities hold even when the radial variation first
decreases. In fact its relative derivative is bounded below by
\[
      \frac{(\delta p)'}{\delta p}\ge R-pD_*-\frac{6c_*}{B^2}.
\]
This bound prevents a zero in finite time as long as (6) holds. The
strict boundary signs therefore give forward invariance. On a stable
shot the lower bound tends to
\(1-6c_* /(1-(d/(2\Omega))^2)>0\), as also verified by the checker.
Hence \(|\delta p|\) eventually grows exponentially. This proves
transversality.

The command in §4 runs all these tests too. The monotonicity and
limiting estimates use 16 bins in \(d\), and monotonicity uses
16 bins in \(E\). The main check starts with eight \(d\) bins.
For the angular quadratic the fallback uses 192 bins per rotation.
The 18 rows used a total of 77,256 cells, counting both successful
leaves and subdivided cells. As with (3), applying (6) to an
initial-data family requires separate, rigorous enclosures up to
the test cut.

## 7. An angular bound from the radial coordinate alone

**Corollary.** On a nonconstant regular stable half-line with
\(.40\le m\le.45\), at every cut with \(R\le-.99947\),
\[
             S(E,Z)<1.35(1+R).
\]

In fact [the global radial estimate](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
gives \(R>-1\) and \(M<.004\). Since \(2Rp=D+3Z^2\), we have
\(D<0\). On \(|E|\le.10\) the local potential estimates in §5
give \(D\ge-2M+2.45\Omega^2 E^2\). In particular \(D>0\) at
\(E=\pm.10\), while \(D<0\) at \(E=0\) by \(F>0\) and \(M>0\).
For fixed \(U\), \(e^{2\chi}z^2D=6G+L+J-4\) is strictly convex
in \(E\), since the three variable terms are positive exponentials.
Its negative set is therefore contained in \(|E|<.10\). It follows
that \(p\le M/|R|<.005\).

We can now apply (4) with \((\kappa,C_0)=(.95,1)\). Here
\(a_0\ge.15\), so for \(b=1+R\in(0,.00053]\),
\[
  0\le W\le b-.145p,\qquad
  S(E,Z)^2\le\frac{(b-.145p)p}{.95-.30b}
       \le\frac{b^2}{.58(.95-.30b)} < (1.35b)^2.
\]
This allows a direct rejection near the negative equilibrium without
resolving the difference \(1+R-a_0p\). Where that difference can be
enclosed tightly, (4) can give a stronger test.
