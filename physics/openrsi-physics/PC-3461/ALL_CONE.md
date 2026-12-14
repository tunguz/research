# An incoming test uniform in frequency and passage time

Use [the canonical variables](MID_CONE.md#1-statement) for a
nonconstant regular stable half-line, with \(z=d^2=3m-1>0\),
\(\Omega^2=6-8m\), \(M=-U\), and define
\[
 \begin{gathered}
 h=\frac{m(1-m)}{2-m},\quad f=\sqrt{1-hM},\quad
 L=\frac{1-1.5hM}{f},\quad B=Z+dRE/2,\quad H=\sqrt{\Omega^2-zR^2/4},\\
 X=U+.75z E^2,\qquad Y=p+1.5dEB .
 \end{gathered}
\]
Here \(L\) refers to a derivative of \(Mf\) with respect to \(M\).
In particular it is distinct from the physical field \(P/G\).

**Computer-assisted theorem.** Choose one row. Suppose at a cut
\[
       d\le d_*,\qquad M\le M_*,\qquad p\le2,\qquad
             |E|\le1.5,\qquad R\le1.2 .                       \tag{1}
\]
Then at the cut and throughout the future,
\[
          |Y-Mf+.75 z L E^2|\le g z M,\qquad Y>.4M,\quad p>.2M .
                                                                  \tag{2}
\]
A variation at fixed \(m\) is transverse to the stable manifold if
at the cut, with \(D_1=\delta Y+L\delta X\),
\[
 \begin{aligned}
 &D_1\ne0,\quad |\delta X|\le K|D_1|,\quad
           |Y\delta R|\le (a-b\sqrt M)|D_1|,\\
 &M\big(H^2(\delta E)^2+(\delta B)^2\big)\le C^2 D_1^2 .
 \end{aligned}                                                    \tag{3}
\]
Here \(\delta B=\delta Z+d(R\delta E+E\delta R)/2\),
\(\delta X=\delta U+1.5z E\delta E\), and
\(\delta Y=\delta p+1.5d(B\delta E+E\delta B)\).
The letter \(K\) in the table is a cone width.

| \(d_*\) | \(M_*\) | \(K\) | \(C\) | \(a\) | \(b\) | \(g\) |
|---:|---:|---:|---:|---:|---:|---:|
| .08 | 2 | 8.50 | 19.50 | 25.10 | 14.90 | 1.90 |
| .10 | 2 | 5 | 13.30 | 18 | 10.50 | 1.90 |
| .11 | 2 | 4.50 | 10.40 | 13.90 | 8.23 | 1.90 |
| .12 | 2 | 3.80 | 10 | 13.50 | 8.20 | 1.90 |
| .13 | 2 | 3 | 7.20 | 9.90 | 6.01 | 1.90 |
| .15 | 2 | 2.50 | 5.80 | 7.80 | 4.70 | 1.90 |
| .17 | 2 | 2.05 | 4.40 | 6.40 | 3.85 | 1.90 |
| .19 | 2 | 1.75 | 3.40 | 5.20 | 3.05 | 1.90 |
| .20 | 2 | 1.50 | 2.85 | 4.65 | 2.65 | 1.90 |
| .21 | 2 | 1.30 | 2.40 | 4.11 | 2.51 | 1.90 |
| .25 | 2 | 1.14 | 2 | 3.70 | 2.20 | 1.65 |
| .25 | 1.50 | 1.35 | 2 | 3.90 | 2.25 | 1.90 |
| .28 | 1.50 | 1.18 | 1.75 | 3.40 | 2 | 1.70 |
| .30 | 1.20 | 1.19 | 1.72 | 3.10 | 1.81 | 1.68 |

The theorem includes arbitrarily small \(d\) and arbitrarily long
passages near \(R=-1\). The proof uses the weight \(Y\) for
\(\delta R\) and keeps \(\delta X\) as an independent variable,
avoiding division by \(D_U/2+R\) near the double end.
Like [the earlier canonical test](ADS_CANONICAL.md), it is a
sufficient test at a cut. It does not by itself prove that all
regular shots reach (1) with a prescribed variation satisfying
(3). The interval verification is outside Lean.

## 1. Stable states

Let \(D\) be the canonical potential, \(F=D_U/2\), \(A=D_{UU}/2\).
We use the equations and normalized exponential remainders
of [the positive test](MID_CONE.md#4-verification-details).
In particular
\[
 R'=F-R^2,\quad M'=-p,\quad p'=Rp-3Z^2,\quad
 d E'=Z,\quad Z'=-RZ-D_E/(6d),\quad 2Rp=D+3Z^2 ,
\]
\[
        X'=Y-.75z RE^2,\qquad Y'=D/2-ED_E/4+.75zR'E^2 .
\]
On a nonconstant stable solution \(p,M>0\), and
\(R>-1\) by [the global radial inequality](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).
For \(0\le M\le2,\ |E|\le1.5,\ 0\le d\le.30\), write
\[
 D=-2M+M^2(b_0+b_1 E)+b_2 E^2
\]
using [the exact exponential formulas](CROSS_CONE.md#2-bounds-on-stable-shots).
The checker verifies
\[
 F<1.21,\quad A>.20,\quad b_0>.28,\quad |b_1|<.16,
 \quad b_2>2.3\Omega^2,\quad \Omega^2>3.08,\quad .75d/\Omega<.14 .
\]
Thus \(R\le1.2\) persists, and integrating \(p'\le1.2 p\)
gives \(p\le2+1.2M_*\le4.4\). At \(|E|=1.5\),
\(D\ge-4+2.3\Omega^2E^2>2(1.2)(4.4)\), impossible.
This proves continuation of all these bounds.

Consider \(W_r=Y-Mf+.75z L E^2-rzM\), for \(r=\pm g\).
At late times the energy gives
\(M+p=1.5(\Omega^2 E^2+Z^2)+o(M+p)\). Indeed
\(E^2+Z^2=O(M+p)\) by the preceding bounds. Thus at fixed \(d>0\)
\[
   W_r'-W_r=rz(M+p)-1.5z E^2+o(M+p)
\]
has the sign of \(r\), since \(g>1/\Omega^2\).
Integrate with factor \(e^{-t}\) from infinity. This gives
\(W_g<0<W_{-g}\) eventually. To propagate the bounds backwards
it suffices to check the sign of \(W_r'\) at all its zeros.

Set \(s=\sqrt M,\ x=E/s,\ y=Z/s,\ j=Y/M,\ q=p/M\).
Take \(w=\pm g\) for the two boundary tests, then \(|w|\le g\)
in the cone test, with
\[
 j=f+z(w-.75L x^2),\qquad q=j-1.5d x(y+dRx/2).
\]
Write \((x,y)=t(v_1,v_2)\) with \(\Omega^2v_1^2+v_2^2=1\)
and \(\theta=1.5d v_1(v_2+dRv_1/2)\).
Since \(R\theta\ge-.14|R|\) and \(0<L\le1\),
\[
 t^2\le\frac{2+2(1.2)(1+.09\cdot1.90)}{2.3-2(1.2)(.14)}<1.7^2.
\]
This follows by using \(2Rq\ge-2+2.3 t^2\). For a tighter
enclosure use the exact identity
\[
 t^2=\frac{2+2R(f+zw)-M b_0-s M b_1 t v_1}
              {3+2R(\theta+.75zL v_1^2)+(b_2-3\Omega^2)v_1^2}.
\]

Use \(\langle\cdot\rangle\) for the four-term weighted sum
from [the canonical potential](ADS_CANONICAL.md#2-the-slow-equations),
with weights \(v_i\) there and exponent coefficients \(c_i,f_i\).
Within this sum write \(c,f_i\) for the exponent coefficients of
the current term and \(r=f_i x-cs\). Evaluate \(\phi_j\) at
\(zs r\) as in [the positive test](MID_CONE.md#4-verification-details).
Define
\[
 \begin{gathered}
 J_0=\langle r^2(r\phi_3/2-x f_i\phi_2/4)\rangle,\quad
 F_1=\langle c r^2\phi_2\rangle,\quad V_x=\langle f_i r^2\phi_2\rangle,\\
 L_0=\langle f_i r(r\phi_2-x f_i\phi_1)\rangle/4,\quad
 L_x=-dL/dM=h(1.5-.5L/f)/f,\qquad b_0^*=(1-L)/M=h(1.5-1/(1+f))/f .
 \end{gathered}
\]
The exact Taylor formulas give
\(Y'/M=-1+1.5hM+zs J_0+.75z R'x^2\).
At a zero of \(W_w\), with \(w=\pm g\), this implies
\[
 W_w'/(zM)=s J_0+.75(R'-L(R+L)+L_x M q)x^2+(L+q)w .
\]
The checker verifies the two required signs and then
\(j>.4,\ q>.2\) throughout the region, proving (2).

## 2. The cone

Multiply the variation by a constant to make \(D_1=1\) at the
instant under test. This leaves all ensuing derivatives ordinary
linearized derivatives at that instant. Set
\[
 k=\delta X,\quad T=Y\delta R,\quad
 \xi=s H\delta E,\quad \nu=s\delta B,\quad N=\sqrt{\xi^2+\nu^2},
 \quad a_*=a-bs .
\]
Use
\[
 B_1=D_{UE}/(6d),\qquad B_2=(D_{EE}-6\Omega^2)/(6d),\qquad
 V_E=3d B_1/s,\qquad \kappa=s(.5d E A-B_1).
\]
As in the positive test, the normalized expressions
\(B_1/s,B_2\) extend continuously to \(s=0,d=0\) by the moment
identities. Since \(\delta U=k-1.5z x\xi/H\),
\[
 \begin{aligned}
 k'&=1-Lk-.75z(x^2T/j+2R x\xi/H),\\
 T'&=(Y'/Y-2R)T+M j(Ak+(V_E-1.5z x A)\xi/H).
 \end{aligned}
\]

Write \(P=D_1'\). The exact formulas used in the checker are
\[
 \begin{aligned}
 P&=L+P_Kk+P_T T+P_x\xi,\quad P_K=M p_k,\quad P_T=t^2 p_t,\quad
 P_x=s p_x+(1+R)p_g,\\
 p_k&=zF_1/2-1.5d x B_1/s+.75z x^2 A+L_x(q-f),\\
 p_t&=-.75z(2R+L)v_1^2/j,\qquad p_g=-1.5z x R/H,\\
 p_x&=\frac{z}{H}\left[
 L_0+1.5s x(R b_0^*+1.5d x B_1/s-.75z x^2 A)
                  +.75s x^2 V_E\right].
 \end{aligned}
\]
For verification, \((Y')_U=F-1.5d E B_1+.75zE^2 A\) and
\((D_E-E D_{EE})/4=zM L_0\).
Differentiate \(Y'\), add \(L\delta X'+L_x p k\), and use
\(F=1-3hM+z M F_1/2\) and \(L^2-M f L_x=1-3hM\).
Here \(L\) multiplies the variation of \(X\), so there is no
\(\delta L\) term in \(D_1\).

The checker verifies \(a_*>0\) and
\(L-K|P_K|-a_*|P_T|-C|P_x|>.10\). Thus \(P>.10\)
throughout the cone. At \(k=iK\), \(i=\pm1\), the minimum
of \(KP-i k'\) is
\[
 K(2L+iKP_K)-i-a_*|KP_T+i .75z x^2/j|
                          -C|KP_x+i1.5z R x/H|.
\]
Both signs give a strictly positive result.

For the boundary \(T=i a_*\), use
\[
 Rj-Y'/M=t^2 T_0+zs x V_x/4,\qquad
 T_0=1.5+.75z(2R^2-F)v_1^2+1.5dR v_1v_2 .
\]
This is the energy identity applied to the formula for \(Y'\).
It gives \(a_*P+a_*'-iT'\ge(1+R)c_1+t^2c_2+s c_3\), where
\[
 \begin{aligned}
 c_1&=a_*(1-C|p_g|),\qquad c_2=a_*(T_0/j-a_*|p_t|),\\
 c_3&=bq/2-sa_* b_0^*+a_* z x V_x/(4j)-sK(jA+a_*|p_k|)\\
    &\hspace{20mm}- C\big(a_*|p_x|+s|j(V_E-1.5z x A)/H|\big).
 \end{aligned}
\]
Here \(a_*'=bsq/2\). The split into three nonnegative
weights handles \(R\to-1, s,t\to0\). The checker verifies either
strict positivity of each coefficient, sufficient because \(s>0\),
or strict positivity of the sum.

Finally the [sheared angular equations](CROSS_CONE.md#3-the-variational-cone)
give, after substituting \(\delta U\),
\[
 \begin{aligned}
 NN'&=-(R+q)N^2/2+D_{11}\xi^2+D_{12}\xi\nu+\kappa k\nu
        -\tfrac12(Hx\xi+(y+1.5dRx)\nu)T/j,\\
 D_{11}&=-zR R'/(4H^2),\\
 D_{12}&=(.5dR'-B_2+.5d E s V_E-1.5z x\kappa)/H .
 \end{aligned}
\]
At \(N=C\), check \(P-N'/C>0\). This is affine in
\((k,T)\), so only the four corners need testing. At each
corner the expression is a quadratic on the unit circle
\((\xi/C,\nu/C)\). Use the smaller-eigenvalue bound and
circle-sector fallback of [the positive test](MID_CONE.md#3-the-cone-calculation).

Every face therefore points strictly inwards in ratios to \(D_1\).
By continuation, \(|D_1|\) grows at exponential rate at least .10.
A variation tangent to the stable manifold decays, a contradiction.
A change in the time of the cut adds a multiple of the flow vector,
so the conclusion also applies to cuts given by a different parameter.

## 3. Replay

The [checker](all_cone.cpp) includes the interval primitives of
[mid_cone.cpp](mid_cone.cpp) with the same arithmetic assumptions,
including binary64 round-to-nearest and correctly rounded square root.
The first bound uses 8 bins of \(d\), 16 of \(M\), and 96 of
\(E\). For each row use the full intervals of \(R,s,w,d\) and 16
bins per quarter rotation in the rational circle parameter. Apply the
energy identity three times, intersecting with the earlier interval.
An empty intersection discards a cell. Otherwise require all
applicable strict signs, subdividing until they hold throughout.
The fallback for the quadratic uses 32 bins per quarter rotation.

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math all_cone.cpp -o /tmp/pc3461-all-cone
/tmp/pc3461-all-cone
~~~

The 14 rows passed with respectively 10,737, 11,571, 10,349,
25,712, 8,508, 16,820, 21,166, 26,150, 23,678, 15,349, 160,955,
50,163, 127,403 and 375,628 accepted leaves.

## 4. An unconditional reverse bound on the upper angular band

**Additional computer-assisted theorem.** In the canonical coordinates
of [the exterior proof](ADS_EXTERIOR.md), every regular stable shot
with \(5/64\le d\le1/4\) satisfies
\[
             0\le M_i<12,\qquad |e_i|<2.5d^{3/2}                  \tag{4}
\]
at its regular axis. Thus the same bounds hold for **all**
\(0<d\le1/4\) by [the previous upper strip](PROJECTED_STRIP.md#1-direction-tested).
This is a global input bound for a possible transversality calculation.
It makes no assumption on the number of oscillations, the initial
slope of the angular variable, or accessibility of the shot.

Take the nonconstant case. Write \(N=M-.75z E^2\),
\(r=dR\), \(J=D/2-ED_E/4\). Then
\[
 N'=-Y+.75 zR E^2,\quad Y'=J+.75z(F-R^2)E^2,
 \quad 2RY=D+3B^2+.75r^2 E^2.                                   \tag{5}
\]
Continue backwards from infinity while
\(M\le10,\ \sqrt d |E|\le1.9,\ r\le2\). In this box
\[
 F\le1.35-.15M,\quad D\ge -2M+.31M^2+7E^2,\qquad
             J\ge -M+.15M^2-4.5z|E|^3.                          \tag{6}
\]
Here and in §5 the [reverse checker](all_cone_reverse.cpp) uses the
same arithmetic as §3. For (6) let
\(u=-zcM,\ v=zf_i E,\ W=f_i^2 e^u\) inside the sum of §1. The
formulas are
\[
\begin{aligned}
 b_0&=\langle c^2\phi_2(u)\rangle,\qquad
 b_1=z\langle f_i c^2\phi_2(u)\rangle,\qquad b_2=\langle W\phi_2(v)\rangle,\\
 b_3&=z\langle f_i W(\phi_3(v)/2-\phi_2(v)/4)\rangle,\\
 D&=-2M+M^2(b_0+b_1E)+b_2E^2,\quad
 J=-M+M^2(b_0/2+b_1E/4)+b_3 E^3,\\
 F&=1-3h M+\tfrac12 z\langle c(c^2M^2\phi_2(u)-cf_iME\phi_1(u)
                                  +WE^2\phi_2(v))\rangle .
\end{aligned}
\]
The checker uses 24, 80 and 128 bins in \(d,M,\sqrt d E\).
For the third bound it verifies \(0<b_3<4.5z\) and
\[
   (b_0/2+b_1E/4-.15)M^2+(b_3-4.5z)\min(E,0)E^2\ge0.
\]
For both the second and third bounds, nonnegative coefficients
suffice when one or both variables can vanish.

### Up to the crossing \(R=2\)

Write \(A_0=1.28, B_0=.145, f_0=\sqrt{A_0-B_0 N}\). While
\(R\le2\) we claim
\[
              0<N<A_0/B_0,\qquad Y<N f_0.                       \tag{7}
\]
In this paragraph \(R\le2\) persists forward by (6).
At late times §1 with the first \(d_*=.25\) row gives
\(Y\le1.104M-.75z L E^2\) with \(L>.9, R\le1.2\).
By (5)–(6), \(E^2\le .67 M\) for \(R\ge0\). At \(R<0\) use
\(D\le0\) from the unsheared energy instead. Hence
\(N>.968M, Y<1.112N\), giving (7) eventually.

While (7) holds, including its boundary, \(Y\le\max N f_0<4\).
For \(R\ge0\) equation (5) gives
\[
  (7-1.5 z)E^2\le (2+4\sqrt{A_0})N,\quad
  7E^2\le16+3.23 .
\]
The same bounds hold for \(R<0\) by \(D\le0\). Thus
\(E^2\le N, |E|<1.66, M<9\). The endpoint \(N=0\)
would force \(M=0\). At \(N=A_0/B_0\) one has \(D>0\),
whence \(R,Y>0\), also impossible. For \(R\ge0\), (5) gives
\[
 |Y-p|\le .164d\,(2RY+2M-.31M^2)                              \tag{8}
\]
since \(.75/\sqrt{21}<.164\). For \(R<0\), (6) and \(D+3Z^2\le0\)
give \(7E^2+3Z^2\le3.23\). In either case \(p<5\).

It remains to check the derivative at contact \(Y=N f_0\).
Put \(x=E/\sqrt N, X_0=.75z x^2, a_0=1+X_0\).
The expression \((Y-Nf_0)'/N\) is exactly
\[
 A_0-1+N[a_0^2(b_0/2+b_1 E/4)-1.5B_0]+x^2 E b_3
 +X_0\left(F-R^2-1-R\frac{A_0-1.5B_0 N}{f_0}\right).
\]
The checker verifies strict positivity by subdivision in \(d,N,R,x\),
starting with \([5/64,1/4]\times[0,A_0/B_0]\times[-1,2]\times[-2,2]\).
It discards impossible cells by the preceding bounds and the
inequalities \(D/N+R^2X_0\le2Rf_0\) and \(D\le0\) when \(R\le0\).
If \(R\ge0\) and \(A_0-1.5 B_0 N\le0\) it drops the nonnegative last
fraction with its sign, avoiding the singularity. This proves (7)
by backward continuation and closes the box up to \(R=2\).

## 5. Reverse comparison from \(R=2\) to \(r=2\)

Subscript \(b\) denotes the crossing \(R=2\).
Use the increasing reverse variable \(v=.5-1/R\), and
write \(t_*=1/R=.5-v\). The key cancellation is
\[
 \frac{dY}{dv}=\frac{-J}{1-Ft_*^2}+.75r^2 E^2,\qquad
 \frac{dM}{dv}=\frac p{1-F t_*^2}.
\]
It removes the large \(R^2\) from the angular contribution to
the first derivative. As \(M\ge M_b\ge N_b\), let
\[
 H(c)=\max_{M\ge N_b}(M-cM^2)
  =\frac1{4c}-c\max(0,N_b-1/(2c))^2,\qquad D_0=2H(.155).
\]
At the crossing take upper bounds
\[
 Y_b\le Y_0=N_b\sqrt{A_0-B_0 N_b},\qquad
 M_b\le N_b+.75z\max(0,4Y_0+D_0)/7 .
\]

The checker uses 96 equal bins in \(d\) and 128 in \(N_b\), each
with 512 equal steps in \(v\) of size \(\Delta=(.5-.5d)/512\).
Use the lower endpoint of the \(N_b\) bin in \(H\).
Starting with the upper bounds \(Y_j,M_j\) at the beginning
of a step, bootstrap \(Y\le T=Y_j+.20\) over the step.
With the entire step interval for \(t_*\), enclose
\[
 U_*=1-(1.35-.15N_b)t_*^2>0,\quad W=2T/t_*+D_0,\quad
 C=\frac{\max(0,W)}{7+.75r^2},\quad P_*=T+.164d\max(0,W).
\]
By (5), (6), (8), \(W\ge0, E^2\le C, p\le P_*\).
Take upper endpoints in
\[
 \begin{aligned}
 Y_{j+1}&=Y_j+\Delta\left(
     \frac{\max(0,H(.15)+4.5z C^{3/2})}{U_*}+.75r^2 C\right),\\
 M_{j+1}&=M_j+\Delta P_*/U_* .
 \end{aligned}
\]
These bound the whole step. Each checked upper endpoint of \(Y_{j+1}\)
is strictly below the guess, so the bootstrap closes. A strictly
negative upper bound on \(W\) makes a bin impossible. In the replay
the bound (7) used 11,389 cells and throughout both regions we obtain
\[
       M<9.79,\qquad Y<8,\qquad p<14,\qquad
               |e|<1.85d^{3/2}.                                 \tag{9}
\]
All continuation bounds improve. Since \(R\to+\infty\) at the
regular axis, the crossing \(r=2\) is reached.

## 6. Short transfer to the axis

Use the physical coordinates of [the exterior calculation, §§2–3](ADS_EXTERIOR.md#2-returning-to-a-fixed-volume-cut).
In this section \(a=3m/(4-2m)<.33, b=a^2/6+1/8<.145,\)
\(\rho=1/2-a/3\le.4\), and \(\chi=ae-bu\).
By (9), on the controlled segment
\[
 .92<e^\chi<1.2,\qquad
 0<u_s=e^\chi d^3p<17d^3,\qquad
 e_s=e^\chi z Z,\qquad z |Z|\le z\sqrt{(56/d+3.23)/3}<.545 .
\]
The last bound follows from the unsheared energy with (6).
At \(r=2\),
\[
 Q_x/(2\sqrt Q)=e^\chi(r-a z Z+b d^3p)>1.66 .
\]
The quadratic comparison in the exterior calculation gives
\(x_c\le\sqrt{Q(x_c)}/(1.66+\sqrt{1.66^2-2})\) at that crossing,
so \(Q(x_c)\le x_c+2x_c^2\) implies \(x_c<1/4\).
Thus (9) holds at \(x=1/4\). Here \(Q\in[3/16,3/8], Q_x\ge1/2\),
so \(\widehat r=Q_x/(2\sqrt Q)+a e_s-bu_s>0\).
The formulas \(G=m\exp(\rho u+e), GL/(mL_0)=\exp(2au/3-2e)\)
with physical \(L=P/G, L_0=2(1-m)\) give
\[
 .201<G<.459,\quad |G_x|<1.79G,\quad
 .521<e^u\le1,\qquad .531<GL/(mL_0)<1.619 .
\]
Use \(\sqrt Q\,G_x/G=\rho u_s+e_s\) for the derivative.
By (5) we further have
\[
  6G+L+K/(G^3L^2)-4+3(e_s+\widehat r e/2)^2+.75\widehat r^2 e^2
             <19.25d^3\widehat r
\]
since \(2 e^\chi Y<19.2\).

Write \(g=G(0), P_0=P(0), D_g=K/(2gP_0), v=P_0-2g(1-g)\)
and \(\ell=D_g-2(1-g)(P_0-g)\). By the same jet inequalities,
\[
 G=g+v/4+c\ell,\qquad G_x=v+w\ell,\qquad
 1/48\le c\le1/32,\qquad .119\le w\le1/4
\]
at \(x=1/4\). Here \(0<g\le1\), and
\(g/2+3P_0/16+D_g/48\le1\).
If \(\ell\ge0\), then
\((.119-1.8/32)\ell\le1.8g-.55v\). Using \(v\ge-2g\)
in the resulting upper bound on \(G\) gives \(G<1.95g\), hence
\(g>.102\). Also \(v\le.828, P_0<1.33, \ell<11.2, D_g<14\).
If \(\ell<0\), then \(\ell\ge-2P_0\), so
\[
 P_0\le 3.6G+4g(1-g)<2.66,\quad
 G\le g+G_x/4-\ell/24\le g+.45G+P_0/12 .
\]
Hence \(g>1/32\) and \(D_g<2P_0\).
Both cases give \(P_0>1/1024\) and \(gP_0>.00044\) using \(K>.043\).

The [axis driver](all_cone_axis.py) covers
\([1/32,1]\times[1/1024,3]\times[5/64,1/4]\) in \((g,P_0,d)\).
Each box is accepted by direct inclusion in (4) or excluded by
the preceding necessary inequalities, with decimal bounds relaxed
outwards. It uses the scalar Taylor series and majorant of
[the exterior checker](verify_ads_exterior.cpp) under the same
arithmetic assumptions. For a logarithm of \(a_*>0\) with
\(|v_*|=|(a_*-1)/(a_*+1)|\le1/2\), sum
\(2\sum_{j=0}^{20}v_*^{2j+1}/(2j+1)\) with error at most
\(2(1/2)^{43}/(43\cdot .75)<2^{-46}\). An arithmetic exception
causes subdivision unless a different test succeeds.
The run used 2,403,923 cells, with 206,962 direct inclusions
and 2,086,448 scalar trials. Replay §§4–6 with

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math all_cone_reverse.cpp -o /tmp/pc3461-reverse
/tmp/pc3461-reverse
python3 -B all_cone_axis.py
~~~

## 7. A larger strip with no projected critical points

**Computer-assisted theorem.** For
\[
  0<d\le (19/64)^2,\qquad K((19/64)^2)\le K<32/729,
  \quad K(d)=8m^3(1-m)^2(1-2m),\quad m=(1+d^2)/3 ,
\]
the projected counts \(B^J_+(K)=B^J_-(K)=0\).
For each nonzero signed \(c\) there is exactly one regular
nonconstant stable shot on that level, and it is simple.
The lower angular limit is about \(0.0438857798187717\).
This increases the angular width of the
[previous projected strip](PROJECTED_STRIP.md) by a factor of
\(1.5422\ldots\). It implies the same disk and fiber conclusions
for all sufficiently high orders as [the previous extension](EXTENDED_STRIP.md#5-replay-and-conclusion),
using its compact-band argument. There is no effective order
cutoff here.

We need only the closed band \((18/64)^2\le d\le(19/64)^2\).
The [additional replay](all_cone_strip.py) reuses the programs
above and the [previous projected calculation](verify_projected_strip.py)
with the following changes. All uses of \(d\) have \(\lambda=1\)
in [the inner variables](ADS_INNER.md). There are no auxiliary
faces.

### Smaller initial rectangle on this band

Apply §§4–5 with
\[
   A_0=1.040,\qquad B_0=.134,\qquad r_{\rm cut}=1.8 .
\]
The late-time estimate now uses the \(d_*=.10\) row in §1,
so \(Y\le 1.0148M-.75z L E^2\).
Using \(E^2\le.67M, L>.9\) eventually gives
\(Y<1.016N\), sufficient for the new barrier.
The same contact calculation passes in 171 cells.
In §5 take step \((.5-d/1.8)/512\) and guess \(T=Y_j+.07\).
Over both parts this gives
\[
  M<8.49,\qquad Y<5.45,\qquad p<8.75,\qquad |e|<1.48d^{3/2}.
\]
The first part uses \(N\le1.040/.134\) and \(|E|<1.66\).
Now \(.98<e^\chi<1.03\) and
\(z|Z|\le z\sqrt{(31.5/d+3.23)/3}<.092\).
Thus \(Q_x/(2\sqrt Q)>1.66\) at the new crossing, as required.
Repeat §6 with \(-u\le8.5z, |e|\le1.5d^{3/2}\),
\(u_s\le9.125 d^3\) and \(11.5\) instead of \(19.25\)
in the final energy test, since \(2(1.03)(5.45)<11.5\).
The cover passes with 188,569 cells, 14,630 direct inclusions and
165,488 scalar trials, giving
\[
             -10<\mu=-M_i\le0,\qquad
               |\nu|=|e_i|/d^{3/2}<1.875 .
\]

### Potential and forward bounds

Use the rational moment calculation of
[the previous strip, §1](EXTENDED_STRIP.md#1-the-additional-band-and-the-radial-bounds)
on \(.006\le z\le.00778,\ -.078\le u\le.0156,\ |e|\le.056\).
The same 6, 8 and 12 bins and degree-six Taylor estimate give

| Expression | Enclosure |
|---|---|
| \(D_{UU}\) | \([.71,.87]\) |
| \(D_{EE}\) | \([17.1,23.4]\) |
| \(D_{UUU}/z\) | \([.40,.47]\) |
| \(D_{UUE}/z\) | \([.85,1.1]\) |
| \(D_{UEE}/z\) | \([-1.4,-.14]\) |
| \(D_{EEE}/z\) | \([-68,-35]\) |

Also \(1.82<\Omega<1.826,\ .801<\eta=6h<.805\).
The inner solver checks \(|e|<.055\) on the regular germ to
\(t=1.5d\), or subdivides. This cut is past \(x=1/4\).
Indeed \(e^\chi<1.04\) throughout the germ by \(M\le10\),
so the proper distance to the cut exceeds \(1.5/1.04\),
whereas \(Q\ge x-x^2\) gives distance at most \(\pi/3\) to
\(x=1/4\). The backwards bound above therefore applies after
the germ. In particular \(|e|<.056\) holds for the entire forward
calculation and \(zE^2<1\) after the germ.

Consequently \(D_U\le2,\ D\ge-2M+8.55E^2\) as in the earlier
strip. Use \(1.1M|e|<.71M\) for positive \(M\) and
\(.55M^2|e|\le.355M^2\). Hence \(-1<R\le\coth t\).
For \(t\ge1\) the earlier half-unit test applies with \(R\le1.32\),
giving \(p\le4M\), \(E^2\le1.47M\le1.49N\), \(M\le1.009N\).
Use the two barriers
\[
         N\sqrt{.920-2N/15}\le Y\le N\sqrt{1.080-2N/15}
\]
for \(N\le6\). At late times these inequalities follow from §1,
the \(.10\) row and \(L\to1\) since \(1.90z<.0148\).
Once \(N\le6\), monotonicity of \(M\) keeps \(N<6.1\).
At contact with either barrier, its derivative in \(N\) has
magnitude below \(1.1\) and (5) gives
\(E^2\le.58N, |E|<1.89\). The slow estimates below yield
\[
 \begin{aligned}
 (|Y'+N-N^2/5|+1.1|N'+Y|)/N
 &\le .00125(6.1)+.00778\big(.04(6.1)^2
      +.14(1.02)(6.1)(1.89)\\
 &\quad+3.1(.58)(1.89)+.75(1.32)(2.42)(.58)\big)<.070 .
 \end{aligned}
\]
Thus both strict boundary signs hold. The
[successive-cut comparison](STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box)
applies with these barriers, \(.012\) for the error in
\(N'/N\) since \(.75(.00778)(1.32)(1.49)<.012\), and
\(1.06>\sqrt{1.080}+.012\) for the upper rate.

### Differential enclosures and tangent test

Follow [the inner estimates (5)–(7)](ADS_INNER.md#4-differential-enclosures)
with the following changes.

* Take \(8.1\) in (5) there, since
  \(8.55-.20-9(.75)(.00778)>8.1\). Also \(-10\le X\le2\)
  and \(|D_0'|\le9\) on the relevant interval by the table.
* In the slow equation write \(B_*\) for half the difference
  in parentheses defining \(H_0\) there. The same Taylor
  inequalities give \(|B_*|\le(.55zM+.52|e|)|E|<.073|E|\)
  for \(E\ne0\). Use \(|(B_*)_U|<.04, |(B_*)_E|<.11\),
  from \((1.1|e|+.47(.75)e^2)/2\) and
  \(.55 zM+.7|e|+.375(.87)|e|\).
  Thus the coefficients of \(|E|^3\) in \(|H_0|\) and
  \(E^2\) in \(|(H_0)_E|\) can be taken as \(3.1,9.2\)
  since \(68/24+.75(.073)<3.1\) and
  \(68/8+.75(.11+2(.073))<9.2\). In \(|(H_0)_U|\)
  subtract \(-.77z\) in the integral remainder at cost
  \(.63/8\) before adding the \(B_*\) term, giving
  \(.18\) for the \(E^2\) coefficient.
* Use \(.75\) in place of \(.7\) in the bound for \(E_S\),
  since \(.35+.375(.805)+1.8(.00778)<.75\).
  Relax the \(1.4\) coefficients in \(E_{\delta S}\) and the
  angular estimate to \(1.5\), and the \(68\) there to \(70\).
  The bound \(|D_U|\le2.05+M\) follows from
  \(D_U\ge2-.87M-1.1M|e|-.7zE^2\) and \(zE^2\le1\).
  Use \(1.81\) as a lower bound for \(\Omega\).

Take the direction of [the projected calculation, §1](PROJECTED_STRIP.md#1-direction-tested),
\(\delta\mu=\mu,\ |\delta\nu-\nu|\le .1\sqrt d\,z\mu^2\).
The same curvature proof applies since
\((1-10(.00778)/1.5)/3>.31\) and \((1+.00778)/3<.34\).
The constant cap is omitted, and \(\mu\ge-.00077\)
uses [the upper theorem](UPPER_DISCRIMINANT.md).

For the remaining boxes, replace the old tangent acceptance
by (3) with the \(.10\) row. The same state guards ensure (1),
so \(.68<L<1.00001\). The code carries \(\delta X,\delta Y,\delta R\)
and an upper bound \(n\) for the norm \(A_*\) of the inner proof.
With \(f\ge\sqrt t\, |E|\), the angular norm on the left of
(3) before multiplication by \(\sqrt M\) is bounded by
\[
             (n+.5d f|\delta R|)/\sqrt t .
\]
Indeed \(H\le\Omega\) and the extra term in \(\delta B\) is
\(.5d E\delta R\). Use the interval lower bound for
\(|\delta Y+[.68,1.00001]\delta X|\), requiring positivity,
and test (3) with slightly smaller margins. All other arithmetic
and subdivisions retain the [previous rounding justifications](ADS_INNER.md#6-arithmetic-and-replay).

Replay with the same prerequisites as §3, Python and SymPy.

~~~sh
python3 -B all_cone_strip.py
~~~

The final cover passed with 50,062 tangent tests, 5,058 exclusions
and 24,009,661 trial steps. The previous properness argument now
gives the theorem throughout the enlarged band.
