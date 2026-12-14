# A uniform exclusion at the affine double end

Use the stable half-line of [the discriminant test](ADS_JACOBI.md),
with unit inward slope, and its ordinary axis jets
\[
    g=G(0),\qquad v=G_x(0),\qquad \lambda=G_{xx}(0).
\]
Put \(a=3m-1=\gamma^2,\ K=8m^3(1-m)^2(1-2m)\).

**Theorem.** Suppose \(1/256\le a<1/2\). No regular half-line
tending to \(E_+\) in
\[
          \max\{|g-(1-2m)|,\ |v-a^2|,\ |\lambda|\}\le10^{-260}
                                                               \tag{1}
\]
satisfies the two simultaneous Jacobi conditions for the vanishing
of the stable gradient at fixed \(K\).

In fact throughout (1), the derivative of the stable test at fixed
[reciprocal coordinate \(c\)](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
is nonzero. Thus the local order \(b^J_*\) in that paper vanishes.
Combining this with [the upper estimate](UPPER_DISCRIMINANT.md)
yields an explicit necessary condition at **every** possible nonzero
\(J\)-discriminant contribution in this angular range, proved in §6,
\[
 \boxed{\quad |G_{xx}(0)|>10^{-3000}\sqrt K,\qquad
             |G_{xx}(0)|>10^{-3000}\ \text{if }g\le3/5 .\quad}        \tag{2a}
\]

The radii are deliberately small. The point of the estimate is a
**single explicit neighborhood in ordinary jets** even as \(K\)
tends to zero. In particular (1) does not require a positive
lower bound on \(g\). This is a local exclusion. It does not test
the rest of the axis plane. For smaller \(a\), the
[stable corridor](STABLE_CORRIDOR.md) already handles the whole plane.

The proof uses the [uniform negative-end test](ADS_UNIFORM_BLOCKS.md).
In particular that test supplies the infinite-time estimate after a
finite cut. The argument here reaches that cut, with the necessary
**relative** estimate on the variation of the very small non-affine mode.
Some algebra and numerical margins are checked by
[polar_stable.py](polar_stable.py).

## 1. A direction in the axis plane

Write \(z=1-ax,\ \epsilon=10^{-28},\ \eta=10^{-260}\). A bar denotes
the exact double end
\[
     \bar G=m-az,\qquad \bar Q=x z^2,\qquad \bar Q_x=z(3z-2).
\]
By the [jet formula](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles),
with \(P=v+2g(1-g)\),
\[
       F(g,v,\lambda)=2gP[\lambda+2(1-g)(P-g)]=K.
\]
Write \(N=F_g-3a F_v\). We will use a variation at fixed \(x\)
with \(K,c\) held fixed and \(\delta v+3a\delta g=a^2\), hence
\[
 \delta g=-(a^2 F_v+2gP\delta\lambda)/N,\qquad
 \delta v=a^2-3a\delta g .
\]
At the double end
\[
 \bar N=4m^2(1-m)a(3-4m),\qquad
 \bar F_v=8m(1-2m)(2m^2-2m+1).
\]
On (1), \(N>0.1a,\ 1<F_v/g<20\).
For example the three polynomials \(\bar N/a,\ (6\bar N-\bar F_g)/a\)
and \((20\bar N-a^2\bar F_v/(1-2m))/a\) have lower bounds
\(0.2,0.2,1\) on the closed range, by substituting
\(m=(2+3t)/(6+6t)\) and comparing coefficients. Perturbing the jets
in (1) changes each corresponding expression by less than \(10^{-200}\)
by the polynomial formula.

To see that the normalized variation exists and to bound it, write
\(U=\log(g^2P),\ h_i=-\tfrac12\log P,\ L_*=U_A-U\).
By (1), \(L_*>a\). Indeed \(U_A-U_D>2a\), by differentiating
the expressions for the two pole values with respect to \(m\).
Now \(e^U\le e^{U_D}+5\eta\), and \(e^{U_A}\ge4/81,\ e^{-2a}>1/3\).
Write
\[
 c=(h_{\rm aff}(U)-h_i)/L_*,\qquad
 \lambda=K/(2gP)-2(1-g)(P-g).
\]
Here \(h_{\rm aff}\) is the affine graph from
[the projection formula](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
At fixed \(U\), on the interval of radius \(10^{-10}\) about \(h_i\),
the \(h_i\) derivative of \(\lambda\) is at least \(1/2\), since it equals
\[
        K/(2gP)+2g(P-g)+2(1-g)(2P+g).
\]
The first two partial derivatives (including mixed derivatives) in
\((U,h_i)\) are bounded in magnitude by 100 there. Use
\(g=e^{U/2+h_i},\ P=e^{-2h_i}\), with \(K/(2gP)\) bounded
by the jet formula at the center and multiplied by at most \(1.01\)
on this interval. Thus \(|h_i-h_{\rm aff}|\le2|\lambda|\).
For \(U\le U_A\), \(1/4\le1/2+h'_{\rm aff}\le2/3\) by the
projection formula, since \(\widehat g(U)\le m\le1/2\).

Let a subscript \(c\) here denote differentiation in \(U\) at fixed
\(c\). Then \((h_i)_c=h'_{\rm aff}+c\), so \(g_c\ge g/5\)
and \(|\lambda_c|\le10^5|\lambda|\). For the latter subtract
the zero derivative along \(h_{\rm aff}\), using the partial bounds
above and \(|c|\le2|\lambda|/a\). Consequently
\[
 S=v_c+3a g_c=-(N g_c+2gP\lambda_c)/F_v<-10^{-5}a .
\]
Take \(\delta U=a^2/S\) in this direction. We have
\(|\delta\lambda|\le10^{10}|\lambda|\), so the strict polynomial
margins above yield \(1\le d=\delta v/a^2\le6,\ |\delta g|\le20g\).
The cancellation of \(g\) in \(F_v/g\) allows \(K\) to tend to zero.
For the affine part of the variations one has
\[
 g_1(x)=a(1-d)/3+a^2dx,\qquad
 Q_1(x)=3\delta g\,x^2+\delta v\,x^3,\qquad
             Q_1/\bar Q=(1-z)(1-dz)/z^2 .                       \tag{2}
\]

## 2. Absolute estimates in volume coordinate

Hereafter \(z\ge\epsilon\). Write \(Y=G_{xx}/\lambda\) and
\(W=G_{xxx}/(G\lambda)\). A stable half-line in (1) cannot be affine,
since a bounded affine profile on the half-line is constant, whereas
\(v>0\). From [the scalar mode](TAIL_FACES.md#1-the-finite-domain)
\[
 Y_x=GW,\quad QW_x=-10Y-3Q_xW,\quad Q_{xx}=6G-2,\quad
                  Y(0)=1,\ W(0)=-10/3 .
\]
With \(\zeta=\sqrt{QG/10}\), \(Z=(Y,\zeta W)\),
\(D=(\delta Y,\zeta\delta W)\),
\[
 \begin{aligned}
 Z_x&=MZ,\qquad M=\begin{pmatrix}0&\omega\\-\omega&-b\end{pmatrix},
 \quad \omega=\sqrt{10G/Q},\quad b=(5Q_x/Q-G_x/G)/2,\\
 D_x&=MD+
  \big(\omega(\delta G/G)Z_2,\ \omega B Z_1-3B_xZ_2\big),
           \qquad B=\delta Q/Q.                              \tag{3}
 \end{aligned}
\]
In particular the initial norm of \(Z\) is one and that of \(D\) is
zero. All norms on pairs are Euclidean.

We use the following bounds up to the cut \(z=\epsilon\):
\[
 \begin{gathered}
 |Z|\le2z^{-5},\quad |D|\le10^5z^{-8},\\
 |G_x-a^2|\le10^{-12}a^2,\quad |G-\bar G|\le10^{-12}a z^2,\qquad
 |Q/\bar Q-1|\le10^{-12}z,\quad
 |Q_x-\bar Q_x|\le10^{-12} axz^2,\\
 |\delta G_x-\delta v|\le10^{-10}a^2,\quad
 |\delta G-g_1|\le10^{-10}a^2 x,\qquad
 |\delta Q-Q_1|\le 10^{-10}a^2 x^3,\quad
 |\delta Q_x-(Q_1)_x|\le 3\cdot10^{-10}a^2x^2 .               \tag{4}
 \end{gathered}
\]
In the estimates involving \(B\) below one can use
\(|\delta Q-Q_1|\le10^{-10}a^2 x^3 z\) as well.

Here are details of continuation and the sizes of the errors. Bootstrap
the second and third rows, including the last improvement. Then
\(0<G\le1,\ 0<G_x/G\le1.01/x\), and
\[
 -5.001a/z\le b\le2.51/x,\qquad
 \omega\le4/(\sqrt x\, z).
\]
For the first inequality use \(\bar Q_x/\bar Q=1/x-2a/z\)
and \(G\ge (1-10^{-12})a^2x\).
The forward propagator of \(M\) from \(s\) to \(x\) has norm at most
\((z(s)/z(x))^{5.001}\). This proves the bound on \(Z\).
Also \(|\delta G/G|\le21,\ |B|\le6 z^{-2},\
|B_x|\le60 a z^{-3}\) by (2) and the bootstraps, differentiating
the quotient for the last estimate. Thus (3) gives
\[
 |D(x)|\le z^{-5.001}
     \int_0^x(108/\sqrt s+180a)\, z(s)^{-3}\,ds
                     <10^5 z^{-8}
\]
since \(x\le256\) and \(z^{-0.001}<1.1\).

To close the estimates, integrate \(G_{xx}=\lambda Y\)
and \(\delta G_{xx}=\lambda\delta Y+\delta\lambda Y\). For instance
\[
 |G_x-a^2|\le\eta(1+z^{-4}/(2a)),\quad
 |G-\bar G|\le10^5\eta z^{-3},\quad
 |\delta G_x-\delta v|\le10^{13}\eta z^{-7}.
\]
For the improved bound on \(\delta Q\), even the last expression
is less than \(10^{-10}a^2 z\) on our interval. Integrate
\(Q_{xx}-\bar Q_{xx}=6(G-\bar G)\) and its variation. In fact the
first two bounds imply
\[
 |Q-\bar Q|\le 3\cdot10^5\eta x^2 z^{-3},\quad
 |Q_x-\bar Q_x|\le6\cdot10^5\eta x z^{-3}.
\]
These estimates improve all bootstrap bounds. This justifies (4),
including near \(x=0\) by the regular germ.

## 3. Start the relative estimate

On \(\epsilon\le z\le1/2\) use time \(dt=\sqrt{a/Q}\,dx\), dots
for its derivatives, and the notation of
[the negative-end test](ADS_UNIFORM_BLOCKS.md#3-oscillator-at-the-negative-end).
In particular
\[
 k=\sqrt{a/2},\quad h=k^2,\quad \sigma=\sqrt{3-4m},\quad
 L_0=2(1-m),\quad D_0=L_0+2,\quad
 R=\frac{Q_x}{2\sqrt{aQ}},\qquad H=(\log G)^{\displaystyle\cdot}.
\]
The letters \(a,z,H\) here retain the definitions in this note.
We will use
\[
 L=2-2G+Q_xG_x/G+QG_{xx}/G-Q(G_x/G)^2,\qquad
              F_0=3(G-m)/a .
\]
Thus \(F_0\) is the \(F\) in the negative-end test. From (4),
\[
 \begin{gathered}
 G\ge0.249,\quad |F_0+3z|\le10^{-10}z^2,\quad
 |H|\le1.43z,\quad |L-L_0|\le2.01az,\\
 |R+1|\le2z,\quad |R|\le1,\qquad
 |\dot R|=|1-R^2+F_0|\le8z,\qquad
       |dt/dz|\le(1+10^{-10}z)/(z\sqrt{1-z}).                \tag{5}
 \end{gathered}
\]
For example the barred expression for \((L-L_0)/(az)\) is
\(2+(3z-2)a/\bar G-z(1-z)(a/\bar G)^2\), between \(-1\) and
2 by \(a/\bar G\le1/(1-z)\). In these estimates
\(Q|G_{xx}|/G\le10^{-10}az^2\) by (4).
Use \(\bar R=(3z-2)/(2\sqrt{1-z})\) for the bounds on \(R\).

The following expression for the angular vector \(\alpha\) of that test
allows conversion of the relative error even when \(\lambda\) is
arbitrarily small. Let
\[
  B_0=\frac{QG_{xx}}{aG},\qquad
  C_0=2k(\dot B_0+2RB_0),\qquad
  y=3C_0/D_0,\qquad \alpha=(3B_0-2kRy,\sigma y).
\]
Indeed these are the mode equations of the cited test. In terms
of (3) this means
\[
  (B_0,C_0)=\frac{\lambda Q}{aG}
       (Z_1,\, 2k(4R-H)Z_1+\sqrt{20G}\, Z_2).                 \tag{6}
\]
Write \(\alpha=(\lambda Q/(aG))M_0 Z,\ A=|\alpha|\). By (5) and
the displayed triangular maps \(\|M_0\|,\|M_0^{-1}\|\le20\).

At the cut \(z=1/2\) one has \(|Z|\ge5\cdot10^{-9},\ |D|\le10^6\).
For the lower bound, on \(0\le x\le1/10\) the formula
\(W=-10Q^{-3}\int_0^x Q^2 Y\) gives \(|W|\le5\)
as long as \(0\le Y\le1\), by \(0.90x\le Q\le1.01x\).
Consequently \(Y\ge1/2\) there, since \(G\le1\) and \(W\le0\).
Then (3) and \(b\le2.51/x\) give
\(|Z|\ge(1/2)(1280)^{-2.51}\) at the cut. For the upper bound on
\(D\) use the integral in §2 with \(x\le128,\ ax=1/2\).

Pass to variation at fixed proper time,
\[
 \Delta=\delta+w\,d/dt,\qquad
                   w(t)=\tfrac12\int_0^t B\,dt .
\]
This follows by differentiating \(dt=\sqrt{a/Q}\,dx\) at fixed \(x\),
taking \(t=0\) on the axis. In particular \(\Delta\) commutes with
the time derivative. From (2) and (4),
\[
  |B|\le6(1-z)/z^2,\qquad |w|\le2/z^2,\qquad
 \left|\Delta R-\frac1{2z^2}\right|\le100/z .                \tag{7}
\]
Indeed \(|\delta Q_x|\le29\), and
\(\delta R=\delta Q_x/(2\sqrt{aQ})-RB/2\).
Use \(|B-1/z^2|\le 14/z\), (5) and \(|w\dot R|\le16/z\).
The bound for \(w\) follows by integration up to \(z=1\),
where the formula for \(dt/dz\) still applies.

At \(z=1/2\) we obtain
\[
                  T=|\Delta\alpha|/A\le10^{18}.              \tag{8}
\]
In fact \(|\delta G/G|\le21,\ |B|\le12\) there, so
\(|\delta Z|\le |D|+17|Z|\).
In (6) the product rule gives \(\|\delta M_0\|\le10^5\)
by the bounds for \(\delta R,\delta G\), and
\(\delta H=H(B/2+\delta G_x/G_x-\delta G/G)\).
Use \(|\delta\lambda/\lambda|\le10^{10}\), and for the time correction use
\(|\dot\alpha|\le40 A\) from the next calculation.
The factor \(\lambda\) cancels throughout.

## 4. Relative estimate through the long segment

Write \(\alpha=(X,Y_a)\), so \(y=Y_a/\sigma\).
The [angular equations](ADS_UNIFORM_BLOCKS.md#3-oscillator-at-the-negative-end)
are
\[
 \dot\alpha=
 \begin{pmatrix}0&\sigma/k\\-\sigma/k&-R\end{pmatrix}\alpha
       +\mathcal E\alpha,\qquad
 \mathcal E\alpha=(f,\sigma g_0),
\quad
 \begin{cases}
 g_0=-(L-L_0)(X+2kRy)/(kD_0)-Hy,\\
 f=-2k(F_0 y+R g_0).
 \end{cases}                                                \tag{9}
\]
Here \(H=kV\) in the notation of that proof. On the whole segment
\[
          \|\mathcal E\|\le 7 z,\qquad
                   \|\Delta\mathcal E\|\le10^6/z.             \tag{10}
\]
For the first bound the row of \(g_0\) has norm at most
\((2.01\sqrt2/3+1.43)z\), by \(a/k=2k\le1\).
Use \(\sigma\le1.3\) for the second row. This also gives the
claimed bound on \(\dot\alpha\).

Here are details for the second bound, in which only the coefficients
of (9) are differentiated. Using (4), (5), (7) gives
\[
 \begin{gathered}
 |\Delta G|\le12a/z,\quad |\Delta G_x|\le7a^2,\quad
 |\Delta G_{xx}|\le a^2,\quad
 |\Delta Q/Q|\le10/z^2,\quad |\Delta Q_x|\le40/z,\\
       |\Delta H|\le100/z,\quad
 |\Delta L|\le10^4 a/z,\qquad |\Delta F_0|\le36/z .
 \end{gathered}
\]
For the first row use \(\Delta G=\delta G+wHG\),
\(|\dot G|\le1.01az\), \(\dot Q_x=2(1+F_0)\sqrt{aQ}\).
For the second and third derivatives of \(G\) use
\(\eta\) times the bounds on \(Y,\delta Y\) with the extra
\(10^{10}\eta |Y|\) in \(\delta G_{xx}\), and
\(|G W|\le\sqrt{10G/Q}|Z|\).
For the second row differentiate
\[
         H=\sqrt{Q/a}\,G_x/G,\qquad
           L=2-2G+a(2RH+B_0-H^2).
\]
In detail \(|\Delta H|\le1.43z(5/z^2+8+48a/z)\).
In \(\Delta B_0\) the \(\Delta G_{xx}\) term costs at most
\(Q a/G\le5z^2\), and the others together cost at most
\(10^{-10}z^2(10/z^2+48a/z)\). Use these with
\(|\Delta R|\le 1/(2z^2)+100/z\) for \(\Delta L\).
Substitution in (9) proves
(10), since divisions by \(k\) are applied to terms with a factor \(a\).

For the relative norm \(T\), subtract the lower bound on
\(\dot A/A\) from the upper bound for growth of the varied mode.
The two eigenvalues of the symmetric part of the first matrix
in (9) differ by \(|R|\), irrespective of frequency. Therefore
\[
        \dot T\le(1+14z)T+\frac1{2z^2}+\frac{2\cdot10^6}{z} . \tag{11}
\]
The upper derivative suffices at zeros. The scalar integrating
factor from \(z\) to \(\epsilon\) is bounded by
\[
    (z/\epsilon)\exp(30z)
             \le(z/\epsilon)(1+10^7z) .
\]
Indeed \((1+14z)(1+10^{-10}z)/\sqrt{1-z}\le1+30z\)
on \([0,1/2]\), and the last exponential bound follows by
convexity on that interval. Integrating (11) with (8) gives
\[
 \epsilon^2 T(\epsilon)\le
     \tfrac12\,10^{18}\epsilon(1+5\cdot10^6)+
     \epsilon\int_\epsilon^{1/2}
       (1+10^7 z)(1+2z)
           \left(\frac1{2z^2}+\frac{2\cdot10^6}{z}\right)dz
                 <0.51 .                                    \tag{12}
\]
For example use \(\log(1/\epsilon)<65\). The leading \(1/2\)
comes from the variation of \(R\), while the initial relative
error contributes less than \(0.001\).

## 5. Apply the negative-end test

At \(z=\epsilon\), (4) and (6) give \(A\le10^8\eta\epsilon^{-3}\).
Use the identities from [the scaled energy equations](ADS_UNIFORM_BLOCKS.md#1-scaling-and-the-two-tests)
\[
 \begin{aligned}
 u&=h^{-1}\log(G^3 L/(m^3 L_0)),\qquad l=(L-L_0)/h,\\
 p&=p_0+\frac{D_0}{3Lk}y,\qquad
             p_0=\frac{L+2}{L k^2}H .
 \end{aligned}
\]
For the second line eliminate \(b\) from \(H=k(kp-b)/3\)
and \(D_0y=(L+2)b+2(L-1)kp\) in that notation. Then
\[
 |u|\le40\epsilon,\quad |l|\le5\epsilon,\quad
     9\epsilon\le p_0\le20\epsilon,\quad
                   |p-p_0|\le 40 A .
\]
Indeed \(0.99a\epsilon/m\le H\le1.01a\epsilon/m\)
by (4), and \(1\le L_0\le4/3\). With (5), these bounds
give all the state conditions of the negative-end test.
For its variation conditions, (7) and (12) give
\[
 \Delta R\ge0.49/\epsilon^2,\qquad
               |\Delta\alpha|\le0.51 A/\epsilon^2 .
\]
Finally \(|\Delta p|\le6p/\epsilon^2\). To see this, the relative
variation of \(H\) is bounded by
\(5/\epsilon^2+8+48a/\epsilon\) by the first row of bounds
after (10). The relative variation of \((L+2)/L\) is bounded by
\(2\cdot10^4 a/\epsilon\). The remaining term in \(p\) costs
at most \(40 A(0.51/\epsilon^2+2\cdot10^4 a/\epsilon)\).
These bounds in particular give
\[
        |\Delta p|\le20p|\Delta R|,\qquad
        |\Delta\alpha|\le10 A|\Delta R| .
\]
Thus the fixed-\((K,c)\) direction in the axis plane is transverse
by [the negative-end test](ADS_UNIFORM_BLOCKS.md). This proves the
first assertion. No uniform bound on the time between this cut and a
positive-\(R\) cut has been used.

## 6. A lower bound on the initial mode

We now prove (2a), including
\[
     \boxed{\quad g\le 3/5\quad\Longrightarrow\quad
                      |\lambda|>10^{-3000}\quad}               \tag{13}
\]
at any nonconstant stable shot where the fixed-\(c\) derivative
vanishes. This includes all possible positive local \(J\) orders and
all simultaneous Jacobi zeros. The argument is independent of
whether the cap is accessible.

Suppose \(0<|\lambda|\le10^{-3000}\). As usual \(0<G<1\) by
the [maximum bound](TAIL_FACES.md#1-the-finite-domain), which
uses the log equation for \(G\) and \(L>0\). Thus
\(x-x^2\le Q\le x+2x^2\) near the axis. On \(0\le x\le1/10\),
the integral for \(W\) in §3 gives \(|W|\le7\) and \(0.3\le Y\le1\)
by continuation, now using \(0.9x\le Q\le1.2x\).
Define
\[
 X_*=10^{40},\quad \theta=10^{-600},\quad \mu=10^{-700},
 \qquad
 \widehat G=g+vx,\quad
 \widehat Q=x+(3g-1)x^2+v x^3.
\]
From \(x=1/10\) continue to \(X_*\) or the first cut with
\(Q=\theta\), whichever comes first. On this whole interval
\[
     |G_{xx}|\le10^{-900},\qquad
     |G-\widehat G|\le10^{-820},\qquad
     |Q_x-\widehat Q_x|+|Q-\widehat Q|\le10^{-738}.             \tag{14}
\]

To see this, bootstrap the first estimate. Integration gives
\(|G_x-v|\le10^{-860}\) and the two remaining estimates, in
fact \(|Q_x-\widehat Q_x|\le6\cdot10^{-780}\). For the mode set
\[
       E=Y^2+Q(G+\mu)W^2/10 .
\]
It is positive, and \(E(1/10)<10\). The scalar equations give
\[
     (\log E)_x\le
       \sqrt{10\mu/Q}
           +\max(G_x,0)/(G+\mu)+5\max(-Q_x,0)/Q .
\]
Indeed the mixed term in \(E_x\) is \(-2\mu YW\).
The integral of the first term is less than 1. The second contributes
at most \(\log(2/\mu)+1\). For \(v\ge0\), integrate the signed
log derivative and bound the negative part by
\(10^{-860} X_*/\mu\). For \(v<0\), bound the positive part
directly by the same error. The last term contributes at most
\(5(\log(10^{82}/\theta)+1)\), since \(\widehat Q_x\) is negative
on at most one interval on the positive half-line, being quadratic
and initially positive. Integrate \(-Q_x/Q\) on that interval,
using \(\theta\le Q\le10^{82}\). The cost of the wrong sign
anywhere is at most \(6\cdot10^{-780} X_*/\theta\) before the
factor 5. Consequently \(E<10^{4120}\) and
\(|G_{xx}|=|\lambda Y|<10^{-940}\), closing (14).
The shifted weight \(G+\mu\) avoids a lower bound on the initial
\(G\) or its minimum on this long interval.

Write \(k_*(t)=8t^3(1-t)^2(1-2t)\). For \(1/3\le t\le1/2\),
\[
        |k_*(t)-k_*(m)|\ge10^{-4}|t-m|.                       \tag{15}
\]
In fact \(-k_*'(s)=8s^2(1-s)(3-4s)(3s-1)\) and the average of
\(3s-1\) on the interval between \(t\) and \(m\) is at least
\(a/2\). Here we use \(a\ge1/256\).

**First case, a cut with \(Q=\theta\).** At this cut \(x=x_*\),
\(-3\sqrt\theta\le Q_x\le0\). For the lower bound use
\(r=Q_x/(2\sqrt Q),\ r_s=3G-1-r^2\le2-r^2\)
in proper time. A value below \(-\sqrt2\) would force blow-up
in finite future time. Hence
\[
      |\widehat Q/x_*|\le2\cdot10^{-599},\qquad
      |\widehat Q_x|\le4\cdot10^{-300}.
\]
Since \(vx_*^2=1+\widehat Q_x-2\widehat Q/x_*\), putting
\(a'=1/x_*\) gives
\[
       |v-(a')^2|<10^{-296},\qquad |3g-1+2a'|<10^{-296}.
\]
Thus \(0<a'\le1/2+10^{-296}\). With
\(t=\min((1+a')/3,1/2)\), both
\(|g-(1-2t)|,\ |v-(3t-1)^2|\) are below \(10^{-294}\).
The jet formula and \(F(1-2t,(3t-1)^2,0)=k_*(t)\)
give \(|K-k_*(t)|<10^{-290}\). Here and below a bound of 1000
for each first derivative of \(F\) on \(0\le g\le1,\ |v|,|\lambda|\le1\)
suffices. By (15), (1) holds, so the fixed-\(c\) derivative is nonzero.

**Second case, reaching \(X_*\) without that cut.**
By (14) and \(0<G<1\) at both ends of \([0,X_*]\),
\(|v|X_*<1+10^{-820}\), so \(|v|<1.01\cdot10^{-40}\).
Positivity of \(Q\) at \(x=10^{20}\) gives
\(g\ge1/3-10^{-20}\) by the polynomial in (14).
Recall
\[
 P=v+2g(1-g),\qquad
 D_i=\lambda+2(1-g)(P-g)>0,\qquad K=2gP D_i.
\]
If \(g\le3/5\), then \(P-g=g(1-2g)+v\) gives
\(g\le1/2+10^{-38}\). Clamp \(g\) to \(t\in[1/3,1/2]\);
we have \(|g-t|\le10^{-20}\). Since \(F(t,0,0)=k_*(t)\),
\(|K-k_*(t)|<10^{-16}\) and \(|g-m|<10^{-11}\) by (15).
It follows that
\[
      0<U_A-U<10^{-8}<a/1296,
\]
by the formulas for \(P\) and \(U\), with strict positivity by
the nonconstant half-line equations. This is covered by
[the upper discriminant exclusion](UPPER_DISCRIMINANT.md),
so (13) follows.

Finally, if \(g>3/5\), then \(g-P>0.11\), so
\(0<D_i\le\lambda\) and \(\lambda>0.22(1-g)\).
On \(0\le x\le1/10\), \(G_{xx}=\lambda Y>0\), and
\(G(1/10)<1\) implies \(v<10(1-g)\). Hence
\(P\le12(1-g)\) and \(K<120\lambda^2\). In particular (2a)
holds here as well. This last possibility reflects the collapse
of both other jets at the vertex \(g=1\) as \(K\) tends to zero.
The bounds leave the intermediate non-affine region untested.
