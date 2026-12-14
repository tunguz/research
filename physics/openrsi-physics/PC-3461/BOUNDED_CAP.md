# A numerical angular strip with the complete diagram at every order

Use the [ordered negative-Λ problem](MATCHING.md) with
\[
 k(m)=8m^3(1-m)^2(1-2m),\quad K_*=32/729,\quad
 K=k((1+\gamma^2)/3),\quad 0<\gamma<1/\sqrt2.
\]
Take
\[
 \boxed{\displaystyle K_{\mathrm{cut}}=k\!\left(\frac{1+\exp(-2\cdot10^{30})}{3}\right).}
                                                                    \tag{1}
\]
For **every** \(K_{\mathrm{cut}}\le K<K_*\) and **every** order \(n\), the
completed order fiber is one smooth circle for \(K<M_n\), one
point at \(M_n\), and empty above \(M_n\). The only critical
point of the level map is the previously known nondegenerate
maximum when it occurs in the strip. Below the homogeneous
resonance \(K_n\) the two affine points of the circle cut it into
one open arc of each sign. All non-affine points in this strip
belong to components attached to the affine family. The diagram
at and above \(K_n\), including erasure of the affine point and
the reflection quotient, is as in the [upper caps](THRESHOLD_OVERLAP.md).
In particular these conclusions hold at every level from
\(K_j\) up to \(K_*\) (excluded) for \(j=10^{5\cdot10^{29}}\),
as shown in §6.

This replaces the existential level in [the near-extremal
theorem](NEAR_EXTREMAL.md) by an explicit, extremely small
neighborhood of \(K_*\). The strip width is of order
\(\exp(-4\cdot10^{30})\). This gives no usable order cutoff at
moderate \(K\) and no uniform order cutoff over the whole angular
range.

For \(n\gamma\ge10^{15}\), use [the long-case proof](LONG_CAP.md).
For the other case we use two axis maps at the midpoint and a
variation of the limiting scalar oscillator. Its derivative with
respect to initial speed is twice the solution of the radial
equation with initial slope \(1/2\). This gives a cubic integral
of strict sign at the matching time. It allows a rank argument
without classifying the entire limiting circle.
The [scalar checks](bounded_cap.py) verify algebra and margins.
The differential and topological arguments are outside Lean.

## 1. Which times need a rank argument

We assume \(0<\gamma\le e^{-10^{30}}\) throughout. Use
[the scaled variables](LONG_CAP.md#1-two-fixed-times-and-the-axis-data)
including the sign convention \(u=(U_0-U)/\gamma^2\).
Let \(T\) be the total time in \(t=\gamma s\) and \(L=T/2\).
Every represented order, including a divided resonance, satisfies
\[
             |T-\pi n\gamma/\omega|<100\gamma
\]
by [the length calculation](AXIS_TRANSFER.md). Also \(T>1\).
Indeed the corrected radial function in
[the same proof](AXIS_TRANSFER.md#3-quantitative-lower-bound-on-the-radial-function-near-both-ends)
has two zeros, is positive between them, and solves
\(y_{\tau\tau}=C y\) with \(C\ge-4\) since \(0\le u\le8\).
The coefficient bound there uses only the axis estimates
through (1) of [the axis theorem](EFFECTIVE_AXIS.md), and
the global height bound follows from convexity and the two axis
heights. Thus the corrected length is at least \(\pi/2\) by
Poincaré, and \(d\tau/dt\) differs from one by less than .01
by the same bounds. This use of the corrected equation is
independent of the later long-length hypothesis of that proof.
Consequently \(n\gamma>.1\), so in particular \(n>10^{12}\).

Let
\[
 b_n=\frac{10}{3(n+3)(n+4)-8},\quad
 K_n=k((1-b_n)/3),\quad K_a=K_n e^{-10^{-5}b_n^2}.
\]
For \(K\ge K_a\) the conclusion follows from the
[effective cap theorem](THRESHOLD_OVERLAP.md) and its
[finite-order counterparts](FINITE_WIDE.md), including
[the remaining small orders](FINITE_PROGRESS.md#2-angular-transitions-and-detachment).
This includes the empty cases. In what follows
assume \(K<K_a,\ n\gamma<10^{15}\). Then
\[
                    \pi+10^{-7}<T<4\cdot10^{15}.                 \tag{2}
\]
For the lower bound, for \(|x|<10^{-12}\) one has
\[
 \big|-\log(k((1+x)/3)/K_*)-(15/4)x^2\big|\le 10^{-10}x^2
\]
by the [deficit polynomial](long_cap.py) and the logarithm
series. Apply this to \(x=\gamma^2,-b_n\). The inequality
\(K<K_a\) gives \(\gamma^2>(1+10^{-6})b_n\).
Since \(n^2 b_n>(10/3)(1-10^{-9})\) and
\(\omega^2\le10/3\), the lower bound follows. The upper bound
uses \(\omega>1\).

## 2. Effective comparison at the midpoint

Set
\[
        A=10^{18},\qquad \epsilon=e^{-100000 A}.
\]
All time segments below have length at most \(A/100\).
Use the two regular germs with inward unit slopes. The variables
at each end are \(d=u(0)\), \(\nu=X(0)/\gamma^{3/2}\),
with \(X=\log(G/m)\), \(m=(1+\gamma^2)/3\). The limiting data
from [(4) of the long case](LONG_CAP.md#2-an-effective-axis-map-with-derivatives)
can be written
\[
 \begin{gathered}
 x=1-.4 D_0,\quad x''=(x^2-1)/2,\quad
 x(0)=1-.4d,\quad x'(0)=.4 C_0\nu^2,\\
 y''=xy,\quad y(0)=0,\quad y'(0)=1/2,\qquad 1<C_0\le12 .          \tag{3}
 \end{gathered}
\]
In this proof \(x\) denotes an oscillator variable, independent
of the original volume coordinate. Use separate solutions
\((x_i,y_i)\) from each end \(i=l,r\), evaluated in inward time.

We will show that every actual profile satisfies
\[
 \begin{gathered}
 |x_i|,|x_i'|\le 5,\qquad
 y_i\ge t e^{-A},\qquad |y_i'|\le e^A\qquad(0\le t\le L),\\
 u_i=D_{0,i}+O(\epsilon^5),\qquad
 P_i=-D_{0,i}'+O(\epsilon^5),\qquad
 R_i=2y_i'/y_i+O(\epsilon^5)\qquad(t=L).                         \tag{4}
 \end{gathered}
\]
In (4) and the next formula the notation \(O(\epsilon^5)\)
allows absolute error at most \(\epsilon^5\) in value and
in the two first axis derivatives at **fixed time**.
For \(\Gamma=(g,w)\) set \(v=(g,w/\Omega)\), with
\(\Omega=\sqrt{10/3}\). For \(a=\nu-\nu_{\rm aff}(d)\)
as in the long case, we also have
\[
     v_i/a_i=c_L/\sqrt{y_i(L)}+O(\epsilon^5),\qquad
       1/2<|c_L|<20 .                                            \tag{5}
\]
Here both sides are written inward and \(c_L\) is a constant
vector with respect to the axis variables. We use subscript
\(i\) on \(a\) for this shifted variable, not for a slope.

### Verifying the bounds away from the long-case oval

One cannot assume (3) has the special decaying initial data of
the long proof at bounded \(T\). We justify application of
[its fixed-time estimates](LONG_CAP.md#2-an-effective-axis-map-with-derivatives)
here.

First, for the **actual** inward solution on \(0<t\le L\) the
corrected radial comparison above gives
\[
      t e^{-A/2}\le q\le t e^{A/2},\qquad |q'|\le e^{A/2}.
\]
Indeed, with \(B_0\) from the corrected equation, the function
\(z=q e^{B_0/2}\) in time \(d\tau=e^{B_0/2}dt\) has initial
slope \(1/2\) and \(|z''|\le4 z\). Up to \(\tau=1\), comparison
gives \(z\ge\sin(2\tau)/4\). At every later point with distance
at least \(1/4\) from both ends,
\(|z'/z|\le2\coth(1/2)<5\) by comparison from both sides.
The midpoint satisfies the distance condition, and integration
gives the stated lower bound. The upper bounds on \(z,z'\)
follow by the row sum 4. The derivative of \(B_0\) in \(t\) is
bounded by 1 using (9)–(10) of [the axis proof](EFFECTIVE_AXIS.md)
and \(B_0=\kappa X+3h/2\) in its notation.

On \(\sqrt\gamma\le t\le L\) we also have
\[
 |P|<10,\quad |f|+|V|<10^{12}/\sqrt{\min(t,1)},\qquad
 |R|\le10^6/\min(t,1).
\]
Indeed (6), (10) and the bound \(E\le4\cdot10^9\gamma^4/t\)
on the two added pieces in
[the energy proof](EFFECTIVE_AXIS.md#4-a-length-independent-energy-comparison)
give the last two estimates, with \(E\ge X^2/2+3v_{\rm old}^2/4\),
\(v_{\rm old}=X_s\). For the first use the almost conserved
\(P_b^2-u^2(1-2u/15)\) in the same proof. Its modulus differs
from the value at the height minimum by at most
\(10^{45}\sqrt\gamma\), allowing a minimum on the trimmed
piece as there. Since \(0\le u\le8,\ 0\le\min u\le6\), and
\(|P-P_b|\le10^{21}\sqrt\gamma\), this gives the claimed bound.

Consequently the inner estimates of §2 of the long proof apply
at \(t_0=\sqrt\gamma\), since \(d\le8,\ |\nu|<4\). The actual
bounds imply the hypotheses of the corrected slow comparison
there, with \(A\) in place of the upper bound \(L\) in constants.
Specifically (7) there holds on \([t_0,L]\) with integrated
errors at most \(e^{52 A}\sqrt\gamma\). Comparing first
\(u,P_b\) and then \(q,q_b\) with \(D_0,-D_0'\) and \(y,y'\)
gives differences at most \(e^{80A}\gamma^{1/4}\), also for
\(P,q'\). The homogeneous row bounds 5 suffice while
\(|D_0-u|<1\), and continuation improves that inequality.
In particular \(|D_0|<8.1\), since the original axis estimate
bounds \(d\) by \(7.5+10^{60}\gamma^{1/4}\).
This proves (4) in value and the lower bound on \(y/t\)
by integrating the derivative comparison from \(t_0\), using
the inner estimate for \(q(t_0)/t_0\). For the shorter part
\(0\le t\le t_0\) use (3) directly. The bound on \(x_i'\)
on that part follows from
\(C_0^2\nu^4\le25/3+10^{60}\gamma^{1/4}\) by the axis estimate.

For derivatives take complex polydisks of radius \(e^{-50 A}\)
about these actual inputs. In (3) the changes in
\(D_0,D_0',y/t,y'\) are smaller than \(e^{-35A}\)
by the same successive row estimates as in the long proof,
using \(|D_0|\le8.1\) on the real reference.
In particular \(|y|\ge t e^{-2A},\ |y'|<e^{2A}\) and
\(|D_0'|<12\) on these polydisks. These are sufficient for
the complex bootstrap of that proof. Use its imposed bounds
\(|q|\ge te^{-3A}, |q'|\le e^{3A}, |u|\le9, |P|\le30\)
and \(|f|,|V|\le e^{4A}/\sqrt t\).
The rotating oscillator estimate, the corrected slow
comparison and the improvement of all the imposed bounds
hold verbatim with \(A\) bounding the length. They require
only these displayed reference bounds. In particular at \(L>1\)
the leading mode formula before division and the radial
ratio approximation cost at most \(e^{130 A}\gamma^{1/4}\).
Replacing \(\xi\) by \(v\) here changes the leading formula
only by \(O(\gamma)\) times the mode size, as follows directly
from \(S\) in the long proof. Division and Cauchy derivatives
cost less than \(e^{160 A}\) as in §2 there. This gives (4)–(5)
because \(e^{300 A}\gamma^{1/4}<\epsilon^5\).
This argument uses a **real actual trajectory** to locate the
limiting radial solution before using the complex disks. It does
not require a uniform analyticity assumption near a limiting zero.

## 3. Matching and its linearization

We check regularity only at non-affine profiles. At affine
resonances the [analytic bifurcation and fixed-level proof](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
already gives regular projection since \(K<K_n\).

There are five variables at fixed \(K\), namely
\((d_l,\nu_l,d_r,\nu_r,L)\). Impose equality of the two
midpoint states in \((u,P,f,V,R)\) after reversal of \(P,V,R\).
This is equality in a smooth four-dimensional energy shell.
Indeed the shell equation is
\[
  RP=3V^2-3\gamma PV+\gamma^2P^2+D_1/\gamma^4
\]
in [the flux notation](LONG_CAP.md#the-inner-segment).
At a singular point, differentiation in \(R,V,P\) would
give \(P=V=R=0\). This would require \(D_1=0\) and both log
derivatives of \(D_1\) zero. But \(D_1\) is strictly convex
as a sum of exponentials of spanning linear forms minus 4,
and takes a negative value since its derivative in \(U\)
at the upper homogeneous zero is \(2\gamma^2>0\).
The matching problem is locally exact by inward uniqueness,
choosing one relative scale for \(Q\) to identify the midpoint
radii. Matching produces a regular solution, and the chosen
order persists locally at a non-affine profile by simplicity
of its mode zeros.

Assume rank below four, so there is at least a two-dimensional
kernel. Use \(\delta\) for an infinitesimal variation in the
kernel. It need not be integrable to exact solutions. In the
following formulas \(\delta\) acting on a function of the
axis data at a stated time **holds that time fixed**.
We keep the contribution from the moving midpoint separate.

For a nonzero kernel vector normalize
\[
        \max_i(|\delta d_i|,|\delta\nu_i|)=1 .
\]
This is possible, with
\[
                         |\delta L|\le\gamma e^{300 A},           \tag{6}
\]
by the following argument. The two vectors \(v_i\) are nonzero
and at equality differ by reflection in the horizontal axis.
Their clockwise arguments therefore sum to zero modulo \(2\pi\).
At fixed \(L\) the angle derivatives have modulus \(<e^{200 A}\)
by (5), differentiating the divided vector, whose norm is at
least \(e^{-2A}\). In inward time the exact equation is
\[
 \gamma v'=
 \begin{pmatrix}\gamma R-\gamma^2 V&\Omega\\
                  -10G/\Omega&-3\gamma R/2\end{pmatrix}v .
\]
At the midpoint the matrix differs from the skew generator of
speed \(\Omega\) by at most \(10^{10}\gamma\), using the
actual bounds in §2. Thus both clockwise angular speeds exceed
\(1/\gamma\). Differentiating the angle condition proves (6)
and rules out a nonzero pure length variation.

All the other time contributions used below are consequently
negligible. In fact \(u',P',R'\) have modulus below \(10^{40}\)
at the midpoint by their equations and §2. The signed norm
\(a_i|v_i/a_i|\) has time derivative bounded by \(10^{10}|v_i|\)
by the skew comparison. Its leading expression in (5) is
\(\nu_i |c_L|/\sqrt{y_i}\) with errors below \(\epsilon^4\)
including first derivatives at fixed \(L\), since
\(|\nu_{\rm aff}|,|\nu_{\rm aff}'|\le10^6\sqrt\gamma\).
In particular the four following residuals at the exact profile
and their fixed-time kernel variations have modulus \(<\epsilon^3\):
\[
 \begin{split}
 x_l-x_r,\qquad x_l'+x_r',\qquad
 y_l'/y_l+y_r'/y_r,\qquad
 \nu_l/\sqrt{y_l}-\sigma\,\nu_r/\sqrt{y_r}.                    \tag{7}
 \end{split}
\]
Here all arguments are \(L\) and \(\sigma=\pm1\) is the
relative sign of the two radii. Use (4)–(6) and the derivative
of the actual matching equations before replacing the values
by their approximations. No differentiation of a time-dependent
oscillatory error in (5) is used.

The left variation has a uniform lower bound
\[
                       \max(|\delta d_l|,|\delta\nu_l|)>e^{-100 A}.
                                                                    \tag{8}
\]
Indeed, otherwise the left variations of \(x,x',y,y'\)
are below \(e^{-90 A}\). To check these derivative estimates,
a variation of \(x\) solves \(w''=x w\) with data
\((-.4\delta d,.8C_0\nu\delta\nu)\), and that of \(y\)
has zero data and forcing \(y w\). The propagator and inverse for
the homogeneous equation have norms below \(e^A\) by (2),(4).
Together with \(|y|\le e^{2A}\), the two estimates follow by
integration. The first two relations in (7) then imply that
\(|\delta d_r|,|\nu_r\delta\nu_r|<e^{-85 A}\), propagating
backwards on the right. Therefore \(|\delta y_r|<e^{-75 A}\).
The last relation of (7) now gives \(|\delta\nu_r|<e^{-60 A}\)
by \(e^{-A}\le y_i(L)\le e^{2A}\), contrary to normalization.

### Moving the comparison to the far axis

Continue (3) from the left, writing \(x,y\) for that continuation.
The comparison and linearized matching imply
\[
 \begin{gathered}
 |x|,|x'|\le6,\quad |y|,|y'|\le e^{8A},\\
 |y(T)|<\epsilon,\qquad y'(T)<-e^{-6A},\qquad
                   |\delta y(T)|<\epsilon ,\\
 y(t)> e^{-10 A}\min(t,T-t)
           \quad(0<t\le T-e^{-100 A}).                          \tag{9}
 \end{gathered}
\]
For detail, set \(c=y_l(L)/y_r(L)\), so
\(e^{-3A}\le c\le e^{3A}\). On the second half compare
\(x(t),y(t)\) with \(x_r(T-t),c\,y_r(T-t)\). Both solve
(3)'s differential equations. The value mismatches and
derivative mismatches in time at \(L\) are below \(e^{4 A}\epsilon^3\)
by (7). The same holds with \(e^{30 A}\) in place of \(e^{4 A}\)
for their axis variations, using \(|\delta c|<e^{20 A}\)
from the quotient rule and the preceding propagator bounds.
For example the radial derivative mismatch before variation is
\(y_l(L)(y_l'/y_l+y_r'/y_r)\). Its variation therefore includes
the variation of the relative scale, as required.

First propagate the \(x\) errors with row bound 6 until a
difference of 1, which the error excludes. Then propagate the
\(y\) errors with additional forcing bounded by \(e^{5 A}\)
times the \(x\) errors. The comparisons of the two variations
have these same linear parts, with forcing bounded by the
preceding errors times \(e^{40 A}\) from the variational
equations. Thus the four value and variation comparisons hold
within \(\epsilon^2\) on the entire second half. At \(T\) the
right reference has radial value zero, derivative \(-c/2\),
and zero value variation including \(\delta c\). This proves (9),
using the lower bound of (4) elsewhere. All comparisons occur
at the original \(T\), since (6) has already accounted for the
length variation.

## 4. Excluding the kernel

We now produce a contradiction to (9) if the fixed-\(K\) kernel
has dimension at least two. Only the limiting equations (3) and
the numerical inequalities above are used in this step.

### Variation in speed

Suppose \(|\nu_l|\ge e^{-1000 A}\). Choose a nonzero kernel
vector with \(\delta d_l=0\), and normalize as in §3. Then
\[
   \delta x(t)=1.6 C_0\nu_l\delta\nu_l\,y(t),\qquad
   (y\,\delta y'-y'\,\delta y)'=
                   1.6 C_0\nu_l\delta\nu_l\,y^3 .               \tag{10}
\]
The first equality is uniqueness of the variational equation
of the scalar oscillator. For the second use the forced radial
equation. The integral of \(y^3\) from 0 to \(T\) exceeds
\(e^{-35 A}\) by (9): use \(1/2\le t\le1\) for the positive
lower bound, and the possible negative contribution on the last
\(e^{-100 A}\) units is at most \(e^{-76 A}\).
Thus the terminal Wronskian has modulus \(>e^{-1200 A}\) by
(8). But its modulus is below \(e^{50 A}\epsilon\) by (9)
and \(|\delta y'|\le e^{40 A}\) by the variational equations.
This is impossible.

### Variation in height close to affine data

Suppose \(|\nu_l|<e^{-1000 A}\), and choose instead a nonzero
normalized kernel vector with \(\delta\nu_l=0\).
Write \(\xi=x(0)=1-.4d_l\).
Denote by \(\bar x,\bar y\) the solution of (3) from the same
\(\xi\) but with initial speed zero. Up to \(T\), the values
and time derivatives of \(x,y\), and the corresponding
derivatives with respect to \(\xi\) at fixed initial speed,
differ from the barred ones by less than \(e^{-1000 A}\).
Indeed the initial data differ by less than \(e^{-1900 A}\).
The propagation in §3 applies with row bound 7 and
\(|y|\le e^{8A}\). More generally changing the initial pair
\((x(0),x'(0))\) by \(\eta\le e^{-100 A}\) costs at most
\(e^{10 A}\eta\) for \(x,x'\) and \(e^{30 A}\eta\) for
\(y,y'\), by those same two propagations. The derivatives of
the two flows in the initial data have size at most \(e^{30 A}\)
by the homogeneous and forced variation equations. Propagation
of their differences costs at most \(e^{100 A}\eta\).
The first-exit test for \(x\) again closes since the cost
is smaller than 1.

In particular
\[
      -2+e^{-200 A}<\xi<1-e^{-200 A},
                 \qquad |\xi+1|>e^{-200 A}.                     \tag{11}
\]
For the first endpoint one already has
\(\xi\ge-2-10^{60}\gamma^{1/4}\) by the axis bound. Changing
the initial pair to \((-2,0)\) within \(2e^{-200 A}\) would
give \(y_D(T)\ge e^{-T}\) by the
[explicit pulse](LONG_CAP.md#2-an-effective-axis-map-with-derivatives),
contradicting (9) and the comparison above.
At \((1,0)\) one has \(y=\sinh(t)/2\), and \(\xi\le1\)
since \(d_l\ge0\). At \((-1,0)\) one has \(y=\sin(t)/2\),
strictly below \(-10^{-8}\) at \(t=\pi+5\cdot10^{-8}\).
This contradicts (2) and positivity in (9) if that initial pair
is approached within \(2e^{-200 A}\). This proves (11).

The first positive zero \(T_0\) of \(\bar y\) has
\[
        |T_0-T|<e^{-500 A},\qquad |\bar y'(T_0)|>e^{-7 A}.        \tag{12}
\]
In fact \(\bar y\) stays positive until \(T-e^{-100 A}\)
by (9) and the comparison, using the derivative comparison
and the common zero to control the part before \(t=1\).
Now \(|\bar y(T)|<2e^{-1000 A}\),
\(\bar y'(T)<-e^{-6 A}+e^{-1000 A}\).
On \(|t-T|\le e^{-100 A}\) the barred solution continues with
\(|\bar x|<8,\ |\bar y|,|\bar y'|<e^{10 A}\), by integration
of (3). Its second derivative bound there gives (12) by
monotonicity. The first initial-data variations there and their
time derivatives are below \(e^{50 A}\) by the same equations.

Since \(\bar x'=(\xi^2-1)\bar y\), this first zero time is
the half-period of the oscillator from rest. We give a
quantitative lower bound on its derivative, using the
[half-period substitution](BOUNDED_DEFICIT.md#the-travel-time-has-no-extra-turns).
Put \(v=\bar x+1,\ F(v)=v\sqrt{1-v/3}\), and let \(g\) be the
inverse of \(F\) on \(-1<v<2\). By (11), \(v(0)\) lies there,
and \(a=|F(v(0))|\) belongs to \((0,2/\sqrt3)\).
The energy \(v'^2+F(v)^2=a^2\) gives
\[
 T_0=\int_0^1\frac{g'(as)+g'(-as)}{\sqrt{1-s^2}}\,ds .
\]
For \(-1<v<2\),
\[
  (2-v)/4\le F'\le2,\quad
  F''=(v/12-1/3)(1-v/3)^{-3/2}<-1/12,\quad F'''<0 .
\]
Consequently \(g'''=(3F''^2-F'F''')/F'^5>10^{-4}\) at
the corresponding points. Differentiate the integral at this
interior \(a\) and use \(g''(as)-g''(-as)\ge2\cdot10^{-4}as\).
It follows that
\[
           \left|\frac{dT_0}{d\xi}\right|
        \ge 10^{-4}a F'(1+\xi)>e^{-410 A}                        \tag{13}
\]
by (11), since \(a\ge |1+\xi|/2\).
This holds also when the initial turning point is the lower one.

Differentiate \(\bar y(T_0(\xi))=0\). By (12) and (13),
\(|\partial_\xi\bar y(T_0)|>e^{-417 A}\) at fixed time.
The change in this derivative between \(T_0\) and \(T\) is
below \(e^{-450 A}\) by (12) and the variation bounds.
Comparing with the unbarred derivative now gives
\(|\partial_\xi y(T)|>e^{-420 A}\). Our chosen kernel
vector has \(\delta\nu_l=0\), so
\[
             |\delta y(T)|=.4|\delta d_l|\,|\partial_\xi y(T)|
                              > e^{-530 A}
\]
by (8), again contrary to (9). This excludes a two-dimensional
kernel in both cases.

## 5. The diagram

The midpoint equations therefore have rank four at every
non-affine hit considered in §3. Ordinary implicit functions
give a smooth local two-dimensional solution manifold with
regular projection to \(K\). At resonances use the local
completed sheet as specified there. Thus on the part of the
strip below \(K_a\) the projection is everywhere regular,
using [the long theorem](LONG_CAP.md) for \(n\gamma\ge10^{15}\).

For any order with \(K<K_a\) in the strip, the upper endpoint
\(K_a\) belongs to the strip and has a completed circle by the
upper cap results in §1. Thus the order is large by the length
bound there. Apply [compactness](COMPACTNESS.md) on the closed
band \([K,K_a]\), with the two resonances retained.
The projection is regular also at \(K_a\) by
[the cap theorem](THRESHOLD_OVERLAP.md). A compact regular
band over an interval is the product of an endpoint fiber and
the interval. To see this, lift the unit vector on the interval using local
submersion charts and a partition of unity and flow, using
compactness for continuation. There is one circle at \(K_a\),
so the same holds at \(K\). The two affine points and the signs
follow by [the fixed-level path theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
The caps themselves already supply the assertions for
\(K\ge K_a\), including attachment when the level varies.
This proves the diagram throughout the strip (1). The existence of
uncounted components **below** this explicit strip is still
a separate question.

## 6. A cutoff in the resonance sequence

Take \(N=10^{30}\) and \(j=10^{N/2}=10^{5\cdot10^{29}}\).
Since \(e<3\) and \((10/9)^9>2\), one has \(j>2e^N\).
Hence \(b_j<10/(3j^2)<(5/6)e^{-2N}\). The log deficit
estimate in §1 and
\((15/4+10^{-10})(5/6)^2<15/4-10^{-10}\) imply
\[
                      K_j>K_{\mathrm{cut}}.
\]
In particular the [upper bound at the odd order \(j-1\)](EFFECTIVE_TAIL.md)
excludes every order below \(j\) from this smaller strip
\(K_j\le K<K_*\).

More generally, let \(r\ge j\) be the unique index with
\(K_r\le K<K_{r+1}\). By the [strict ordering of the maxima](FINITE_PROGRESS.md#1-global-endpoints-and-order-selection)
and the full-fiber result proved above, the non-affine counts for
ordered axes are as follows.

* Every order below \(r\) is absent.
* At every order above \(r\) there are precisely two open arcs,
  one of each sign.
* At \(r\) even there are no non-affine points. At \(r\) odd there
  is one negative open arc at \(K_r\), one negative circle on
  \(K_r<K<M_r\), a single negative point at \(M_r\), and no
  points above \(M_r\).

## 7. A uniform order bound on a larger strip

For the **same integer** \(j=10^{5\cdot10^{29}}\), every
\(n\ge j\) has the complete angular diagram and signed connectivity
on the larger strip
\[
  K_{\rm long}\le K<K_*,\qquad
  K_{\rm long}=k\!\left(\frac{1+\exp(-2\cdot10^{16})}{3}\right).
\]
In fact the completed space above and including this lower cut
is a closed disk. The only angular critical point is its maximum
and the two non-affine signs have connected loci meeting Kerr
in their closures within the disk.

To see this, \(j/e^N>(10/9)^{N/2}>2^{50}>10^{15}\), since
\(N/2>9\cdot50\). Thus on
\([K_{\rm long},K_{\rm cut}]\) we have both
\(\gamma\le e^{-10^{16}}\) and
\(n\gamma\ge j e^{-N}>10^{15}\). Apply the
[long-case theorem](LONG_CAP.md). Section 6 gives
\(K_n\ge K_j>K_{\rm cut}\). Use the cap disk above \(K_a\)
and the regular product argument of §5 down to \(K_{\rm long}\)
if \(K_a>K_{\rm long}\). Otherwise truncate the cap disk at
\(K_{\rm long}<K_n\), removing only a regular collar.
In either product the two affine intersections persist as
disjoint marked sections. Lifting the level direction tangent
to the sections preserves them in the product. The two signed
arcs therefore continue without splitting, and each reaches
its corresponding connected part of the cap.

This order bound only covers the specified strip. For all-angle
connectivity, the remaining uniform estimate must handle
\(0<K<K_{\rm long}\), including the small-\(K\) end.

## Verification

Run the [companion](bounded_cap.py) with SymPy. See
[the replay](bounded_cap_replay.txt) for the identities and
numerical implications checked. The rank and compactness
arguments above are written proofs outside Lean.
