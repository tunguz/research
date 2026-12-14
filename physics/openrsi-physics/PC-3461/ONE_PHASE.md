# Phase bounds at order one from the two logarithmic fluxes

Use ordered axes on \([-1,1]\), \(\Lambda=-1,\ c=1\), and write
\[
 b=5/26,\quad m=7/26,\quad K_1=8m^3(1-m)^2(1-2m),\qquad
 ds=dx/\sqrt Q,\quad s\in[0,\ell],\quad H=(\pi/\ell)^2,\quad h=H/b.
\]
Use \(X=-\cos(\sqrt H s),\ t=dx/dX,\ w=(1-X^2)t_X/t\).

**Theorem.** Every regular profile of order at most one, including
affine resonances, with \(K\ge K_1(1-1/12500)\) satisfies
\[
 \boxed{\ell<9.65,\qquad .55<h<1.04,\qquad |w|<4.5,\qquad
 u:=\log\frac{G^2P}{2m^3(1-m)}<4.96b.}                         \tag{1}
\]
This includes \(K\ge K_1\exp(-.002 b^2)\). The order is used only in
the length estimate. The key change to the
[earlier phase argument](ORDER_PHASE.md) is to add two terms
involving \(R=G^2P\) and its logarithmic derivative to the phase.
The derivative of the resulting phase has one strict sign.

## 1. Preliminary estimates

Let \(k=.03847,\ K_*=32/729,\ \rho=.9569,\ R_0=.074\).
By hypothesis and the [mean bound](MATCHING.md#1-logarithmic-variables-and-necessary-bounds),
\(K_* >K>k>K_*\rho^3,\ 0<G<1\). Put
\[
 p=Q_x/\sqrt Q,\quad J=(\log R)_s,\quad
 D=6G-4+R/G^3+K G^3/R^2,\quad q=6G-2-p^2/2 .
\]
The logarithmic equations and the energy give
\[
 p_s=q,\quad J_s=D-pJ/2,\quad R_s=RJ,\quad
 pJ=D+J^2/4+3((\log P)_s)^2/4 .
                                                               \tag{2}
\]
In particular
\[
 D\le p^2,\qquad |J-2p|\le2\sqrt{p^2-D}.
\]
Minimizing in \(R\) gives \(D\ge6G-4+2\rho/(3G)\).

At the maximum of \(R\), \(D\le0\) by the
[flux maximum argument](ORDER_LENGTH.md#1-a-bound-on-rg2p),
including at a regular axis. Hence \(|3G-1|<.208\) there, and
the minimizing value \((2K)^{1/3}G^2<(4/81)(1.208)^2<R_0\).
The strictly convex function
\[
 D_0(g)=6g-4+R_0/g^3+k g^3/R_0^2
\]
has a tangent at \(g=.3935\) with positive intercept and positive
slope. In particular \(D_0(g)>0\) for \(g>0\). Thus \(R<R_0\)
at the maximum. The degree-nine exponential lower sum gives
\(R_0<2m^3(1-m)\exp(4.96 b)\), proving the claim about \(u\).

For the upper bound on \(h\) use the
[averaging proof](ORDER_PHASE.md#1-the-upper-bound-by-averaging).
Write \(\delta=1/12500,\ a=2m/[3(1-m)]+2m/[3(1-2m)]\).
The inverse mean bound gains a factor \((1-\delta)^{-1/3}<1+\delta/2\)
by the product identity \(K=G^3(P/G)^2 K/(GP^2)\) and Hölder.
Since \(1-a(\bar G/m-1)<2\), the additive loss is at most \(\delta\).
The same averaging calculation now gives
\[
 h\le1+\frac{1-b}{b}\left[
 \frac{(1-a)(32/(3\pi^2)-1)}{(1+\sqrt a)^2}+\frac{\delta}{1-a}
 \right]<1.04.
\]

## 2. A phase with negative derivative

On any nodal interval of the
[conjugated mode](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\(Y\), put \(y=Y_s/Y\). Thus
\[
 y_s=-y^2-V,\qquad V=35G/2-5/2-35p^2/16 .
\]
Choose \(C=1.16,\ L=2.2,\ p_0=5/2,\ S=26/25,\ U=.066\). Define
\[
 z=y+\alpha(p),\qquad
 F=\frac C{\sqrt L}\arctan(z/\sqrt L)+\gamma(p)
                       -\phi(p)J-\psi(p)R .
\]
Here \(\alpha,\gamma,\psi\) are odd, \(\phi\) is even, and all
are continuous. On \([0,p_0]\) use the
[51 rows of integers](one_phase_coefficients.txt), divided by
\(10^6\). At \(p=i/20\) the entries are
\(\alpha_i,\gamma'_i,\phi_i,\psi_i\). Interpolate
\(\alpha,\phi,\psi\) linearly between consecutive knots and use
the constant derivative \(\gamma'_i\) on interval \(i\), starting
at \(\gamma(0)=0\). The last derivative entry is unused. In
particular \(\phi\ge0\). The coefficients were found by a numerical
search, first varying \(\alpha\) and then solving a linear program on
sampled states for the three remaining functions. The proof uses
only the displayed formulas and the integer data. For \(p\ge p_0\) set
\[
 r=p_0-8(5.75)/35,\quad
 \alpha=\tfrac{35}8(p-r),\quad
 \gamma'=\frac{2(1+U/p)}{p^2-S},\quad \phi=0,\quad\psi=10 .
\]

We prove \(-F_s\ge1\) almost everywhere. At a knot with \(p_s=0\)
either adjacent derivative gives the same calculation. At all
other knot crossings the exceptional points are isolated for
each knot. The compositions are locally absolutely continuous
on the nodal intervals. By simultaneous reversal of \(p,J,y\)
it suffices to take \(p\ge0\).

Let \(V_1=V-\alpha' q,\ A=\psi R+\phi' q-\phi p/2\).
By (2) the required inequality is
\[
 C\frac{(z-\alpha)^2+V_1}{L+z^2}\ge
  1+q(\gamma'-\psi'R)-\phi D-AJ.                                \tag{3}
\]
If the right hand side is bounded by \(T\), a sufficient test,
obtained by minimizing a quadratic in \(z\), is
\[
 T<C,\qquad (CV_1-LT)(C-T)-C\alpha^2 T>0 .                      \tag{4}
\]

## 3. The compact region \(0\le p\le p_0\)

Here \(G>.06,\ R>.0008\), since otherwise, successively,
\(2\rho/(3G)-4\) or \(kG^3/R^2-4\) would exceed \(p_0^2\).
On a box in \((p,G,R)\) let \(D_*\) be a lower bound on \(D\).
Discard the box if \(D_*>\sup p^2\). Otherwise (2) and
\(\phi\ge0\) permit the following upper bound in (3),
\[
 T=\sup[1+q(\gamma'-\psi'R)-\phi D_*-2pA]
                  +2\sup|A|\sqrt{\sup p^2-D_*}.                  \tag{5}
\]
All suprema may be replaced by upper bounds.

For the lower bound write \(y_0=R/G^2\). Use
\(y_0+k/y_0^2\ge 2\rho/3>.637933333\).
If the interval for \(y_0\) lies below .425 or above .426,
also use the endpoint nearest the minimizer
\((2k)^{1/3}\in(.425,.426)\). Denote the resulting lower bound
on \(y_0+k/y_0^2\) by \(c_0\). For any midpoint \(g\) of the
\(G\) interval we have
\[
 D\ge 6G-4+c_0/G\ge 12g-4+(c_0-6g^2)/G
\]
by completing the square. The last expression gives \(D_*\).

The [integer verifier](one_phase.cpp) applies (4)–(5) on the
50 slabs and the full rectangle \([.06,1]\times[.0008,.074]\).
It bisects the largest width after multiplying the widths in
\(p,G,R\) by \(1,7,40\), respectively, keeping both closed children.
All endpoints are integers scaled by \(10^9\). Products use signed
128-bit intermediates and divisions round outward. The only
floating-point proposal, a square root, is checked by squaring
in integer arithmetic before use. Overflow checks and assertions
are enabled. The test succeeds in 9,209,371 terminal boxes.

## 4. Exterior region \(p\ge p_0\)

In this region \(V_1=25/4-35G/4\). Put \(g_c=(4+S)/12=.42\).
If \(G\le g_c\) then \(q\le-(p^2-S)/2\), so
\(1+q\gamma'\le-U/p\). Moreover \(D\ge4\sqrt\rho-4>-.088\)
and \(pJ\ge D\), giving \(10RJ\ge-10\cdot .088 R_0/p>-U/p\).
Thus (3) follows from \(V_1>0\).

Suppose \(G\ge g_c\). We claim
\(D\ge D_0(G)>0,\ RD\ge R_0D_0(G)\).
Indeed \(R_0^3<2k g_c^6\) puts the minimizer in \(R\) above
\(R_0\). For \(RD\) use convexity and the negative derivative
at \(R_0\). The derivative is bounded above by
\(6G-4+2R_0/G^3-kG^3/R_0^2\), negative at \(g_c\) and decreasing.
The verifier checks its derivative on the three intervals cut
by \(1/2,3/5\). Now (2) gives
\(J\ge D(1+D/(4p^2))/p\), by using \(J\ge D/p\) in its square.

Use boxes \(G\in[a,b'],\,t_1=1/p\in[c,d]\) in
\([g_c,1]\times[0,1/p_0]\). Put \(D_*=D_0(a)\), valid by
monotonicity. Discard a box if \(D_* c^2>1\). Otherwise the
right side of (3) is bounded above by \(t_1^2 T_1\) where
\[
 T_1=\frac{12b'-4-S+Ud\max(0,12b'-4)}{1-Sd^2}
    -\frac{10R_0D_*}d(1+c^2 D_*/4).
\]
In fact the extra numerator from \(U\) before taking an upper
bound is \(U t_1(12G-4-1/t_1^2)\). Since
\(\alpha=(35/8)(1-r t_1)/t_1\), (4) reduces to the tests
\[
 \tau<C,\qquad C\left(25/4-35b'/4-
             \frac{T_1 Z^2}{C-d^2T_1}\right)-L\tau>0 .
\]
Take \(\tau=d^2T_1,\ Z=(35/8)(1-r c)\) for \(T_1\ge0\)
and \(\tau=c^2T_1,\ Z=(35/8)(1-r d)\) otherwise. In the
denominator using \(d\) gives an upper bound for the fraction
for both signs. The [rational check](one_phase.py) covers the
whole region in 219 terminal boxes.

## 5. Integration and reproduction

The mode is regular and has simple interior zeros. At each
axis \(Y\) is a nonzero smooth factor times the inward distance
to the power \(7/2\). The variable \(y\) therefore tends to
\(+\infty,-\infty\) at the left and right ends of each nodal
interval. At the two axes \(p\) and \(\alpha(p)\) diverge with
these same respective signs, so \(z\) has the same limits as
\(y\). All terms other than the arctangent cancel at interior
zeros. The combined endpoint contribution of \(-\psi R\)
is \(-10(R_{\rm left}+R_{\rm right})<0\), and \(\phi=0\) there.
There are at most two nodal intervals. Consequently
\[
 \ell\le 2\pi C/\sqrt L + 2\gamma(p_0)
            +4\int_{p_0}^\infty\frac{1+U/p}{p^2-S}\,dp <9.65 .
\]
The terms use \(C/\sqrt L<.7822,\ 2\gamma(p_0)<2.996\), and
an integral contribution \(<1.725\). For the last term use
\(j=S/p_0^2\), the first ten terms of
\((4/p_0)\sum_{i\ge0}j^i/(2i+1)\) with a geometric remainder,
and \(2U/(p_0^2-S)\) for the part with \(U/p\) since
\(1/p\le p/(p^2-S)\).
Now \(3.14<\pi<22/7\) gives \(h>.55\).
The [maximum test for \(w\)](ORDER_TWO.md#1-a-common-phase-coordinate)
gives \(w^2\le C_0/(1-1/(4C_0))<4.5^2\) with
\(C_0=1+2/(.55 b)\). This completes (1).

Run with Python, assertions enabled and a C++17 compiler supporting
signed 128-bit integers and overflow traps. The proof and the
[arithmetic replay](one_phase_replay.txt) are outside Lean.

~~~sh
python3 -B one_phase.py
~~~
