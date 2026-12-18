# Comparing two slopes from the regular axis

The [uniqueness formulation](halfline_order.md) compares two stable
shots at the same \(g,S\), with possibly different angular constants.
The following comparison holds throughout the positive angular range.
It localizes any possible reversal to a later part of the trajectory.
It leaves open whether such a late reversal can occur.

## 1. Uniform order through a common cut

Use \(x\) with \(Q(0)=0,\ Q'(0)=1\) and prime denoting \(d/dx\).
Take any two stable shots with
\[
 g=G(0),\quad -S=G''(0)=D-2(1-g)(P-g),\quad
 P=G'(0)+2g(1-g),\qquad K=2gPD .
\]
Label them by \(P_2>P_1\), and set \(d=P_2-P_1\),
\(\Delta f=(f_2-f_1)/d,\ \bar f=(f_1+f_2)/2\).
Then \(\Delta D=2(1-g)\), and \(K_2>K_1\).
Use the [adjoint](../../../AXIS_ADJOINT.md) \(b=G P(x)\) and
volume \(B=Gb\), where \(P(x)\) is the evolving field. Here \(b\)
is distinct from the constant denoted by \(b\) in the uniqueness note.
Define
\[
 V(x)=g[1+2x-3(1-g)x^2]+[\bar D+2(1+g)\bar P]\,x^2/2.
\]

**Comparison.** On \(0<x\le h=2/5\),
\[
 \frac45 x<\Delta G<\frac76 x,\qquad
 \Delta G'>\frac16,\qquad
 \Delta Q>0,\qquad \Delta Q'>0,\qquad \Delta b>V/4,
\]
\[
             \Delta B>\tfrac45 x\,\bar b+V\bar G/4.             \tag{1}
\]
In proper distance \(dx/ds=\sqrt Q\), use \(\Delta_s\) to compare
the two shots at the same \(s\). As long as \(0<x_i(s)\le h\),
\[
  x_2(s)>x_1(s),\qquad \Delta_s G>x_1(s)/2,\qquad
  \Delta_s B>0,\qquad \Delta_s(Q'/\sqrt Q)>0.                    \tag{2}
\]
This includes \(0<s\le13/12\).

All bounds also hold for a single stable shot and the IVP derivative
\(X=\partial_P+2(1-g)\partial_D\) in place of the divided difference,
with \(X_s x>0\) in (2). No stable interpolation of the data is needed.
In particular the derivative estimates apply even if the stable
shot is isolated on its line.

The upper stationary root \(m\in(1/3,1/2)\) decreases with \(K\).
Thus at infinity \(G\to m,\ B\to A=2m^3(1-m)\),
and \(Q'/\sqrt Q\to2\sqrt{3m-1}\) would all be in the opposite
order. Any two distinct stable shots must reverse **each** of these
three orders after the common cut in (2). Also (1) at \(h\) implies
the necessary separation bound
\[
 A(K_2)-B_1(h)>
 d\,\frac{V(h)}4
 \left(\frac g5+\frac6{25}\bar P+\frac1{30}\bar D\right).       \tag{3}
\]
This can exclude a larger stable slope from information at the first
one. The left side can be replaced by \(A(K_2)-g^2P_1\) to use axis
data alone. The proof uses the standard volume monotonicity and
\(B\le A(K)\), including the homogeneous shot.

## 2. Scalar estimates without inverse powers of the input jets

We use \(0<G<1,\ 0<g<1,\ 0<P<11/4,\ 0<D<4\) from the
[jet estimates](../../../VOLUME_CUT.md) and the maximum test.
Write \(Y=G'',\ W=G'''/G\). Then
\[
 Q''=6G-2,\qquad Y'=GW,\qquad QW'+3Q'W=-10Y.
\]
Hence \(|Y(0)|\le11/2\),
\(x(1-x)\le Q\le x(1+2x)\), and \(Q/[x(1-x)]\) is increasing,
by integrating \(Q''+2=6G\ge0\).
For \(k,j\ge0\) integers put
\[
 M_{k,j}(x)=\int_0^1 \frac{t^k}{1-x}
              \left(\frac{t(1-tx)}{1-x}\right)^j\,dt .
\]
These functions have nonnegative power series for \(0\le x<1\),
by writing \((1-tx)/(1-x)=1+(1-t)x/(1-x)\).
If \(Qf'+(j+1)Q'f=u\), with \(f\) regular at zero and
\(|u|\le C x^k\), integration with the factor \(Q^j\) gives
\[
               |f(x)|\le C x^k M_{k,j}(x).                    \tag{4}
\]

Normalize \(Y,W\) by \(Y(0)\), keeping \(G,Q\) fixed, and write
the normalized functions as \(\widetilde Y,\widetilde W\). If
\(Y(0)=0\), use the regular linear solution with
\(\widetilde Y(0)=1\) and multiply back by zero.
While \(|\widetilde Y|\le1\), (4) gives
\[
 |\widetilde W|\le 10M_{0,2}\le
 w(x)=10/3+5x+7x^2+(28/3)x^3+25x^4.
\]
The coefficients through degree three coincide, and the remainder
divided by \(x^4\) is increasing, so the test at \(h\) suffices.
Since \(\int_0^h w<2\), the total variation of \(\widetilde Y\)
before a first exit is less than two. It cannot reach \(-1\).
It decreases strictly until its first zero by the integrated
equation for \(\widetilde W\), and cannot return to \(1\)
after reaching zero by the same variation bound.

With \(a(x)=(11/2)w(x)=\sum a_i x^i\), we have on the whole interval
\[
 |Y|\le11/2,\qquad |W|\le a(x),\qquad
 |W'|\le22 a(x)M_{0,3}(x).
\]
Indeed \(QW''+4Q'W'=(6-28G)W\), so (4) applies using the
maximum of \(a\) up to the evaluation point.
At \(h\), the coefficient
\(\int_0^h(h-y)\widetilde Y(y)\,dy\) lies in
\([1/30,h^2/2]\) since \(\widetilde Y(y)\ge1-\int_0^y w\).
Substitute \(Y(0)=D-2(1-g)(P-g)\) in Taylor's formula to obtain
\(G(h)\ge g/5+6P/25+D/30\), proving the estimate used in (3).

## 3. Comparing the scalar equations

Set \(C=7/6,\ R(x)=52+200x+1400x^2\). We prove simultaneously
\[
            |\Delta G|\le Cx,\qquad
            |\Delta W|\le Cx^2R(x).                            \tag{5}
\]
Indeed \(\Delta G(0)=\Delta Y(0)=\Delta W(0)=0\) and
\(\Delta G'(0)=1\). Also \(\Delta W'(0)=0\) by the differentiated
equation for \(W\). At the axis the coefficient of \(x^2\) in
\(\Delta W\) is \(-14 W(0)/5\), from the equations below,
and its absolute value is less than \(52C\). Thus (5) starts
strictly for small positive \(x\).

Assume (5) up to \(x\). Integration gives
\[
 |\Delta Q'|\le3Cx^2,\quad |\Delta Q|\le Cx^3,\qquad
 |\Delta Y|\le Cx^2 T(x),\qquad
 T(x)=\sum_i \frac{a_i+R_{i-1}}{i+2} x^i,
\]
where \(R_j=0\) outside the range of coefficients in \(R\).
Here \(\Delta Y'=\bar W\Delta G+\bar G\Delta W\).
Another two integrations of the bound on \(\Delta Y\) give
\[
 |\Delta G'-1|<5/6,\qquad |\Delta G-x|<x/6 .
\]
For the remaining bound use
\[
 Q_2(\Delta W)'+3 Q_2'\Delta W=
       -10\Delta Y - 3 W_1\Delta Q'-W_1'\Delta Q .
\]
By (4), \(|\Delta W|\le Cx^2 L(x)\) where
\[
 L(x)=\sum_i(9a_i+10T_i)x^i M_{i+2,2}(x)
             +22x\,a(x)M_{0,3}(x)M_{3,2}(x).
\]
Here \(T_i\) denotes the coefficient of \(x^i\) in \(T\).
The exact checks give \(L(0)<52,\ L'(0)<200,\ L(h)<R(h)\).
Since the coefficients of \(L\) are nonnegative,
\((L(x)-52-200x)/x^2\) is increasing for \(0<x\le h\).
This closes both bounds strictly, proving (5) by continuation.
It also gives \(\Delta G>4x/5\) and \(\Delta G'>1/6\).
The signs of \(\Delta Q,\Delta Q'\) follow by integration.

## 4. Comparing the adjoints

From the [regular adjoint formulas](../../../AXIS_ADJOINT.md#1-the-adjoint-equation),
\(b'''=-Wb\) and the quadratic Taylor polynomial of \(b\) is
\[
 T_b(x)=gP[1+2(2g-1)x+(P+(1-g)(1-4g))x^2]
              +2xgD[1-(1-g)x]+PDx^2/2.
\]
Consequently \(\Delta T_b=V\). For \(0\le t\le x\le h\), the upper bound
\[
 \bar T_b(t)\le g[(11/4)(1+2x+15x^2/4)+8x]+(11/4)\bar D x^2/2
\]
also holds with absolute values on the left, by bounding each
coefficient in the square bracket of the first term in \(T_b\)
and using \(0\le1-(1-g)t\le1\) in the second.

Write \(\mathcal I^3 f(x)=\frac12\int_0^x(x-y)^2 f(y)\,dy\),
\(\theta=\mathcal I^3 a(h)<0.235\).
By positivity of the individual \(b_i\),
\(|\overline{Wb}|\le a\bar b\). Thus
\[
 \sup_{t\le x}\bar b(t)\le
 \frac{\sup_{t\le x}|\bar T_b(t)|}{1-\theta}<10 V(x).
\]
For the last inequality use \(1+2x-3x^2\ge1+4x/5\) and the
increasing ratio of the displayed quadratic coefficient of \(g\)
to \(1+4x/5\).
Moreover \(\sup_{t\le x} V(t)\le(100/99)V(x)\), since
\(1+2x-3x^2\) increases through \(1/3\), then decreases only
from \(4/3\) to \(33/25\). The other terms after extracting
\(g(1+2x-3x^2)\) are increasing.

Finally
\[
 \Delta b=V-\mathcal I^3(\bar W\Delta b+\bar b\Delta W).
\]
Taking the supremum of \(|\Delta b-V|\) through \(x\), dividing
by \(V(x)\), and using (5) bounds the result by
\[
 \frac{(100/99)\theta+10C\,\mathcal I^3(y^2R(y))(h)}
      {1-\theta}<3/4 .
\]
Hence \(\Delta b>V/4\), and the exact product rule for \(Gb\)
proves (1).

## 5. Proper distance

Since \(Q_2>Q_1\), integration of \(s_i'(x)=Q_i^{-1/2}\)
gives \(x_2(s)>x_1(s)\). For brevity put \(x_i=x_i(s)\).
By the bounds on \(\Delta Q\) in §3,
\[
 0<\Delta_s x
 \le\sqrt{x_2(1+2x_2)}\,\frac{C x_1^{5/2}}{5(1-x_1)^{3/2}}.
\]
Indeed compare inverse times first through \(x_1\) using the
mean value bound on \(Q^{-1/2}\), then bound \(dx_2/ds\) by
its upper estimate through \(x_2\). Since
\(G_2'(x)\ge-1/2-(11/2)h\), the possible loss in \(\Delta_s G\)
relative to \(\Delta G(x_1)\) is less than \(3x_1/10\).
Monotonicity of \(B_2\) gives \(\Delta_s B\ge\Delta B(x_1)>0\).
Finally \(r_i=Q_i'/\sqrt{Q_i}\) satisfies
\[
 (\Delta_s r)_s+\tfrac12(r_1+r_2)\Delta_s r=6\Delta_s G .
\]
The integrating factor \(\sqrt{Q_1Q_2}\) kills the initial boundary
term, proving the last strict sign. The time through \(h\) is at
least \(2\sqrt h(1-h/3)>13/12\) by
\((1+2x)^{-1/2}\ge1-x\).

Every divided difference equation used here has the same form
for the IVP derivative with both base orbits equal. The bounds
on the change of time then follow by differentiating the inverse
time integral. Thus the tangent conclusion follows directly.

All rational constant checks can be replayed from the repository
directory with Python 3 and assertions enabled.

~~~sh
python3 -B research/detached/general/slope_comparison.py
~~~

## 6. A second sign reversal required by triple contact

The [triple contact reduction](slope_contact.md) makes a higher
difference useful. For three stable shots with the same \(g,S\)
and \(P_1<P_2<P_3\), set
\[
 [f]=\frac{\Delta_{23}f-\Delta_{12}f}{P_3-P_1}.
\]
Use \(V_{23}\) for the polynomial in §1 from shots two and three.
Through \(0<x\le z=1/4\) we have
\[
 [b]>x^2/3,\qquad
 [B]>G_1 x^2/3+xV_{23}/16.                                   \tag{6}
\]
In contrast, \([B]\) tends to a strictly negative value at infinity.
In fact \(P\mapsto K(P)\) is increasing and strictly convex, and
\[
 A_K=\frac{1}{4(m-1)(3m-1)},\qquad
 A_{KK}=\frac{3m-2}{16m^2(m-1)^3(3m-1)^3(4m-3)}
\]
are both negative. Thus the limiting function \(A(K(P))\) is strictly
concave. All conclusions hold also for \([f]=X^2 f/2\) at a stable
shot satisfying \(XF=X^2F=0\) for the analytic residual \(F\) in
the uniqueness note.

**Proof at the cut.** Use
\[
 [uv]=u_1[v]+(\Delta_{12}u)(\Delta_{23}v)+v_3[u].
\]
Sections 2–3 on this shorter interval give
\[
 |W|\le30,\quad |W'|\le270,\quad
 |\Delta W|\le225x^2,\quad |\Delta Y|\le37x^2,\quad
 |\Delta W'|\le2900x.
\]
For the last estimate apply \(Q\ge3x/4,\ Q'\le2\) to the
equation for \(\Delta W\). We claim
\[
 |[Y]|\le200x^4,\qquad |[G]|\le7x^6,\qquad |[W]|\le1800x^4 .
\]
All three ratios are bounded at zero. Indeed \([G],[G'],[Y]\)
vanish there, giving \([G]=O(x^3)\), \([Q]=O(x^5)\).
From the equation for \(\Delta W\) the \(x^2\) coefficient is
independent of the pair, so \([W]=O(x^3)\).
Then \([Y]'=[GW]=O(x^3)\), improving the bounds to
\([Y]=O(x^4),\ [G]=O(x^6)\). Applying (4) to the equation below
gives \([W]=O(x^4)\).

Let \(N\ge1\) be the smallest common multiplier of the three
proposed bounds on \([0,z]\). Then
\(|[Q]'|\le6Nx^7,\ |[Q]|\le(3/4)Nx^8\). Integrating
\([Y]'=[GW]\) gives
\[
 |[Y]|\le Nx^4(30z^3+225C/4+1800z/5)<200Nx^4.
\]
Two integrations improve the multiplier for \([G]\) strictly.
Finally
\[
 Q_1[W]'+3Q_1'[W]=-10[Y] -[Q]W_3'-3[Q]'W_3
       -(\Delta_{12}Q)(\Delta_{23}W')
       -3(\Delta_{12}Q')(\Delta_{23}W).
\]
By (4) the bound for \(|[W]|/(Nx^4)\) is
\[
 M_{4,2}(z)\,[2000+2900C+9\cdot225 C
                      +z^3(270\cdot3 z/4+18\cdot30)]<1800.
\]
All improvements are uniform, so \(N=1\).

The polynomial in §4 gives \([T_b]=(1+g)x^2\).
Here \(V_{23}\) is increasing and below two,
\(b_3\le20V_{23}\), and \(\Delta_{23}b\le(7/4)V_{23}\).
Using \([b]=[T_b]-\mathcal I^3[Wb]\), the supremum of
\(|[b]-(1+g)x^2|/((1+g)x^2)\) is at most
\[
 \frac{t+2(225\cdot(7/4)z^3/60+20\cdot1800 z^5/210)}{1-t}
 <2/3,\qquad t=30z^3/60.
\]
In \([B]=[Gb]\) the middle term exceeds \(xV_{23}/5\),
and the last has magnitude at most \(7\cdot20 x^6V_{23}\).
This proves (6), including the coincident case by the identical
second variation equations.

**The limiting value at a contact.** Keep \(K,c\) fixed in the
analytic chart for each trial slope and replace its \(F\) coordinate
by zero. If \(F=XF=X^2F=0\), this projects the trial line to a curve
of stable data agreeing through second order at the base slope.
Consequently all derivatives through order two at each finite \(x\)
agree. On the stable curve, \(B-A(K)\) and its derivatives through
order two at fixed proper distance decay exponentially by the
[weighted analytic stable graph](../../../TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
Locally in \(K\) one can use a fixed slightly smaller exponential
rate, since the limiting stable spectrum stays strictly in the
left half-plane. The same estimate holds for \(r-2\sqrt{3m-1}\)
and for the first two time derivatives, using the analytic flow.
In particular differentiating \((\log q)_s=r/2\) shows that the
first two parameter derivatives of \(q=\sqrt Q\), divided by \(q\),
are \(O(1+s)\) and \(O((1+s)^2)\). Integrating \(x_s=q\) and
using \(x/q=O(1)\) gives the same polynomial bounds on the first
two parameter derivatives of the inverse \(s(x)\). These factors
preserve exponential decay with a smaller rate under the chain rule.
Hence \(X^2 B(x)\to (A\circ K)''(P)<0\) as claimed.

This necessary change of convexity is independent of the required
change of monotonicity in §1. Neither estimate establishes the
absence of a later reversal.
