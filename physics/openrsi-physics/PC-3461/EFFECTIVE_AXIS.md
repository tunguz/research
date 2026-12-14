# A quantitative axis oval at the upper angular endpoint

Take any complete regular profile including either affine resonance,
in the normalization of [the endpoint limit](NEAR_EXTREMAL_LIMIT.md).
There is **no lower bound on the order** in the following result.
Use
\[
 \gamma=\sqrt{3m-1},\quad K=8m^3(1-m)^2(1-2m),\quad m>1/3,
 \quad X=\log(G/m),\quad h=\log(2m^3(1-m)/(G^2P)).
\]
Here \(P\) is the metric function. Set
\(\mu=h/\gamma^2,\ \nu=X/\gamma^{3/2}\). The sign convention
for \(\mu\) is opposite to the signed height in the endpoint limit.
Write \(\mu_c=\min\mu\), and use subscript \(i\) for either axis.

**Bounds.** For \(0<\gamma\le10^{-16}\), throughout the profile,
\[
        0\le\mu\le 10^8,\qquad |\nu|\le10^{10}.
\]
For \(0<\gamma\le10^{-320}\), define
\(V(y)=y^2(1-2y/15)\) and \(C_0\) as in the endpoint limit. Then
\[
 \boxed{\left| C_0^2\nu_i^4-V(\mu_i)+V(\mu_c)\right|
                          \le10^{60}\gamma^{1/4}.}                   \tag{1}
\]
In particular \(0\le\mu_c\le6\), \(\mu_i\le 15/2+10^{60}\gamma^{1/4}\),
and \(|\nu_i|<4\). If a mode has \(n\gamma\ge10^{14}\), the
[scaled core](SCALED_CORE.md) gives \(\mu_c<10^{-76}\). Thus the
distance in the **squared equation** of the limiting oval is at
most \(10^{60}\gamma^{1/4}+10^{-152}\). The \(V(\mu_c)\) term
allows for the shorter profiles when \(n\gamma\) is bounded.
The estimates also apply to affine profiles without imposing a mode,
except for the statement using the scaled core.

These deliberately conservative cutoffs give effective control
of the actual axis data in the small-\(\gamma\) limit. This is
a value estimate. Exclusion of extra components needs further
control, in particular of derivatives of the two end maps and
the finite-length angle condition. No numerical order threshold
follows here.

## 1. Uniform control of the axis flux

Use the inward volume coordinate \(x\) with \(Q_x(0)=1\) separately
at each axis. Put \(q=\sqrt Q,\ dx=q\,ds\), and
\[
 r=Q_x/q,\quad p=-h_s,\quad v=X_s,\quad
 T=q p,\quad Z=p^2-3pv+3v^2,\quad
 L=2(1-m)e^{-3X-h},\quad J=2(1-2m)e^{3X+2h}.
\]
From the [field equations](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros),
\(h\ge0,\ h_{xx}\ge0\) and
\[
 \begin{aligned}
 D&=6G+L+J-4,\quad H=2G+L-2,\quad Q_{xx}=6G-2,\\
 T_x&=D,\qquad (qv)_x=H,\qquad rp=D+Z,\\
 p_s&=(D-Z)/2,\quad v_s=H-rv/2,\quad q_s=Q_x/2 .
 \end{aligned}
\]
Write \(A=D+2\gamma^2h\), the sum of the three exponential
remainders with weights \(6m,2(1-m),2(1-2m)\) and arguments
\(X,-3X-h,3X+2h\). One of the last two arguments is at least
\(h/2\) and its weight is above \(1/2\). Thus
\[
 A\ge h^2/16,\qquad D\ge A/2-32\gamma^4,\qquad
 E:=A+Z\le 2rp+64\gamma^4.                                   \tag{2}
\]
At the minimum of \(h\), including a minimum at a regular endpoint,
\(D\le0\), hence \(\mu_c\le32\).

Consider the [corrected radial flux](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
\[
 R=Q_x+\kappa qv-3T/2,\qquad \kappa=6m/(6-8m).
\]
In the present range \(\kappa<.61\), and
\[
 2\gamma^2-h-1.5 A\le R_x\le2\gamma^2-.7h,\qquad R(0)=1.       \tag{3}
\]
This follows by expansion. The coefficient of \(-h\) is
\(2\kappa(1-m)-3\gamma^2\), and the three remainder coefficients
relative to the weights of \(A\) lie in \([-1.5,0]\).
Also \(Z\ge3v^2/4\), so
\[
 |\kappa q v|\le\sqrt{(Q_x T)_++32\gamma^4 Q}.
\]
In particular when \(T\ge0\),
\[
 Q_x\le 2R_++4T+12\gamma^2\sqrt Q.                           \tag{4}
\]

Put \(a=128\gamma^2\). If \(h(0)>a\), let \(x_0\) be the first
point with \(h=a\). Before and up to it, \(D>0,\ T_x>0\), so
\(Q_x>0\) by the shell identity. We can omit the \(32\gamma^4 Q\)
term and obtain \(R\ge-2T\), \(Q_x\le2+4T\) there by (3).
As \(R_x\le-a/2\), writing \(T_0=T(x_0)\) we have
\[
 x_0\le2(1+2T_0)/a,\qquad Q(x_0)\le4(1+2T_0)^2/a.
\]
When \(h(0)\le a\) simply take \(x_0=T_0=0\).

If \(T_0>0\), move forward a volume length
\(d=\min((1+T_0)/\gamma^2,T_0/(64\gamma^4))\).
This is possible since \(T_x\ge-32\gamma^4\) and \(T\) vanishes
at the far axis. On this interval \(T\ge T_0/2\),
\(\int T/Q\,dx\le a\), and \(R\le1+2\gamma^2 d\).
Writing \(Y=\max Q\) on it, integration of (4) gives
\[
 Y\le(1/8+6)(1+T_0)^2/\gamma^2+4aY+12(1+T_0)\sqrt Y
 \quad\Longrightarrow\quad Y<7(1+T_0)^2/\gamma^2 .
\]
Now \(T_0 d\le2aY\), hence \(T_0<2000\gamma^2\) by considering
the two possible lengths. In particular \(Q(x_0)<1/\gamma^2\).

For any \(x_0\le x\le1/\gamma^2\) with \(T(x)>0\), repeat the
argument using length \(d=\min(1/\gamma^2,T(x)/(64\gamma^4))\)
after \(x\). On \([x_0,x+d]\) we have \(T\ge0\) by convexity of
\(h\) up to \(x\) and (2) afterwards. The integral of \(T/Q\)
is again at most \(a\), the length at most \(2/\gamma^2\),
and \(R\le5\). Thus \(Y\le21/\gamma^2+4aY+24\sqrt Y<\infty\),
so \(Y<22/\gamma^2\) and \(T(x)d\le2aY\). Including the initial
layer and negative values of \(T\), we have proved, wherever
\(x\le1/\gamma^2\),
\[
 -32\gamma^4 x\le T(x)\le6000\gamma^2,\qquad
                     \int_0^x A\,dx\le13000\gamma^2 .           \tag{5}
\]

## 2. Removing the logarithmic loss

For \(x\le10^{-8}/\gamma^2\), (3), (5) and
\(\int_0^x h\le4\sqrt{13000\gamma^2 x}\) give \(.95<R<1.01\).
By continuation \(.9<Q_x<1.1\), since up to a first exit
\(Q\le2x\), so \(|\kappa qv|<120\gamma\). The far axis cannot
occur on this segment. Thus the proper length includes
\(0\le s\le s_*=10^{-4}/\gamma\). On this interval
\[
 .4s\le q\le.6s,\quad 1/s\le r\le3/s,\quad
 -32\gamma^4s\le p\le15000\gamma^2/s,\quad
 E\le10^5\gamma^2/s^2.                                      \tag{6}
\]
These segments from the two ends are disjoint by the slope signs.

For \(s\ge1000\) in this segment set
\[
 y=X+2h/5,\qquad B=p+3yv/2 .
\]
Whenever \(E\le10^{-8}\), \(|X|\le2\sqrt E\) by the first
exponential remainder, and \(h\le4\sqrt E,\ |v|,|p|\le2\sqrt E\).
Taylor expansion yields
\[
 \begin{aligned}
 |A-10y^2-2h^2/5|&\le 3000(\gamma^2+\sqrt E) E,\\
 |H+10y/3|&\le300(\gamma^2+\sqrt E)\sqrt E,\\
 |B_s+\gamma^2 h-h^2/5|
   &\le 10^4(\gamma^2+\sqrt E)E+4|p|\sqrt E+6|r|E .            \tag{7}
 \end{aligned}
\]
Indeed the exponential arguments have magnitudes at most
\(2,10,14\) times \(\sqrt E\). The cubic error is at most
\(.17\) times their cubed magnitude. Use \(y_s=v-2p/5\)
and the two equations for \(p_s,v_s\). The terms in \(y^2\)
and \(v^2\) cancel separately.

The point of this correction is that the error in the lower
differential inequality for \(B\) can be integrated backwards.
Put \(b_*=B+\gamma^3\). Since \(|B-p|\le12E\),
\(E\le6|p|/s+64\gamma^4\) and \(p\ge-.0032\gamma^3\),
we get \(b_*\ge\gamma^3/2,\ |p|\le2b_*\).
From (6)–(7), using \(h^2/5-\gamma^2 h\ge-1.25\gamma^4\),
\[
 (b_*)_s\ge -3\gamma^4-4|p|\sqrt E-20 E/s
          \ge-9\gamma^4-250b_*/s^2.
\]
At \(s_*\), (6) gives \(b_*<1.6\cdot10^8\gamma^3\). Integrating
backwards costs a factor at most \(e^{1/4}<1.3\). Thus
\[
 |p|\le6\cdot10^8\gamma^3,\qquad h\le2\cdot10^7\gamma^2
                          \quad(1000\le s\le s_*) .            \tag{8}
\]
For the second bound integrate from \(s_*\) where (6) gives
\(h\le4\sqrt E\le1.6\cdot10^7\gamma^2\).
Bounding \(p\) by (6) alone here would lose a logarithm.

### The last piece to the axis

At \(s=1000\) we have \(x\le300000\), so by (2), (8),
\(|T|\le4\cdot10^{11}\gamma^3\) all the way back to zero.
For \(x\ge1\) on this piece (2) therefore gives
\(E\le10^{12}\gamma^3\), and integrating \(|T|/Q\) gives
\(h\le3\cdot10^7\gamma^2\). For \(0<x\le1\) put \(l=-\log x\).
Using \(3(qv)^2/4\le Q_xT+32\gamma^4Q\) and integrating the
log derivatives from 1 gives
\[
 |X|\le3\cdot10^6\gamma^{3/2}(1+l),\qquad
 h\le4\cdot10^7\gamma^2(1+l).
\]
The three exponential arguments now have magnitude at most
\(10^7\gamma^{3/2}(1+l)\). Hence
\[
 |H|\le10^8\gamma^{3/2}(1+l)x^{-1/2},\qquad
 |D|\le10^{16}\gamma^3(1+l)^2 x^{-1/2}.
\]
Use \(e^{|z|}<2x^{-1/2}\) in the integral Taylor estimates.
Since both fluxes start at zero, total variation costs at most
\(2\int_0^1 (|H|,|D|)l\,dx\) for \((X,h)\), respectively.
The two log moments are 20 and 132. This proves the asserted
axis bounds and, by convexity, the height bound everywhere.
Substituting these bounds back into the fluxes for \(x\le1\)
gives \(|H|<10^{11}\gamma^{3/2},\ |D|<10^{22}\gamma^3\).
In particular on \([0,s_*]\),
\[
 |X|\le10^{10}\gamma^{3/2},\quad
 |v|\le10^{12}\gamma^{3/2},\quad |p|\le10^{23}\gamma^3.         \tag{9}
\]

## 3. Estimates between the two initial segments

Call this central interval \(I\). At distance one or more
from the axes \(|r|\le4\) by radial comparison. Monotonicity of
\(p/q\) and the height bound give \(|p|\le10^9\gamma^2\)
throughout \(I\), integrating on a unit interval towards the left
for positive \(p\), towards the right for negative \(p\). The
\(q\) ratios there are below \(e^2\). Thus (2) gives
\(|X|\le2\cdot10^5\gamma\). With \(B_0=\kappa X+3h/2\) we have
\( |B_0|<.01\). The [corrected Riccati inequality](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
for \(z=e^{-B_0/2}(r+\kappa v-3p/2)\) gives
\(z_s\le e^{B_0/2}(2\gamma^2e^{-B_0}-z^2/2)\).
The absolute endpoint values are below \(4\cdot10^4\gamma\)
by (6). Comparing from both ends proves
\(|r+\kappa v-3p/2|\le5\cdot10^4\gamma\) on \(I\).
Adjacent pieces of length \(10^{-5}/\gamma\) inside \(I\)
therefore have \(q\) ratios below 2 by integrating
\((\log q+B_0/2)_s\). Near a cut, one can simply bound positive
\(p/q\) by its left cut value, or negative by its right cut
value, whenever the needed interval runs outside \(I\). Using
(8) and the same monotonicity argument gives
\[
 |p|\le 2\cdot10^{13}\gamma^3.
\]
First \(|v|\le2\sqrt E\le2\sqrt{8\cdot10^9\gamma^2+64\gamma^4}\)
gives \(|r|<2\cdot10^5\gamma\). Hence (2) improves this to
\[
 E\le10^{19}\gamma^4,\qquad |r|\le10^5\gamma .                 \tag{10}
\]
This proves the asserted global bound for \(X\).

## 4. A length-independent energy comparison

For the rest of the proof take \(\gamma\le10^{-320}\). Use
\(t=\gamma s\) measured from the left, dots for \(t\) derivatives,
and trim just \(\sqrt\gamma\) in \(t\) from either end. Write
\(I^+\) for this larger interval.

First we claim
\[
                 \int_I E\,ds\le2\cdot10^{19}\gamma^3.          \tag{11}
\]
Indeed \(\int|p|\le2\cdot10^8\gamma^2\) by convexity in \(x\).
Integrating \(p_s=rp/2-Z\) and using \(D=rp-Z\) gives
\(\int_I Z\le5\cdot10^{13}\gamma^3\),
\(\int_I|D|\le7\cdot10^{13}\gamma^3\). Repeat the
[integration for the first flux](EFFECTIVE_BAND.md#2-a-uniform-integral-estimate-on-i).
By \(|H|\le6\sqrt E\) as in [the scaled estimate](SCALED_CORE.md#3-a-uniform-halving-step)
and (10),
\[
 \int_I H^2\,ds\le2\left(|[Hv]|+34\int_I Z\,ds+
                 (9/8)\int_I v^2\,ds\right)<4\cdot10^{15}\gamma^3.
\]
The negative of the integral of \((6G-2)h=(r_s+r^2/2)h\)
is at most \(4\cdot10^{13}\gamma^3\) by parts.
The [reverse tangent estimate (1)](EFFECTIVE_BAND.md#2-a-uniform-integral-estimate-on-i)
applies since \(|X|,h<.01\) and \(|r|<3\).
Using \(A\le10P_0\) as in the scaled estimate gives (11).

Put \(P_b=B/\gamma^3\) and
\[
 w=\dot\mu+P_b=(B-p)/\gamma^3,\qquad
 e=\dot P_b+\mu-\mu^2/5 .
\]
Here \(P_b\) denotes a corrected derivative, distinct from the
metric coefficient. On \(I\), (7), (10) and (11) give
\[
 \int_I |w|\,dt\le 3\cdot10^{20}\gamma,\qquad
 \int_I |e|\,dt\le 10^{26}\gamma.
\]
For the mixed term use \(\sup\sqrt E\int|p|\,ds\);
the other two use (11).
On either added piece use inward time \(u\in[\sqrt\gamma,10^{-4}]\).
By (2), (6) and (8),
\[
       E\le4\cdot10^9\gamma^4/u,\qquad |r|\le3\gamma/u.
\]
Thus \(|w|\le5\cdot10^{10}\sqrt\gamma\) there.
For \(e\) the first two terms on the right of (7), divided
by \(\gamma^4\), are bounded by
\[
 10^4(\gamma^2+7\cdot10^4\gamma^{7/4})4\cdot10^9/\sqrt\gamma
       +4(6\cdot10^8)(7\cdot10^4)\gamma^{3/4}.
\]
The last term divided by \(\gamma^4\) is at most
\(72\cdot10^9\gamma/u^2\), with integral at most
\(72\cdot10^9\sqrt\gamma\). Thus on \(I^+\) we have
\(\int(|w|+|e|)\,dt\le10^{26}\sqrt\gamma\) and
\(\sup|P_b|<3\cdot10^{13}\). Since
\[
       (P_b^2-V(\mu))^{\boldsymbol{\cdot}}=2P_b e-V'(\mu)w ,
\]
the energy changes by at most \(10^{43}\sqrt\gamma\)
on the whole trimmed interval.

At the minimum of \(h\), (2) gives \(A\le64\gamma^4\).
The first inequality in (7) therefore implies \(\mu_c\le6\)
since \(.4\mu_c^2\le2\mu_c+10^{-6}\).
If the minimum is in \(I^+\), \(p=0\) there and
\(|P_b|=|w|\le10^{21}\sqrt\gamma\). Otherwise at the nearest
trimmed endpoint, inward \(p\le0\), so (6) bounds
\(|p|/\gamma^3\le32\sqrt\gamma\). The height difference
in \(\mu\) between any two points of that removed segment
is at most \(10^{23}\sqrt\gamma\) by (9). Consequently
at the cut \(s=\gamma^{-1/2}\) from **either** axis,
\[
   \left|(p/\gamma^3)^2 - V(\mu_i)+V(\mu_c)\right|
                            \le10^{45}\sqrt\gamma.              \tag{12}
\]
Here \(|V'|\le10^{16}\) on the entire height range, and the
same height comparison applies from the cut to its own axis.
The square removes the orientation ambiguity.

## 5. Identifying the initial velocity

Take \(S=\gamma^{-1/2}\), \(\Omega^2=10/3\). Let \(Y\) be the
regular solution of
\[
 Y_{ss}+Y_s/s+\Omega^2Y=0,\qquad Y(0)=1,\quad Y_s(0)=0 .
\]
Its usual oscillator energy decreases, giving \(|Y|\le1\),
\(|Y_s|\le\Omega\). Put \(Y_1=\sqrt{s/2}\,Y\), so the energy
\[
 L_1=(Y_{1,s})^2+(\Omega^2+1/(4s^2))Y_1^2
\]
has derivative \(-Y_1^2/(2s^3)\). Therefore
\(C_0=3\lim L_1\) is the same constant as in the
[limiting calculation](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters).
For \(s\ge1/2\), \(L_1\le4\). By the flux
\((sY_s)_s=-s\Omega^2Y\), \(Y(1/2)\ge1-\Omega^2/16\).
Since \(L_1/(\Omega^2+1/(4s^2))\) is nondecreasing this gives
\(1<C_0\le12\). Integrating the derivative and expanding \(Y_1\)
yields
\[
 \left|\frac{3S}{2}((Y_s)^2+\Omega^2Y^2)(S)-C_0\right|\le100/S.
\]

On \([0,S]\), \(q_{ss}=(3G-1)q\). By (6), (9) and integrating
\((s q_s-q)_s=s q_{ss}\), we have
\(|r/2-1/s|\le10^{11}\gamma^{3/2}s\).
Now \(y=X+2h/5\) satisfies exactly
\[
 y_{ss}+r y_s/2+\Omega^2 y = H-2D/5+\Omega^2 y .
\]
The right hand side is bounded by \(10^{23}\gamma^3\) by (9)
and Taylor's formula for \(H,D\). Hence
\(y/\gamma^{3/2}-\nu_iY\) solves the regular oscillator equation
with damping \(1/s\), initial value at most \(4\cdot10^7\sqrt\gamma\)
in modulus, zero initial velocity and forcing bounded by
\(10^{24}\gamma^{3/2}(1+s)\), using (9).
The oscillator norm grows by at most the integral of the forcing.
At \(S\) the two vectors
\[
 \frac{\sqrt S}{\gamma^{3/2}}(\Omega y,y_s),\qquad
                \nu_i\sqrt S (\Omega Y,Y_s)
\]
differ by at most \(10^{25}\gamma^{1/4}\).
The second has norm below \(10^{12}\) by the energy bound.

Finally the shell at \(S\) gives
\[
 \left|\frac{p}{\gamma^3}
       -\frac{3S}{2\gamma^3}(\Omega^2 y^2+y_s^2)\right|
                          <10^{39}\sqrt\gamma .
\]
Indeed \(|r S/2-1|\le10^{11}\sqrt\gamma\), \(|p|/\gamma^3\le6\cdot10^8\)
there, and \(E\le4\cdot10^9\gamma^{7/2}\).
Use (7) and \(v=y_s+2p/5\) to bound the error between
\(D+Z\) and \(10y^2+3y_s^2\) by \(10^{24}\gamma^4\).
Together these bounds imply
\[
          |p/\gamma^3-C_0\nu_i^2|\le10^{40}\gamma^{1/4}.
\]
Both terms are then at most \(10^9\) in absolute value.
Squaring and using (12) proves (1). Since \(V(\mu_c)\ge0\),
\(V\le25/3\) on the positive half-line, and
\(V(y)\le-(15/2)(y-15/2)\) beyond \(15/2\), all stated
axis bounds follow.

## Verification and limits

Run `python3 -B effective_axis.py` with SymPy and assertions
enabled. The [checks](effective_axis.py) verify identities and
scalar margins, with [saved output](effective_axis_replay.txt).
The ODE inequalities and integrations are written arguments outside
Lean. In particular (1) does not assert convergence of the
derivatives in the axis parameters or prove transversality.
