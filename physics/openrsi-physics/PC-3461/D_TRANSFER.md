# An earlier incoming cut at the affine double end

Use the equations and notation of [the bridge test](D_BRIDGE.md).
In particular \(p=u'\) and the variations are at fixed \(m\), with
\(Y=\delta R,\ P=\delta p,\ \Delta=|\delta\alpha|\).

**Early cut theorem.** Let \(.42\le m\le.45\). Suppose a regular
nonconstant solution tending to \(E_+\) satisfies at a finite cut
\[
 \begin{gathered}
 -1.1\le R_i\le-.8,\qquad |u_i|\le1/4,\qquad |l_i|\le1/8,\\
 .04\le p_i\le.15,\qquad A_i\sqrt{p_i}\le10^{-5}.
 \end{gathered}
\]
Any variation with
\[
 Y_i\ne0,\qquad |P_i|\le3p_i |Y_i|,\qquad
                   \Delta_i\le5 A_i |Y_i|
\]
is transverse to the stable manifold. The test also works for
\(.006\le p_i\le.15\) if the last factor 5 is replaced by 1.2. For
\(.10\le p_i\le.15\) it can be increased to 8.

The proof propagates the cut to \(p=.006\). It uses stability
to control either possible exit of \(R\), even when the shot
spends a long time near the negative equilibrium. Run
`python3 -B d_bridge_transfer.py` to check the rational bounds.
[Section 3](#3-an-exclusion-in-ordinary-axis-data) applies this
criterion in a uniform neighborhood of the double end.
These estimates are outside Lean.

## 1. The incoming segment

As in the bridge test, \(A>0,\ p>0,\ u\le0\), so throughout
the future \(|u|\le1/4\). Use (B1), (B4), (B6), (B7) there.
Throughout the argument, for \(|l|\le1/8\),
\[
 \begin{gathered}
 |F|\le.227|u|+.211|l|,\qquad
 |b|\le.94 A+.05p,\quad |y-b|\le.058|l||b|+.05p,\\
 |l|\le A+k^3p|b|+2k|R||y-b|+.18|u|.
 \end{gathered}                                                   \tag{1}
\]
Indeed \(G\le.454,\ L\ge1.078,\ J\le.36\), so these
bounds follow as in §§1–2 of the bridge test.

Continue while
\[
 \begin{gathered}
 -1.1\le R\le-.8,\quad |l|\le1/8,\quad
 .006\le p\le .15,\quad A\sqrt p\le2\cdot10^{-5}.
 \end{gathered}                                                   \tag{2}
\]
Here \(A\le.045p\). Thus (1) gives
\[
 |b|\le.094p,\quad |y-b|\le.051p,\quad
 |l|\le.095p+.18|u|.
\]
Using \(4|u|=2z+T-4Rp,\ 2z\le hp^2+b^2\) and
\(T\le1.3(l^2+u^2)\) now gives
\[
 |u|\le1.22p,\quad |l|\le.315p,\quad |F|\le.35p.
\]
In the oscillator matrix \(\mathcal E\) of the bridge test
the row for \(g_0\) has norm at most \(.125p\) by the bound
\(.136\cdot1.32|l|+.14\cdot.915(kp+|b|)\).
Consequently \(\|\mathcal E\|\le.42p\).

Use the time-dependent norm
\[
 N_R(x,y)^2=x^2+y^2+(R/\rho)xy .
\]
Its condition number is at most 1.25. For every nonzero
solution \(v\) of the homogeneous angular equation with the
coefficients evaluated on the given shot,
\[
 \left| (\log N_R(v))'+R/2\right|
           \le .125|R'|+1.25\cdot.42p=:D.                     \tag{3}
\]
This follows by differentiation, since \(|R|/(2\rho)<.211\).
Because \(p'/p\le R\) and
\(\int |R'|\le.3+2\int|F|\), we have
\[
 A\sqrt p\le 1.25 A_i\sqrt{p_i}\exp\!\left(\int_i^t D\right)
      <2\cdot10^{-5}.
\]
For the integral of \(|R'|\), differentiate \(|R+1|\).
The term \(1-R^2\) points away from \(-1\), so its absolute
value is bounded by that derivative plus \(|F|\) almost
everywhere. Also \(\int p\le .15/.8\).

### The lower exit

Apply [the radial bound](MID_RADIAL.md#1-a-bound-on-the-logarithmic-rate-of-approach-in-volume)
at its first allowed parameter \(A=b/2\) in that note.
To distinguish notation write \(b_* = 3m/(2-m)\),
\(V=-hu,\ y_* = -(hu+2\log(L/L_0))/6\).
The bound after rescaling reads
\[
 R-b_*hp/4-b_*(hp+2kb)/12
      >-\exp\!\big(b_*(V/2+y_*)/2\big).
\]
Here \(b_*<1,\ V<.044,\ |y_*|<.015\), so \(R>-1.1\).

### The upper exit

If \(R=-.8\) in (2), continue from there until \(R=.08\)
while \(p\le.16,\ |l|\le1/8,\ A\le.07\sqrt p\).
By (1), \(|F|\le.084\), hence \(R'>.91-R^2\).
The time to the target is at most
\(.2/.27+.2/.55+.48/.75<1.75\), splitting at \(-.6,-.4\).
Since growth of \(p\) is possible only for \(R>0\),
we have \(p\le.15\exp(.08^2/.90)<.16\).
Now \(|b|\le.035\) and (1) gives
\(|l|\le1.01 A+.051p+.18|u|<1/8\).
The oscillator satisfies \(\|\mathcal E\|\le.10\)
by the same row estimate as above, with the factor 1.32
reduced to 1.21 for \(|R|\le.8\). We also have \(z/p\le.018\).
Thus
\[
 (\log(A/\sqrt p))'\le 1.32,\qquad
 A/\sqrt p\le(2\cdot10^{-5}/.006)e^{1.32\cdot1.75}<.07 .
\]
This proves continuation. At the target, however,
\[
 4Rp=2z+T+4u\le .036 p+2.6(1.01A+.051p)^2<.32p ,
\]
since \(1.3(1+2\cdot.18^2)u^2+4u\le0\).
This contradiction rules out the upper exit.

Therefore (2) persists until \(p=.006\), reached in finite time by
\(p'/p\le-.8\). At this cut all the state hypotheses of
[the bridge test](D_BRIDGE.md) hold.

## 2. The tangent cone

Orient the field so \(Y_i>0\). Continue with
\[
 Y>0,\qquad |P|\le3pY,\quad
 S=\frac{N_R(\delta\alpha)}{Y N_R(\alpha)}\le
    \begin{cases}10,&p\ge.04,\\7,&p<.04.\end{cases}
\]
Initially \(S\le6.25\), except under the relaxed hypothesis
when \(p_i\ge.10\), which gives \(S\le10\).
The cone gives \(\Delta\le.40pY\) in both cases since
\(A/p\le.0025\) for \(p\ge.04\). The following estimates hold
on this cone.
\[
 \begin{aligned}
 |\delta l|&\le1.46pY,& |\delta u|&\le4.69pY,\\
 |\delta F|&\le1.4pY,&|\delta z|&\le.51p^2 Y,&
                    \|\delta\mathcal E\|&\le1.8pY.             \tag{4}
 \end{aligned}
\]
Indeed (B7) and the formula for \(z\) give
\[
 \begin{aligned}
 |\delta b|&\le.526pY+.06p|\delta l|,\quad
 |\delta(y-b)|\le.152pY+.06p|\delta l|,\\
 |\delta z|&\le.50p^2Y+.013p^2|\delta l|.
 \end{aligned}
\]
Use \(|T_u|\le1.54p,\ |T_l|\le1.24p\) from (B4).
Differentiate \(X_a\) and \(4Rp-2z=4u+T\) to get
\[
 .991|\delta l|\le.60pY+.18|\delta u|,\qquad
 |\delta u|\le4.61pY+.051|\delta l|.
\]
Absorb and substitute. For the variation of the matrix take
the row bounds from §5 of the bridge test with 1.32 and
1.1 in place of 1.31 and 1.01, and \(.125p\) for the
\(g_0\) row.

By (4), \(Y'/Y\ge1.6-1.4p\). The boundary at
\(|P|=3pY\) points strictly inward by
\[
 (|P|/(pY))'\le 1+.51p+3(z/p-1.6+1.4p)<0 .
\]
In the equation for \(\delta\alpha\) the extra source has norm
at most \((1+1.8p)AY\). Thus (3) and
\(|R'|\le.36+.35p\) give
\[
 S'\le -(1.6-1.4p-2D)S+1.25(1+1.8p)
     \le -(1.51-2.54p)S+1.25(1+1.8p).
\]
This upper derivative estimate preserves each of the two upper
limits while applicable. When starting with \(S>7\), one has
\(p_i\ge.10\) and \(S'\le-1.12S+1.6\). As
\(-p'/p\le1.12\), the time to \(p=.04\) is at least .8,
so \(S\le1.6/1.12+(10-1.6/1.12)e^{-1.12\cdot.8}<7\)
there. This proves continuation across \(p=.04\).
The same differential inequality preserves the smaller bound
\(S\le1.6\) if initially true. Otherwise
\(p_i\ge.04\). Since \(-p'/p\le1.12\), the final part
from \(p=.04\) to \(p=.006\) lasts at least 1.68.
On this part \(S'\le-1.4S+1.34\), hence at its end
\(S\le1.34/1.4+(7-1.34/1.4)\exp(-1.4\cdot1.68)<1.6\).
It follows that \(\Delta\le2AY\) at \(p=.006\).
The bridge test proves the theorem.

## 3. An exclusion in ordinary axis data

In unit inward volume coordinate \(x\), set
\[
  g=G(0),\quad v=G_x(0),\quad \lambda=G_{xx}(0),\quad
  a=3m-1,\quad g_D=1-2m.
\]
From here on \(a\) denotes this constant. We use the notation of
[the polar proof](POLAR_STABLE.md) for the axis variables.

**Axis theorem.** A nonconstant regular stable shot in any of
the following boxes has nonzero stable derivative at fixed
\(m,c\), where \(c\) is the
[reciprocal projection](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
In particular neither simultaneous Jacobi vanishing nor a
nonzero \(J\)-discriminant contribution is possible there.

| Range | \(\lvert g-g_D\rvert\) at most | \(\lvert\lambda\rvert\) at most |
|---|---:|---:|
| \(.42\le m\le.45\) | \(10^{-6}\) | \(2.5\cdot 10^{-7}\) |
| \(\lvert m-7/16\rvert\le 2^{-14}\) | \(1.5\cdot10^{-6}\) | \(4\cdot 10^{-7}\) |
| \(\lvert m-4/9\rvert\le 2^{-14}\) | \(1.5\cdot10^{-6}\) | \(4\cdot 10^{-7}\) |

This is a local result at the double end. It says nothing on
its own about the rest of the axis plane.

### Input coordinates and the fixed-c derivative

Write \(d=g-g_D,\ P_0=v+2g(1-g)\) and
\[
 \begin{aligned}
 F(g,v,\lambda)&=2gP_0[\lambda+2(1-g)(P_0-g)]=K,\\
 N&=F_g-3a F_v,\qquad
 \mu=(v-a^2+3ad)/a^2 .
 \end{aligned}
\]
The checker solves the positive quadratic root for \(P_0\).
It verifies \(N,F_v>0\) and
\[
 .098<g<.162,\quad .296<P_0<.342,\quad
 a^2F_v/N\le.15,\qquad 2gP_0/(a^2 F_v)<10 .
\]
Since \(\mu\) vanishes at \(d=\lambda=0\), it is enclosed by
the interval expression
\[
        -(Nd+2gP_0\lambda)/(a^2 F_v)
\]
by integrating the partial derivatives on the straight segment
in \((d,\lambda)\). Normalize the desired variation by
\(\delta\mu=1\).

To check that this normalization works, use
\(U=\log(g^2P_0),\ h_i=-\frac12\log P_0\),
\(L_*=U_A-U>1\) and differentiate in \(U\) at fixed \(c\)
as in [§1 of the polar proof](POLAR_STABLE.md#1-a-direction-in-the-axis-plane).
Here \(U_A=\log(m^3 L_0)\), so the lower bound on \(L_*\)
follows from the displayed bounds on \(g,P_0\). On the
\(h_i\) interval of radius \(10^{-5}\) at fixed \(U\),
\(.09<g<.17,\ .29<P_0<.35\) and
\(0<B=K/(2gP_0)<.5\) by the jet formula and the
factor \(e^{\delta h_i}\). Consequently
\[
 \begin{gathered}
 1<\lambda_h=B+2g(P_0-g)+2(1-g)(2P_0+g)<2.3,\\
 |\lambda_{Uh}|\le.6,\qquad |\lambda_{hh}|\le5 .
 \end{gathered}
\]
For the latter two differentiate
\(\lambda_U=-B/2+g(P_0+1-2g)\) and the expression for
\(\lambda_h\), using \(g_h=g,\ P_{0,h}=-2P_0\).

It follows that \(|h_i-h_{\rm aff}|\le|\lambda|\), hence
\(|c|\le |\lambda|\). Write a subscript \(c\) for the derivative
in \(U\) at fixed \(c\). From the polar proof
\(|h'_{\rm aff}|\le1/4\), and
\((h_i)_c=h'_{\rm aff}+c\). Thus \(g_c\ge g/5\) and,
subtracting the identically zero derivative on the affine graph,
\(|\lambda_c|\le(.6+5/4+2.3)|\lambda|\).
Hence
\[
 \mu_c=-\frac{N g_c+2gP_0\lambda_c}{a^2F_v}<-.12,
 \qquad |\delta\lambda|=|\lambda_c/\mu_c|\le60|\lambda|.
\]
The code admits all variations with this bound and
\(\delta\mu=1\), using
\(\delta g=-(a^2 F_v+2gP_0\delta\lambda)/N\).
It verifies \(|\mu|\le.00015,\ |\delta g|\le.15\).

### Recenter on the exact double end

Use \(w=ax,\ z=1-w,\ D=aQ,\ D_w=Q_x\), and here denote the
two normalized angular variables by
\[
 Y=G_{xx}/\lambda,\qquad W=G_{xxx}/(G\lambda).
\]
A nonconstant regular stable shot cannot have \(\lambda=0\)
by the affine argument in [the bridge test](D_BRIDGE.md).
The equations for the normalized variables have continuous
coefficients in \(\lambda\) even at zero at any positive cut
with \(G,Q>0\). Define \(H_0=Y\) and
\(H_j(w)=\int_0^w H_{j-1}\) for \(1\le j\le4\).
The [mode equations](POLAR_STABLE.md#2-absolute-estimates-in-volume-coordinate)
then give the exact formulas
\[
 \begin{aligned}
 G &=m-az+d(1-3w)+a\mu w+\lambda H_2/a^2,\\
 G_x &=a^2(1+\mu)-3ad+\lambda H_1/a,\\
 D &=w(z^2+3dwz/a+\mu w^2)+6\lambda H_4/a^3,\\
 D_w&=z(3z-2)+3dw(2-3w)/a+3\mu w^2+6\lambda H_3/a^3,\\
 Y_w&=GW/a,\qquad W_w=(-10Y-3D_w W)/D .
 \end{aligned}                                                  \tag{5}
\]
Thus the departure of the radial polynomial from the double
end is stored separately. In particular there is no need to
resolve \(G_{xx}\) by subtracting nearly equal data.

At \(w=0\), \((Y,W)=(1,-10/3)\) with zero variation. Up to
\(w=1/128\), continue while
\[
 .97\le Y\le1,\quad -3.56\le W\le -3.06,\quad
 |\delta Y|\le.03,\quad |\delta W|\le.5 .
\]
Then \(0\le H_j\le w^j/j!\) and
\(|\delta H_j|\le.03 w^j/j!\). By (5)
\[
 0<G<.17,\quad |\delta G|<.16,\quad
 .98w\le D\le1.001w,\quad |\delta D|\le .02D.
\]
The identity
\[
 W=-10D^{-3}\int_0^w D^2 Y
\]
bounds \(-W\) strictly between 3.08 and 3.55. Its derivative
bounds \(|\delta W|\) by \(3.55(.03+5\cdot.02)<.5\).
Integrating \(Y_w\) gives \(.98<Y\le1\) and
\(|\delta Y|<.02\). This proves the initial enclosure.

### Interval propagation and replay

The [C++ checker](d_bridge_axis.cpp) continues (5) to
\(w=507/512\). Each step uses a floating basis on the pair
\((Y,W)\) and propagates its derivative in the same basis.
The four integrals are enclosed directly. The following are
the details of the interval argument.

* Fix a proposed tube for the four integrals and their variations
  on a step of size \(s\). Evaluate (5) on this tube and the whole
  \(w\) interval, checking positivity of \(G,D\). For a chosen
  positive scale \(e\) use the mode \((Y,eW)\). Its equation
  matrix times \(s\) is
  \[
      M=s\begin{pmatrix}0&G/(ae)\\-10e/D&-3D_w/D\end{pmatrix}.
  \]
  Write \(L,L_1\) for upper bounds on the maximum row sums in
  absolute value of \(M,\delta M\). The checker verifies
  \(L<.05\).
* If the initial scaled mode and its variation have maximum
  norms bounded by \(n,n_1\), the sup norms on the step are
  bounded by \(y=n/(1-L),\ y_1=(n_1+L_1 y)/(1-L)\).
  This follows by integrating each system up to any time in
  the tube. Integrating the first row gives an enclosure for
  \(Y,\delta Y\) on the step. Integrate these successively
  to bound the four integrals at the endpoint and throughout,
  checking strict inclusion in the proposed tube. This justifies
  the tube by continuation.
* For the scaled mode use the iterated integral series of its
  linear equation along the shot. Its transfer belongs to the
  interval matrix \(I+M+M^2/2\) enlarged in each entry by
  \(L^3/5\). For its derivative use the differentiated formula
  with enlargement \(L^2 L_1\). Indeed the two tails from order
  three have terms bounded by \(L^j/j!\) and
  \(L^{j-1}L_1/(j-1)!\), respectively. All products use
  interval arithmetic, enclosing distinct evaluation times.
  Undo the scale and denote the transfer by \(T\). For the
  previous basis \(B\) and the newly chosen basis \(B_1\),
  use the interval map \(B_1^{-1}TB\) on the stored coordinates.
  Both bases and \(e\) are held fixed in the differentiation.
  Their selection is arbitrary, with the inverse computed by the
  interval determinant formula.
* The final variables are obtained using the identities in
  [§3 of the polar proof](POLAR_STABLE.md#3-start-the-relative-estimate).
  In the following formulas \(H\) is the logarithmic time
  derivative of \(G\), distinct from the integrals \(H_j\).
  \[
   \begin{aligned}
    R&=D_w/(2\sqrt D),\quad H=\sqrt D G_x/(aG),\quad
    B_0=DY/(a^2G),\\
    C&=(4R-H)B_0+D^{3/2}W/a^3,\quad D_0=L_0+2,\\
    L&=2-2G+a(\lambda B_0+2RH-H^2),\qquad
    p=((L+2)H+a\lambda C)/(hL),\\
    \alpha/\lambda&=(3B_0-2kR y,\sigma y),\quad
      y=6k C/D_0 .
   \end{aligned}
  \]
  In particular the expression for \(p\) follows from
  \(kb=hp-3H\) and (B7). For the last line the checker
  multiplies the coefficient matrix on \((Y,W)\) into
  the final basis before evaluating. It includes the relative
  variation \(\delta\lambda/\lambda\) in the bound on
  \(\delta\alpha/\lambda\). For \(|u|\) it uses \(u\le0\) and
  \(G^3L/(m^3L_0)>1-a/8+a^2/128\ge e^{-a/8}\).
  The other checks are exactly the inequalities of the early cut
  theorem. Differentiation at fixed \(w\) is valid here. It
  differs from variation at fixed time by a multiple of the
  vector field at the cut, tangent to the stable manifold.

The verification assumes IEEE binary64 with round-to-nearest,
correctly rounded basic operations and square root, and no
reassociation or contraction. For each interval operation the
two candidate extrema are padded on both sides by
\(2^{-50}\) times the larger absolute value plus \(10^{-100}\).
This covers rounding of the operation and the outward adjustment,
including subnormals. The time grid is exactly dyadic. The inputs
are rounded out with slack and the decimal comparison thresholds
use slack as well. The only use of the unverified accuracy of
\(\operatorname{hypot}\) in propagation is to choose a basis.

Replay from this directory with assertions enabled.

```sh
python3 -B d_bridge.py
python3 -B d_bridge_transfer.py
c++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off d_bridge_axis.cpp -o /tmp/d_bridge_axis
/tmp/d_bridge_axis
```

The first box uses 128 angular intervals with 12 subintervals
of the enclosed \(\mu\) range in each. Each enlarged box uses
20 subintervals of \(\mu\). All 1,576 cells pass. Together
with the early cut theorem this proves the stated exclusion.
