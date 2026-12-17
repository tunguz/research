# A quadratic lower bound for the distance from affine data

Use the nonconstant regular stable shots with unit inward slope and ordered
axes of [the projected discriminant](D_TURNS.md). Write
\[
 \begin{aligned}
 a&=3m-1,\quad 1/3<m<1/2,\quad K=k(m),\quad
 k(y)=8y^3(1-y)^2(1-2y),\\
 g&=G(0),\quad v=G_x(0),\quad \lambda=G_{xx}(0),\quad
 P_i=v+2g(1-g),\\
 V&=\log\frac{2m^3(1-m)}{g^2P_i},\qquad c=\frac{\log(\widehat g/g)}{V}.
 \end{aligned}
\]
Here \(a\) is \(z\) in the [interior theorem](DEEP_FLOW.md).
The reference \(\widehat g\) is the affine jet at the same \(K\) and
volume.

**Computer-assisted theorem.** At every stationary point of the limiting
projection to \(c\), accessible or otherwise,
\[
 \boxed{\quad |c|V>10^{-6}a^2,\qquad
 |\lambda|>2\cdot10^{-6}a^2\ \text{if }g\le3/5,\qquad
 |\lambda|>2\cdot10^{-6}a^2\sqrt K\ \text{in all cases}.\quad}       \tag{1}
\]
Consequently at every fixed \(K\), for each prescribed signed
\[
                   0<|c|\le \frac{a^2}{2\,000\,000\log(80/K)}
\]
there is one simple stable shot in the whole plane, on the arc
approaching the double end. The [tapered strip](TAPERED_STRIP.md)
makes \(a>(2401/16384)^2\) necessary. Thus the uniform lower
bound on \(|c|V\) exceeds \(4.61\cdot10^{-10}\). The improvement
over [the preceding cubic bound](SCALED_MODE.md) is a factor \(3/a\)
at each remaining angle.

This calculation is outside Lean. It treats small directions.
It does not give a count at intermediate directions or settle
general connectivity.

## 1. Localizing the initial slope

By the two earlier exclusions it suffices to take
\(a>(2401/16384)^2>.0214,\ V>6a\).
Start with \(g\le3/5,\ |\lambda|\le\epsilon=2\cdot10^{-5}a^2\).
The jet equation is
\[
       \mathcal F(g,v,\lambda)=2gP_i[\lambda+2(1-g)(P_i-g)]=K.
\]
Use the [jet bound](TRIJET.md) \(P_i<11/4\) and the initial
[volume derivative](SMALL_DIRECTION.md#1-a-small-mode-controls-the-initial-slope)
to get \(v\ge-\epsilon\). Write \(f(y)=2y^3(1-y)\).
As in [the reference minimum argument](SCALED_MODE.md#1-the-reference-minimum),
\[
       k(g)\le K+30\epsilon,\qquad
       f(g)<f(m)(1-a)+\epsilon.
\]
Indeed \(\mathcal F_v(g,v,0)\ge0\) for nonnegative \(v\), with
absolute value below 10 on \([-\epsilon,0]\).
Use \(f(m)\ge4/81\), \(f'<2\) up to \(3/5\), and
\(-k'(y)=C(y)(3y-1)\) where \(C=8y^2(1-y)(3-4y)\).
If \(g\ge1/3\), then \(m-g>.02a\), and integrating \(C\ge4/9\)
gives \(k(g)-K\ge (4/9)(1-.94^2)a^2/6>30\epsilon\).
Thus \(g<1/3\). Put \(r=(1-3g)/2,\ s=(1-g)/2\). If \(r\le a/3\)
then \(C\le80/81\) below \(1/3\) gives
\(k(g)-K\ge4a^2/(9\cdot81\cdot6)>30\epsilon\).
Hence \(r>a/3\).

**Near \(g=0\).** The case \(g<.001,\ v<.01\) needs a stronger
estimate here. Set \(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\).
The affine exclusion gives \(\lambda\ne0\).
While \(G\le.1\), form \(E=Y^2+.1 Q W^2/10\). Using
\(Y_x=GW,\ QW_x=-10Y-3Q_xW\) gives
\[
 (\log E)_x\le \frac{1}{\sqrt Q}+5\frac{(Q_x)_-}Q .
\]
The cross term uses \(|G-.1|\le.1\).
As in the [initial estimate](ALL_MODE.md#3-locating-a-stable-shot-with-small-mode)
one has \(Q\ge x(1-x),\ Q_x\ge1-2x\).
Thus through \(x=.95\), \(\log E\le\pi+5\log(.25/.0475)<12\),
so \(|Y|<500\) and \(|G_{xx}|<.0025\). This keeps
\(G<.001+.01x+.0025x^2/2<.1\), closing the estimate.
Integrating \(Q_{xx}=6G-2\) at \(x=.95\) gives
\(Q<.068,\ Q_x<-.82\), contradicting \(Q_x\ge-\sqrt{8Q}\).

**Two passes.** In the reference coordinates
\(\xi=v/r^2-1,\ \kappa=\lambda/r^3\), use equations (2) of
[the preceding proof](SCALED_MODE.md) with \(w=rx\).
For the pressure test use the [full-range bound](research/detached/general/accelerate_guards.md#1-a-pressure-bound-throughout-the-angular-range).
The [first checker](quadratic_mode.cpp) excludes the following
closed regions subject to the necessary axis tests above.

| \(r\) | Bound on \(|\lambda|/r^2\) | Range of \(\xi\) |
|---|---|---|
| \([2^{-8},1/2]\) | .00019 | \([-1.001,-2^{-7}]\cup[2^{-7},2^{21}]\) |
| \([2^{-6},1/2]\) | .00000215 | \(11/262144\le|\xi|\le2^{-7}\) |

In each box the limit on \(|\kappa|\) is obtained by dividing
the tabulated bound by \(r\), using the upper endpoint of that
interval quotient. Use the same [cut tests](SCALED_MODE.md#tests-in-the-first-checker)
as before. In the negative \(\xi\) test, for \(|\xi|\le1/16\)
the bound on \((a/r)^2\) is \(1+19|\xi|+5|\kappa|r\),
by the same proof as (3) there before setting \(r\le1/2\).
The positive \(\xi\) test checks \(r|\kappa|\le4\xi/3\) in every box.

The first row applies since \(r>a/3>2^{-8}\) and
\(\epsilon/r^2<.00018\). Therefore \(|\xi|<2^{-7}\).
For this smaller range put \(\Delta=|(a/r)^2-1|\).
Using \(\mathcal F(g,r^2,0)=k(s)\), the difference at \(\lambda=0\)
is
\[
 4g(1-g)\left(\frac{1+g^2}{2}+\xi r^2\right)\xi r^2 .
\]
Its coefficient of \(\xi r^2\) is below both \(.5\) and \(2.24g\),
and \(2gP_i<.9g\). Integrate \(C\ge4/9\) between \(s\) and \(m\).
This yields
\[
 \Delta\le\min\left\{
  7|\xi|+5|\kappa|r,\quad
  13.5g(2.24|\xi|+.9|\kappa|r)\right\}.                       \tag{2}
\]
Now assume \(|\lambda|\le2\cdot10^{-6}a^2\). By the first row
and (2), \(\Delta<.056\), so \(r>2^{-6}\) and
\(|\lambda|/r^2<.00000215\). The second row applies, giving
\(\Delta<.000305\). Define
\[
 b=\frac23(1-r/a),\qquad \mu=(r/a)^2\xi+2.25b^2 .
\]
Then
\[
 |b|<\min(.000104,.0004509(1-2m)),\qquad |\mu|<.00004209 .       \tag{3}
\]
Indeed \(|b|\le.334\Delta\). Apply the second bound of (2) and
use \(g=1-2m+ab\) to get the bound that shrinks near \(m=1/2\).

## 2. Following the damped mode

Both checkers use the positive integral updates and oscillator
of [the scaled proof](SCALED_MODE.md#2-two-successive-exclusions).
The scale \(l\) is \(r\) in the first and \(a\) in the second.
Write \(D=lQ,\ w=lx,\ Z=\sqrt{DG/(10l)}W,\ S=(Y,Z)\).
The system reads
\[
 S_w=(\omega Z,-\omega Y+\sigma Z),\quad
 \omega=\sqrt{10G/(lD)},\quad \sigma=(G_x/(lG)-5D_w/D)/2 .
\]
To exploit the damping near \(w=0\), we now allow **negative**
shears \(t\) as well as positive ones. With
\(E_t=Y^2+Z^2-2tYZ\), \(|t|<1\),
\[
 E_t'-\sigma E_t=(2t\omega-\sigma)(Y^2-Z^2),\qquad
 (\log E_t)'\le J_t=\sigma+|\sigma-2t\omega|/\sqrt{1-t^2}.
\]
Each shear is chosen from the interval midpoints and held fixed
through the step. The midpoint choices only affect cost. For a change
from \(t\) to \(u\) the multiplier on the energy is at most
\[
             C=\max\{(1+u)/(1+t),(1-u)/(1-t)\}.
\]
On a step of size \(h\) take \(q\ge h\sup J_u,\ |q|\le.101\).
If the old energy bound was \(E\), the endpoint bound is
\(E_1=CE(1+q+9q^2/16)\) by Taylor's formula.
The **whole-step** bound uses \(CE\max(1,1+q+9q^2/16)\) instead.
For either bound, divide by \(1-|u|\) before taking the square root
to bound the components. This distinction permits contraction from
one endpoint to the next while keeping the continuity check valid.

For the variation use \(\sqrt{E_t(\delta S)}\le T\sqrt E\).
The update in the second checker is
\[
 T_1=T+h\sqrt{\frac{1+|u|}{1-|u|}}
                     \big(\sup|\delta\omega|+\sup|\delta\sigma|\big).
\]
This follows by applying the integrating factor with rate
\(-q/(2h)\) to both norms as in
[the earlier variation estimate](SCALED_MODE.md#one-envelope-for-the-state-and-variation).
The derivation allows \(q<0\). Use \(T_1\) with the whole-step
bound to validate the integrals before accepting a step.
The first checker starts at the ordinary axis with the same direct
first-step test as before.

## 3. A larger cone for an earlier test

Take the canonical coordinates and notation of
[the decreasing radial allowance](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance).
In particular \(d=\sqrt a,\ M=-U,\ H=\sqrt{\Omega^2-aR^2/4}\),
\(B=Z+dRE/2,\ X=U+.75aE^2,\ Y=p+1.5dEB\),
\(D_1=\delta Y+L\delta X\). Here \(E,Y,Z\) denote the canonical
quantities of that proof. The following test suffices.
\[
 \begin{gathered}
 M\le.06,\quad p\le.081,\quad |E|\le5/16,\quad R\le1.05,\\
 D_1\ne0,\quad |\delta X|\le.8|D_1|,\qquad
 |Y\delta R|\le A_*|D_1|,\quad A_*=1.21-.45(\sqrt M+1+R),\\
 M\big(H^2(\delta E)^2+(\delta B)^2\big)\le .54^2D_1^2 .
 \end{gathered}                                                   \tag{4}
\]
We give the changed constants and the new comparisons for the proof.

The state check generated by [the driver](verify_quadratic_mode.py)
uses \(0\le d\le.71,\ 0\le M\le.1,\ |E|\le5/16\).
It proves \(F<1.1,\ A>.20,\ b_0>.28,\ |b_1|<.89,\ b_2>2.2\Omega^2\),
\(\Omega^2>1.98,\ .75d/\Omega<.38\). Thus
\[
 D_{\rm can}=-2M+M^2(b_0+b_1E)+b_2 E^2\ge-2M+2.2\Omega^2 E^2 .
\]
As \(R'=F-R^2,\ M'=-p,\ p'\le Rp\), the state persists with
\(R\le1.05,\ M\le.06,\ p\le.081+1.05(.06)\) up to a first angular
exit. Such an exit is impossible since at \(|E|=5/16\) we would have
\[
 D_{\rm can}\ge-.12+2.2(1.98)(5/16)^2>2.1(.081+1.05(.06))\ge2Rp .
\]
The [global comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
gives \(R>-1\).

Use the barriers
\[
            -.12\le \frac{Y-Mf+.75aLE^2}{aM}\le.73 .
\]
The endpoints straddle the late-time range since \(1/\Omega^2<.73\).
At either contact or between the barriers the squared angular radius
\((\Omega^2E^2+Z^2)/M\) is at most
\[
     \frac{2+2.1(1+.505(.73))}{2.2-2.1(.38)} < 1.875^2
\]
by the previous energy substitution. The checker verifies both
contact signs and all [variational faces](ALL_CONE.md#2-the-cone)
with the new constants in (4), including the two derivative terms
from the radial allowance with coefficient .45 in place of .4.
It gives \(D_1'/D_1>.005\) throughout the cone. This excludes
a tangent to the stable set by exponential growth, proving (4).
The upper barrier alone is also a necessary condition under
the state hypotheses of (4).

## 4. Reaching the cone

The [second checker](quadratic_cut.cpp) now uses \(w=ax,\ D=aQ\)
and the [double-end coordinates](SCALED_MODE.md#3-the-varying-oscillator-at-the-double-end)
with (3) and \(|\lambda|\le2\cdot10^{-6}a^2\).
We include details of the changed bounds in the transfer.

**Normalization.** Take a subscript \(c\) for the derivative in
\(\log(g^2P_i)\) at fixed \(c,K\), and put
\(N=\mathcal F_g-3a\mathcal F_v\). For the boxes reaching
the cut, the checker encloses \(N>.32a,\ 1\le\mathcal F_v/g\le2.5\).
The axis ranges \(g<.334,\ .249<P_i<.447,\ |\lambda|\le5\cdot10^{-7}\)
follow from §1. Hence the segment and derivative estimates in
[the normalized variation](SCALED_MODE.md#variation-at-fixed-c)
apply without change, giving
\[
 |\lambda_c|\le(2.5+.68/a)|\lambda|,\qquad g_c>.32g .
\]
In fact \(V>6a\) suffices for the earlier \(V>5a\) hypothesis.
The changed margin is
\[
 .32^2-2\cdot10^{-6}(2.5/2+.68)>.04(2.5).
\]
Consequently \(v_c+3ag_c=-(N g_c+2gP_i\lambda_c)/\mathcal F_v<-.04a\).
Normalize by \(\delta v+3a\delta g=a^2\), so \(\delta\mu=1\).
Then \(|\delta\lambda|\le100|\lambda|\), and the checker
verifies \(0\le-\delta b\le\min(2,8g)\) using
\[
 \delta b=-g\frac{a^2(\mathcal F_v/g)+2P_i\delta\lambda}{aN}.
\]
The divisor \(\lambda\) in the normalized oscillator is held fixed
at the base shot. The variation includes the variation of the initial
amplitude. The same bootstrap to \(w_0=2^{-16}\) as in
[the earlier transfer](SCALED_MODE.md#one-envelope-for-the-state-and-variation)
still gives \(E=2,\ T=200\) in §2. Indeed on (3) the coefficient
\(1-3b+\mu\) stays in \([.9996,1.0004]\) and
\(|\lambda|/a^3<.000094\). On \([0,w_0]\) the bounds
\(|Y|\le1.2,\ |\delta Y|\le160\) give
\(|H_j|\le1.2w^j/j!,\ |\delta H_j|\le160w^j/j!\) for their
successive integrals. Substitution in (5) of that proof gives
\(.999w\le D\le1.001w,\ |\delta D|\le D,\ G\ge g+.99aw,\
|\delta G|\le4g+8aw\), as required.

**Lower bound on the moving denominator.** On a step with
\(D_w<0,\ G>0\), take \(B_*=3m/(2-m),\ L_{\rm ph}=P/G\).
The [physical radial inequality](SMALL_MODE.md#3-contradictions-on-a-finite-segment)
requires
\[
 \begin{aligned}
 u&=1+\frac{3-B_*}{4}\frac{G-m}{m}
       +\frac{1-B_*}{4}\frac{L_{\rm ph}-2(1-m)}{2(1-m)}
       +\frac{B_*}2\frac{\sqrt D G_x}{aG},\\
 &D_w/(2\sqrt D)+u>0 .
 \end{aligned}
\]
Thus for any positive upper bound \(u_+\) one has
\(D>D_w^2/(4u_+^2)\). Obtain \(u_+\) by using
\(0\le D\le\sup D\), the positive part of the upper bound on \(G_x\)
in the last term and
\[
 L_{\rm ph}-2(1-m)=-2(G-m)+
     \left[D_w G_x+(D/a)(\lambda Y-G_x^2/G)\right]/G .
\]
Intersect the interval for \(D\) with this lower bound before
estimating \(\omega,\sigma\) and their variations. This uses the
inequality only on the base stable shot. No derivative of the
inequality is used. A provisional empty interval forces a smaller
step. An exclusion can be made at an already validated endpoint
by the same comparison. The state tests used for such early
exclusions are independent of the axis derivative bounds.

**Cut and subdivision.** Cover \(m\in[44628,65536]/131072\)
with adjacent dyadic intervals as in the loop in the second checker.
For an interval with left index \(j\), subdivide
\(\mu\in[-.0000421,.0000421]\) in the indicated number of equal
parts with outward enclosure. The cut is \(w=1-n/65536\).

| Left index \(j\) | \(\mu\) parts | \(n\) |
|---|---:|---:|
| \(j<52429\) | 4 | 486 |
| \(52429\le j<61604\) | 4 | 550 |
| \(61604\le j\) | 8 | 590 |

Use the full \(b\) enclosure in (3) and
\(|\lambda|/a^3\le.000002001/\inf a\) on each box.
At the cut, independently split the interval of \(D\) after
applying its radial lower bound. Each piece retains the **entire**
interval for \(\delta D\). Consecutive pieces share the same stored
endpoint. A failed test can shorten the proposed piece, never
skip it. This resolves the dependence on \(D\) in the conversion
between the two time variables.

Use [the canonical conversion and differentiated energy](SCALED_MODE.md#two-evaluations-of-the-radial-face)
with the constants (4). In addition to the earlier radial tests,
intersect the lower bound for \(D_1\) with the sum of the lower
bounds on \(Y\delta R\) and \(D_1-Y\delta R\) from equation (7)
there. Exclude any slice failing the global radial bound or violating
the upper barrier in §3 under its state guards. All remaining slices
pass (4). The time shift at the cut adds a vector tangent to the
stable set and therefore does not affect the conclusion.

## 5. Returning to the signed direction

For \(g>3/5\) the [jet argument](ALL_MODE.md#4-consequences-and-replay)
gives \(K<48\lambda^2\). This completes the global mode estimate.

If \(\ell=|c|V\le10^{-6}a^2\), the constant-volume segment to the
affine jet has \(g<.6,\ P_i<2.751\) throughout, using
\(\widehat g\le m,\ P_i<11/4\) at the given shot and
the exponential scalings of \(g,P_i\) in \(h=-\tfrac12\log P_i\).
Since \(\lambda_h-\lambda=(6-4g)P_i-2g^2\), the right side has
magnitude below 18. Starting from \(\lambda=0\) at the affine jet,
\(|\lambda|\le18e^\ell\ell<2\cdot10^{-5}a^2\).
The first row in §1 now gives \(P_i=(1+g)^2/4+\xi r^2\) at
the given shot, with \(|\xi r^2|\le1/512\).
Along the same segment \(P_i\) and \(g\) each change by less than
\(10^{-6}\), so \(|P_i-(1+g)^2/4|<.002\). The polynomial
\[
   (6-4g)(1+g)^2/4-2g^2=1.5+2g-2.5g^2-g^3
\]
is positive and at most \(1.9\) on this segment. Consequently
\(|\lambda|\le1.912 e^\ell\ell<2\cdot10^{-6}a^2\).
This proves (1). The asserted count follows from
\(V<2\log(80/K)\) and [continuation on the full ray](SMALL_DIRECTION.md#4-counting-the-whole-direction).

## 6. Replay

From the problem directory, with Clang C++20 and assertions enabled, run

~~~sh
python3 -B verify_quadratic_mode.py
~~~

Use the binary64 assumptions of [the preceding replay](SCALED_MODE.md#5-replay).
The logarithm and exponential now allow arguments of magnitude
below .06. The odd series for \(\log(1+x)\) through degree seven
in \(y=x/(2+x)\) has tail at most \(2|y|^9/(9(1-y^2))<10^{-13}\).
The degree-eight exponential has tail below \(2(.06)^9/9!<10^{-14}\).
The driver checks rational margins and generates the cone test from
the earlier source with a digest guard. Reaching a subdivision
or precision limit without certification fails the calculation.

The first two localization rows passed with 2,032 and 1,002 cells.
Of 4,772 transfer boxes, 1,642 were excluded early. The remaining
terminal intervals gave 1,033 radial exclusions and 8,551 upper
barrier exclusions. The direct and differentiated radial tests
certified 42,405 and 9,477 slices respectively.
The cone replay passed 7,434,728 cells, with 3,717,396 leaves.

## Combining the independent bounds

The [six-z strip](SIX_STRIP.md) gives \(a>(169/1024)^2\) at any
remaining stationary point. Thus (1) implies
\(|c|V>10^{-6}(169/1024)^4>7.419\cdot10^{-10}\).
Using [the volume bound](VOLUME_CUT.md) \(t>2K^2\), the same
continuation argument gives one simple shot at each signed
\(0<|c|\le10^{-6}a^2/\log(1/(2K^2))\).
