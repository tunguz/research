# A scaled small-mode exclusion at every angular constant

Take the ordered, nonconstant regular stable half-lines in the
[projected discriminant](D_TURNS.md), in unit inward slope. Set
\[
 \begin{aligned}
 &1/3<m<1/2,\quad a=3m-1,\quad K=k(m),\qquad
 k(m)=8m^3(1-m)^2(1-2m),\\
 &g=G(0),\qquad v=G_x(0),\qquad \lambda=G_{xx}(0),\qquad
 P_i=v+2g(1-g),\\
 &V=\log(2m^3(1-m)/(g^2P_i)),\qquad
 c=\log(\widehat g/g)/V .
 \end{aligned}
\]
Here \(\widehat g\) is the affine jet at the same volume.

**Computer-assisted theorem.** A stationary point of the limiting
projection to \(c\) must satisfy
\[
 \boxed{\quad
 |c|V>\frac{a^3}{3\,000\,000},\qquad
 |\lambda|>10^{-6}a^3\ \text{if } g\le3/5,\qquad
 |\lambda|>10^{-6}a^3\sqrt K\ \text{in all cases}.
 \quad}                                                        \tag{1}
\]
At each fixed angular constant and each prescribed signed
\[
                    0<|c|\le \frac{a^3}{6\,000\,000\log(80/K)}
\]
there is exactly one regular stable shot in the whole plane. It is
simple and belongs to the arc from the double end \(D\). In particular
the lower bound for \(|c|V\) in (1) can be replaced by the uniform
\(1.5\cdot10^{-13}\), using \(a>.0077\) wherever the
[upper strip](ALL_CONE.md#7-a-larger-strip-with-no-projected-critical-points)
does not apply.

The [earlier proof](ALL_MODE.md) gave \(10^{-47}\) in place of
\(a^3/3\,000\,000\). Here we first center the axis coordinate at
a reference minimum determined by \(g\) alone. Near \(D\) we then
propagate the variation by an energy estimate and apply the earlier
all-angle cone. This result is outside Lean. It leaves the larger
modes of the limiting problem and the general finite-order
connectivity question open.

## 1. The reference minimum

We need only consider
\[
       m\ge11007/32768,\qquad V>5a
\]
by the upper strip and the [compact interior result](COMPACT_FLOW.md).
Suppose \(g\le3/5,\ |\lambda|\le\epsilon=10^{-5}a^3\).
Write
\[
 \mathcal F(g,v,\lambda)
   =2gP_i[\lambda+2(1-g)(P_i-g)]=K.
\]
The [jet inequalities](SMALL_DIRECTION.md#1-a-small-mode-controls-the-initial-slope)
and the [physical jet test](TRIJET.md) give
\(v\ge-\epsilon,\ P_i\le11/4\).
As in [the polynomial comparison](ALL_MODE.md#3-locating-a-stable-shot-with-small-mode),
\[
 k(g)\le K+30\epsilon,\qquad
 f(g)\le f(m)(1-a)+\epsilon,\qquad f(y)=2y^3(1-y).
\]
Indeed \(\mathcal F(g,0,0)=k(g)\) and
\(\mathcal F_v(g,v,0)=4g(1-g)(2P_i-g)\ge0\) for \(v\ge0\).
On \([-\epsilon,0]\) this derivative has magnitude below 10.
The second inequality uses \(g^2P_i<f(m)e^{-2a}\).

Put \(C(y)=8y^2(1-y)(3-4y)\), so \(-k'(y)=C(y)(3y-1)\).
If \(g\ge1/3\) then \(m-g>.02a\) by \(f'<2\) and \(f(m)\ge4/81\).
Since \(C\ge4/9\) between \(1/3\) and \(1/2\), this contradicts
\(k(g)-K\le30\epsilon\). Thus
\[
      r=(1-3g)/2>0,\qquad s=(1-g)/2=(1+r)/3 .
\]
In fact \(r>a/3\). Otherwise, by \(C\le80/81\) on \([0,1/3]\)
(the derivative there is nonnegative),
\[
 k(g)-K\ge\frac{(4/9)a^2-(80/81)(2r)^2}{6}
              \ge\frac{4a^2}{9\cdot81\cdot6}>30\epsilon .
\]

We can also discard \(g<.001,\ v<.01\). For the scalar mode
\(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\), the
[initial estimate](ALL_MODE.md#3-locating-a-stable-shot-with-small-mode)
gives \(|Y|<3\cdot10^4\) to \(x=.95\), independently of the value
of \(\lambda\ne0\). Hence \(|G_{xx}|<.038\) there. Integrating
\(Q_{xx}=6G-2\), the errors in \(Q,Q_x\) from replacing \(G\)
by \(g+vx\) are at most \(.038x^4/4,.038x^3\) respectively.
At \(x=.95\) this gives \(Q<.068,\ Q_x<-.82\), violating
\(Q_x\ge-\sqrt{8Q}\).

### Eliminating the angular parameter from the flow

Let
\[
        \xi=v/r^2-1,\qquad \kappa=\lambda/r^3,\qquad w=rx,
        \quad z=1-w,\qquad D=rQ .
\]
Use \(H_j\) for the \(j\)-fold integral of \(Y\) from zero
in \(w\). Then
\[
 \begin{aligned}
 G-s&=r(-z+\xi w+\kappa H_2),&
 G_x&=r^2(1+\xi+\kappa H_1),\\
 D&=w(z^2+\xi w^2)+6\kappa H_4,&
 D_w&=z(3z-2)+3\xi w^2+6\kappa H_3,\\
 Y_w&=GW/r,& DW_w&=-10Y-3D_wW .
 \end{aligned}                                                   \tag{2}
\]
These follow by integration from the [scalar equations](SMALL_MODE.md).
The coefficient of \(\xi\) in \(D\) is exactly \(w^3\).
All terms in (2) can be enclosed without a separate interval for \(m\).

For \(|\xi|\le1/16\), the identity
\(\mathcal F(g,r^2,0)=k(s)\) gives
\[
       |(a/r)^2-1|\le19|\xi|+3|\kappa| .                        \tag{3}
\]
In detail \(P_i=(1-s)^2+\xi r^2\le.461\), hence
\(|K-k(s)|\le4g r^2|\xi|+g|\lambda|\).
On the other hand the lower bound on \(C\) gives
\(|K-k(s)|\ge(4/9)|a^2-r^2|/6\).
Use \(g\le1/3,\ r\le1/2\) to conclude (3).

For \(\xi>0\) we will check \(|\kappa|r\le4\xi/3\).
This implies \(m\le s\), since
\[
 K-k(s)=4g(1-g)(2(1-s)^2-g+\xi r^2)\xi r^2+2gP_i\lambda
          \ \ge0 .
\]
Here \(2(1-s)^2-g+\xi r^2\ge P_i\) and \(1-g\ge2/3\).

## 2. Two successive exclusions

The [first checker](scaled_mode.cpp) rules out stable shots in
these two boxes, with both signs of \(\xi\) and \(\kappa\).

| Range of \(r\) | Bound on \(|\kappa|\) | Range of \(\xi\) |
|---|---:|---|
| \([2^{-10},1/2]\) | \(5/16384\) | \([-1.001,-2^{-7}]\cup[2^{-7},2^{21}]\) |
| \([2^{-10},1/2]\) | \(11/8388608\) | \(2^{-18}\le|\xi|\le2^{-7}\) |

More precisely these exclusions use the preceding axis conditions
and the upper bound \(a/r<3\). For the first row,
\(|\kappa|<27\cdot10^{-5}\) follows from the initial hypothesis.
The range contains all the required inputs since \(r>a/3>.0025\),
\(-\epsilon\le v\le 11/4\), and
\(\epsilon/r^2<27\cdot10^{-5}r\).
Therefore \(|\xi|<2^{-7}\), giving \(P_i<.447\) and
\((a/r)^3<1.24\) by (3).

Now suppose \(|\lambda|\le10^{-6}a^3\). The second row applies
since \(|\kappa|<1.24\cdot10^{-6}\), leaving \(|\xi|<2^{-18}\).
In the following coordinates we obtain
\[
 \begin{aligned}
 b&=(g-(1-2m))/a=\tfrac23(1-r/a),&
 |b|&<3\cdot10^{-5},\\
 \mu&=v/a^2-1+3b=(r/a)^2\xi+2.25 b^2,&
 |\mu|&<4\cdot10^{-6}.
 \end{aligned}                                                   \tag{4}
\]
Indeed (3) gives \(|(a/r)^2-1|<.000077\).
This localization uses only necessary state conditions.

### Tests in the first checker

For the oscillator in (2) use the
[weighted energy](SMALL_MODE.md#2-controlling-the-oscillation-without-following-the-phase)
with
\[
 Z=\sqrt{DG/(10r)}W,\quad
 S=(Y,Z),\quad \omega=\sqrt{10G/(rD)},\quad
 \sigma=(G_x/(rG)-5D_w/D)/2 .
\]
Then \(S_w=(\omega Z,-\omega Y+\sigma Z)\).
For a constant \(0\le t<1\), define
\[
 E_t=Y^2+Z^2-2tYZ,\qquad
 (\log E_t)_w\le J_t=\sigma+|\sigma-2t\omega|/\sqrt{1-t^2}.
\]
Changing \(t\) to \(t_1\) multiplies the energy bound by
\(\max((1+t_1)/(1+t),(1-t_1)/(1-t))\).
On a step of length \(h\) take
\(q=\max(0,h\sup J_{t_1})\le.101\) and use
\(e^q\le1+q+9q^2/16\). Nonpositive \(\sigma\) permits \(t_1=0,q=0\).
Given a proposed bound for \(|Y|\), enclose all four integrals
by the [positive-kernel update](SMALL_MODE.md#2-controlling-the-oscillation-without-following-the-phase).
Evaluate (2) over the step, and require the resulting energy
bound divided by \(1-t_1\) to be strictly below the square
of the proposed bound. This closes the step by continuity and
bounds \(|Z|\) too.

For the first step require \(h\le r/64,\ .8\le D_w\le1.2\).
The integral formula \(W=-10D^{-3}\int_0^w D^2Y\)
gives \(\sup|W|\le10\sup|Y|\). Hence \(\sup |Y|\le64/54\)
from \(Y(0)=1,\ G<1\), and \(E_0<2\) since
\(DG/(10r)\le1.2/640\). The same strict continuation check
uses this bound of 2. In particular there is no singular
division by \(g\) as \(K\) decreases to zero.

At a cut, write \(L=P/G,\ L_0(y)=2(1-y)\), and use the
[physical tests](SMALL_MODE.md#3-contradictions-on-a-finite-segment).
For clarity let
\[
 R=\frac{D_w}2\sqrt{\frac r{2D}},\quad
 H=\sqrt{\frac D{2r}}G_x/G,\quad
 p=\frac{(L+2)H+\lambda(D/r)((4R-H)Y/G+\sqrt{5/G}Z)}{L}.
\]
The direct tests are \(0<G<1,\ D>0,\ L>0,\ R\ge-1\).
The remaining ones use only the following enclosures for \(m\).

* If \(\xi>0\), then \(m\le s\) as proved in §1. Use
  \(\Delta=G^3L-f(s)\le0\) and, when \(R\le1\),
  \(p+(81/64)\Delta/(G^3L)\le0\). These follow by
  replacing \(f(m)\) by the larger \(f(s)\) in the volume
  and slope tests. For the full range of \(m\) the slope test
  follows from the [variable-coefficient pressure proof](research/detached/general/accelerate_guards.md#1-a-pressure-bound-throughout-the-angular-range).
  The constant-coefficient argument alone needs
  \(3m-1<(81/64)(17/64)\).
* If \(\xi<0,\ R<0\), use
  \[
  R+\frac B2 H+\sqrt{r/2}\sqrt{a/r}\left(
       1+\frac{3-B}{4}\frac{G-m}m
        +\frac{1-B}{4}\frac{L-L_0(m)}{L_0(m)}\right)>0,
     \qquad B=3m/(2-m).
  \]
  Enclose \(m\in[1/3,1/2]\), \(B\in[.5,1]\).
  The bracket is positive, so it suffices to use an upper
  bound for \(a/r\), either 3 or the one from (3).

Every accepted box is excluded on the axis or by one of these
necessary conditions. The checker starts with consecutive
power-of-two intervals and bisects on failure. It reaches no
conclusion by a time or depth limit.

## 3. The varying oscillator at the double end

The [second checker](scaled_mode_cut.cpp) uses (4) as
a fresh input box, with \(|\lambda|\le10^{-6}a^3\).
Switch to \(w=ax,\ z=1-w,\ D=aQ\).
Writing \(k_*=\lambda/a^3\), the state formulas become
\[
 \begin{aligned}
 G-m&=a(-z+b(1-3w)+\mu w+k_*H_2),&
 G_x&=a^2(1-3b+\mu+k_*H_1),\\
 D&=w(z^2+3bwz+\mu w^2)+6k_*H_4,&
 D_w&=z(3z-2)+3bw(2-3w)+3\mu w^2+6k_*H_3.
 \end{aligned}                                                  \tag{5}
\]
Use the mode, integrals and weighted energy of §2 with \(a\)
in place of \(r\). In taking variations the divisor \(\lambda\)
in \(Y,W\) is held fixed at the base shot, so
\(\delta Y=\delta G_{xx}/\lambda\). This convention includes
the variation of the initial amplitude. In (5) one differentiates
\(H_j\) with that same fixed divisor, holding \(k_*\) fixed.

### Variation at fixed \(c\)

As in [the earlier axis proof](ALL_MODE.md#axis-derivative),
let the subscript \(c\) denote differentiation in
\(\mathcal U_i=\log(g^2P_i)\) at fixed direction.
For \(h_i=-\frac12\log P_i\), one has
\((h_i)_c=h'_{\rm aff}+c\), with \(|h'_{\rm aff}|\le1/6\).
Put \(N=\mathcal F_g-3a\mathcal F_v\).
On the input boxes the checker verifies
\(N>.32a,\ 1\le\mathcal F_v/g\le2.5\) by polynomial evaluation.

Here are size bounds justifying the normalization. On (4),
\(0<g<.334,\ .249<P_i<.447\).
At fixed \(\mathcal U_i\), on the segment of radius \(10^{-4}\)
about \(h_i\), we have \(g<.335,\ .248<P_i<.448\).
Write \(D_i=K/(2gP_i)\), so \(\lambda=D_i-2(1-g)(P_i-g)\).
The jet formula at the center and the exponential dependence
on \(h_i\) give \(0<D_i<1\). Using
\[
 \begin{aligned}
 \lambda_h&=D_i+2g(P_i-g)+2(1-g)(2P_i+g)
           =\lambda+(6-4g)P_i-2g^2,\\
 \lambda_{\mathcal U h}&=-D_i/2+g(1-P_i-4g),\qquad
 \lambda_{hh}=\lambda_h-12P_i+4gP_i-4g^2,
 \end{aligned}
\]
first \(|\lambda_h|<5\), so \(|\lambda|<.001\) on the segment.
Then \(.9<\lambda_h<3,\ |\lambda_{\mathcal U h}|<1.2,\
|\lambda_{hh}|<6\). It follows that
\(\ell=|h_i-h_{\rm aff}|\le|\lambda|/.9\) at the center.
Subtract the zero derivative on the affine graph to obtain
\[
   |\lambda_c|\le(1.2+6/6)\ell+3|c|
                \le(2.5+.68/a)|\lambda|,\qquad g_c>.32g,
\]
since \(V>5a\) and \(|c|=\ell/V\).
Consequently
\[
 v_c+3ag_c=-\frac{N g_c+2gP_i\lambda_c}{\mathcal F_v}<-.04a .
\]
Normalize by \(\delta\mu=1\), equivalently
\(\delta v+3a\delta g=a^2\). Then \(|\delta\lambda|\le100|\lambda|\)
and
\[
 \delta b=\eta=-g\,\frac{a^2(\mathcal F_v/g)+2P_i\delta\lambda}{a N}.
\]
The checker verifies \(0\le-\eta\le\min(2,8g)\) directly on the
axis boxes. These tests depend only on the input data and validate
the assumed variation ranges throughout the transfer.

### One envelope for the state and variation

Start at \(w_0=2^{-16}\) with \(t=0\). Bootstrap
\(|Y|\le1.2,\ |\delta Y|\le160\) to this point.
By (5), \(.999w\le D\le1.001w,\ |\delta D|\le D\),
\(G\ge g+.99aw,\ |\delta G|\le4g+8aw\).
Differentiating the integral formula for \(W\) gives
\[
  |W|\le4(1.2),\qquad |\delta W|\le4(160+5\cdot1.2).
\]
Integrate \(Y_w=GW/a\) and its variation, using
\(|\delta Y(0)|\le100\), to improve the bootstrap strictly.
At \(w_0\) we have \(\sqrt{DG/(10a)}<.015\) and its logarithmic
variation has magnitude below 6. Thus the initial bounds
\[
         E_t(S)\le E,\qquad \sqrt{E_t(\delta S)}\le T\sqrt E
\]
hold with \(E=2,\ T=200\).

On a step, update \(E\) as in §2. For \(T\) use
\[
 T_1=T+h\sqrt{\frac{1+t_1}{1-t_1}}\,
           (\sup|\delta\omega|+\sup|\delta\sigma|).            \tag{6}
\]
Indeed \(S\) and \(\delta S\) have the same homogeneous
oscillator matrix. Changing the weight affects the bounds on
both norms by the same factor. In the new norm the additional
source is bounded by the coefficient multiplying \(h\) in (6)
times the norm of \(S\). Integrate after multiplying both norms
by the same exponential factor with rate
\(-\max(0,\sup J_{t_1})/2\). This gives (6).
The code requires strict containment of both \(|Y|\) and
\(|\delta Y|\) in their proposed bounds on each step, using
the four integral bounds and four variation bounds. The shear
is chosen at the base shot and held fixed when comparing the norms.
This procedure encloses all cuts through \(w=1019/1024\).

### Two evaluations of the radial face

At this cut undo the weight and the fixed divisor, then use
the [canonical conversion](ALL_MODE.md#conversion-at-the-cut)
with the first variations. In the remainder of this section \(R,p\)
are canonical, \(L_{\rm ph}=P/G,\ J=K/(G^3L_{\rm ph}^2)\).
Take \(X,Y,B,L,D_1,A_*\) from the
[all-angle cone](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance).
Tighten the lower bound on \(R\) to
\(-1/(1+hM)\) by the [global comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates),
where \(h=m(1-m)/(2-m),\ M=-U\).
The checker tests (2), (3) of that cone. Here is the extra
calculation for the radial inequality, where direct interval
evaluation can lose the common growth in the two derivatives.

Put \(T_r=Y\delta R,\ F=D_U/2,\ N_E=D_E/2\) for the
canonical potential \(D\) and \(\tau=L/F\).
Differentiating \(2Rp=D+3Z^2\) gives
\[
 \begin{aligned}
 D_1-T_r={}&
 ((\tau-1)p-1.5\sqrt a EB)\delta R+(1+\tau R)\delta p
        +\delta(1.5\sqrt a EB)\\
   &+1.5LaE\delta E-\tau(N_E\delta E+3Z\delta Z).
 \end{aligned}                                                  \tag{7}
\]
The small factor \(1+\tau R\) near \(R=-1\) limits the effect
of uncertainty in \(\delta p\). When \(T_r>0\), it suffices
to verify
\((A_*-1)T_r+A_*(D_1-T_r)>0\) using (7), with \(D_1>0\).
For completeness, let \(\Delta\) denote departure from the
homogeneous value and put \(P_*=6G+L_{\rm ph}+J-4\).
In the notation of the conversion, \(h_*=e^{-\chi}\),
\(\alpha=3m/(4-2m),\ \beta=\alpha^2/6+1/8,\ \rho=.5-\alpha/3\).
Differentiation of \(D=h_*^2P_*/a^2\) gives
\[
 \begin{aligned}
 F&=h_*^2\left(1+\frac{6\rho\Delta G+
  (1-3\rho)\Delta L_{\rm ph}+(3\rho-2)\Delta J+2\beta P_*}{2a}\right),\\
 N_E&=\frac{h_*^2}{2a}
   (6\Delta G-3\Delta L_{\rm ph}+3\Delta J-2\alpha P_*).
 \end{aligned}
\]
Both evaluations are sufficient tests. The checker needs at least
one to pass on every surviving box. The cone gives transversality
at fixed \(c\) because adding the variation of the time of the cut
adds only a tangent flow vector.

## 4. From mode to direction

For \(g>3/5\) the [axis argument](ALL_MODE.md#4-consequences-and-replay)
gives \(K<48\lambda^2\). This establishes the global mode claim.

If \(\ell=|c|V\le a^3/3\,000\,000\), the segment from the
affine jet to the given jet at fixed volume has \(g<.6\)
because \(\widehat g\le m\). Also \(P_i<2.751\) on the segment
by the physical jet bound and exponential scaling. Thus
\(|\lambda_h-\lambda|<18\), so
\(|\lambda|\le18e^\ell\ell<10^{-5}a^3\) from the zero affine
mode. The first exclusion in §2 gives \(P_i<.447\)
at the given jet, hence \(P_i<.448\) on the segment.
Using the same identity now gives
\(|\lambda_h-\lambda|<2.7\). Therefore
\(|\lambda|\le2.7e^\ell\ell<10^{-6}a^3\), which proves (1).
The full count follows from \(V\le2\log(80/K)\) and the
[properness and continuation argument](SMALL_DIRECTION.md#4-counting-the-whole-direction).

## 5. Replay

The [driver](verify_scaled_mode.py) checks scalar margins using exact
rational arithmetic, then compiles and runs both C++ checks. Use

~~~sh
python3 -B verify_scaled_mode.py
~~~

To run the two interval calculations separately, use

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math scaled_mode.cpp -o /tmp/pc3461-scaled-mode
/tmp/pc3461-scaled-mode
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math scaled_mode_cut.cpp -o /tmp/pc3461-scaled-cut
/tmp/pc3461-scaled-cut
~~~

The first checker uses the arithmetic of [the scalar proof](SMALL_MODE.md),
the second uses the [axis arithmetic](D_TRANSFER.md#interval-propagation-and-replay)
and the [elementary function enclosures](ALL_MODE.md#4-consequences-and-replay).
Both require IEEE binary64 round-to-nearest with correctly rounded
basic operations and square root. The first two covers used 1,226 and
752 cells with 471,636 and 493,206 accepted steps respectively.
The second checker divides \(m\in[11007/32768,1/2]\) into
1,089 adjacent dyadic intervals, with four consecutive subintervals
of \([-4,4]10^{-6}\) in \(\mu\). All 4,356 boxes passed.
The global radial bound excluded 1,089 of them. All 3,267
remaining boxes needed the differentiated energy test (7).
The direct radial face comparison alone accepted none at this
subdivision.

## 6. Combining the bound with a wider strip

The [tapered strip](TAPERED_STRIP.md) excludes all directions
through \(d=\sqrt a=2401/16384\). Combining that independent
result with (1), any stationary point at any angular constant
must satisfy
\[
 |c|V>\frac{(2401/16384)^6}{3\,000\,000}
       =3.3015058401\ldots\cdot10^{-12}>3.30\cdot10^{-12}.
\]
