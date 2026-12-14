# An absolute exclusion for small affine displacement

Use the [quadratic mode notation](QUADRATIC_MODE.md) with
\[
 a=3m-1=d^2,\qquad K=k(m)=8m^3(1-m)^2(1-2m),\qquad
 g=G(0),\quad v=G_x(0),\quad \lambda=G_{xx}(0).
\]
Here \(a\) is the variable \(z\) of [the seven-z result](VOLUME_CUT.md).
Take ordered axes and unit inward slope.

**Computer-assisted theorem.** At any stationary point of the projection
onto \(c\) on the regular nonconstant stable section,
\[
 \boxed{\quad |c|V>\frac{1}{4\,000\,000},\quad
 |\lambda|>\frac{1}{2\,000\,000}\ \text{if }g\le3/5,\quad
 |\lambda|>\frac{\sqrt K}{2\,000\,000}\ \text{in all cases}.\quad}
\]
Consequently each prescribed signed
\[
  0<|c|\le \frac{1}{4\,000\,000\log(1/(2K^2))}
\]
has exactly one stable shot in the full section. It is simple and
on the arc approaching the double end. This follows by
\(V<\log(1/(2K^2))\) and
[continuation from small directions](SMALL_DIRECTION.md#4-counting-the-whole-direction).
The improvement over the quadratic threshold at a fixed angle is
\(1/(4a^2)\). The absolute bound is more than 336 times the previous
uniform bound using [the six-z strip](SIX_STRIP.md).

These proofs are outside Lean. The absolute displacement estimate
still allows stationary points and detached components at larger
displacements. It does not imply a positive lower bound on
\(|c|\) independent of \(K\).

## 1. Three incoming cones

Use the canonical coordinates of [the incoming test](ALL_CONE.md),
in particular
\[
 \begin{gathered}
 M=-U,\quad h=m(1-m)/(2-m),\quad f=\sqrt{1-hM},\quad
 L=(1-1.5hM)/f,\qquad H^2=\Omega^2-a R^2/4,\quad
 \Omega^2=6-8m,\\
 B=Z+dRE/2,\quad X=U+.75aE^2,\quad Y=p+1.5dEB,\quad
 D_1=\delta Y+L\delta X .
 \end{gathered}
\]
Choose one row of both tables. At a cut of a nonconstant regular
stable shot assume
\[
 0<d\le d_*,\quad M\le M_*,\quad p\le p_*,\quad
 |E|\le E_*,\quad R\le1.10 .
\]
In particular every row includes the entire incoming range
\(-1<R<0\) subject to these bounds.

| Row | \(d_*\) | \(M_*\) | \(p_*\) | \(E_*\) | \(l\) | \(g_+\) |
|---|---:|---:|---:|---:|---:|---:|
| A | .40 | .52 | .65 | 7/8 | .40 | 1.15 |
| B | .50 | .16 | .33 | 1/2 | .25 | .88 |
| C | .58 | .10 | .15 | 25/64 | .18 | .85 |

Then the stable shot necessarily satisfies
\[
       -l\le (Y-Mf+.75aLE^2)/(aM)\le g_+ .               \tag{1}
\]
For a variation at fixed \(m\), sufficient conditions for
transversality at this cut are
\[
 \begin{gathered}
 D_1\ne0,\qquad |\delta X|\le K_0|D_1|,\qquad
 |Y\delta R|\le (A_0-b\sqrt M-\alpha(1+R))|D_1|,\\
 M\big(H^2(\delta E)^2+(\delta B)^2\big)\le C^2D_1^2 .
 \end{gathered}                                                    \tag{2}
\]

| Row | \(K_0\) | \(C\) | \(A_0\) | \(b\) | \(\alpha\) |
|---|---:|---:|---:|---:|---:|
| A | 1 | 1.25 | 2.70 | 1.50 | 0 |
| B | .85 | .73 | 1.49 | .69 | .28 |
| C | .82 | .64 | 1.41 | .60 | .39 |

Here is the state check. In the notation of
[the earlier barrier proof](ALL_CONE.md#1-stable-states)
the [driver](verify_uniform_mode.py) verifies
\[
 F<1.20,\quad D_{UU}/2>.20,\quad b_0>.28,\quad b_2>2.2\Omega^2,
 \qquad |b_1|<B_1,\quad \Omega^2>O,\quad .75 d/\Omega<v_0
\]
on the three state boxes. The grid has 80 bins in \(d\), 16
bins in \(M\) of width \(1/n\), and bins of width \(1/64\) in
\(E\), with shared endpoints.

| Row | \(B_1\) | \(O\) | \(v_0\) | \(n\) |
|---|---:|---:|---:|---:|
| A | .31 | 2.90 | .18 | 28 |
| B | .55 | 2.66 | .24 | 80 |
| C | .70 | 2.43 | .29 | 128 |

Thus \(b_0+b_1E>0\). Since \(R'=F-R^2\) and \(M'=-p<0\), the
bounds on \(R,M\) persist up to an angular exit, and integrating
\(p'\le1.10p\) gives \(p\le p_*+1.10M_*\).
An exit at \(|E|=E_*\) is impossible in each row because there
\[
 D\ge -2M_*+2.2O E_*^2>2.2(p_*+1.10M_*)\ge 2Rp .
\]
The global lower radial comparison gives \(R>-1\).

For the late-time argument one has \(g_+>1/\Omega^2\) and
\(-l<0\). At contact with (1) or between the barriers the
squared angular radius \((\Omega^2E^2+Z^2)/M\) is at most
\[
    \frac{2+2.2(1+d_*^2g_+)}{2.2-2.2v_0}<1.875^2 .
\]
This uses the substitution for \(p/M\) from the same proof.
The replay tests the contact inequalities and the faces of (2)
using the [decreasing radial allowance](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance).
In particular the radial face includes
\(-\alpha R'\) in the derivative of the allowance, with \(\alpha\)
as in the table. The verified lower bound
\(D_1'/D_1>.005\) in the cone gives exponential growth, excluding
a stable tangent. To reproduce these three rows independently run
`python3 -B verify_uniform_mode.py --part cones`.

## 2. From displacement to an absolute mode bound

By [the six-z strip](SIX_STRIP.md) and the
[volume cuts](VOLUME_CUT.md), it suffices to work with
\[
             a>(169/1024)^2>.0272,\qquad V>7a.
\]
Write \(P_i=v+2g(1-g)\), \(f_0(y)=2y^3(1-y)\), and
\[
 \mathcal F(g,v,\lambda)
    =2gP_i[\lambda+2(1-g)(P_i-g)]=K .
\]
Suppose first \(\ell=|c|V\le 1/(4\,000\,000)\).
On the constant-volume segment from the affine jet to the axis,
\(g<.6\) since \(\widehat g\le m\le.5\). Along this segment
\(h_i=-\frac12\log P_i\) varies by \(\ell\), with
\(g\propto e^{h_i}\), \(P_i\propto e^{-2h_i}\). Thus
\(P_i<2.751\) from the [jet bound](TRIJET.md).
As \(\lambda_{h_i}-\lambda=(6-4g)P_i-2g^2\), we get
\(|\lambda|\le18 e^\ell\ell<5\cdot10^{-6}\) by integrating
from zero at the affine jet.

Whenever \(g\le.6,\ |\lambda|\le5\cdot10^{-6}\), one has
\(v\ge-|\lambda|\) by [the initial volume derivative](SMALL_DIRECTION.md#1-a-small-mode-controls-the-initial-slope).
Hence
\[
 f_0(g)\le f_0(m)e^{-7a}+5\cdot10^{-6}
   \le \frac{4/81}{1+4.5a}+5\cdot10^{-6}<4/81.
\]
Here \(d\log f_0(m)/da\le 2.5\). Since \(f_0\) increases
up to \(.6\), necessarily \(g<1/3\). Use the
[reference coordinates](SCALED_MODE.md#1-the-reference-minimum)
\[
 r=(1-3g)/2,\quad s=(1+r)/3,\quad
 \xi=v/r^2-1,\quad \kappa=\lambda/r^3 .
\]
The [initial small-G argument](QUADRATIC_MODE.md#1-localizing-the-initial-slope)
already rules out \(g<.001,\ v<.01\) since there it uses
only \(500|\lambda|\le.0025\).

We sharpen the estimate on \(\lambda_{h_i}-\lambda\) by splitting
the axis at \(g=.2\).

* If \(g<.2\), then \(r>.2\). The coarse run of the
  [localization checker](uniform_axis.cpp) excludes
  \(r\in[3/16,1/2],\ 1/32\le\xi\le2^{13},\ |\lambda|\le5\cdot10^{-6}\).
  These ranges suffice since \(v<11/4\).
  Thus \(P_i=(1+g)^2/4+\xi r^2<(1+g)^2/4+1/128\).
  The polynomial \((6-4g)(1+g)^2/4-2g^2\) is at most \(1.9\),
  so \((6-4g)P_i-2g^2<1.95\).
* If \(.2\le g<1/3\), we have \((6-4g)P_i-2g^2<1.97\).
  To see this on a bin \([l,h]\) of width \(.001\) from \(.2\)
  to \(.334\), failure would imply
  \(P_i\ge u=(1.97+2l^2)/(6-4l)>h\). The rational replay
  checks \(2lu(2(1-h)(u-h)-5\cdot10^{-6})>32/729\),
  contradicting \(\mathcal F=K\).

In either case the expression is at least \(-2g^2\), and the
changes in \(g,P_i\) along the segment are each below
\(2\cdot10^{-6}\). Consequently
\[
              |\lambda|\le1.98 e^\ell\ell<5\cdot10^{-7}.
\]

## 3. Localizing the signed slope

For the rest of the proof take \(g\le.6,\ |\lambda|\le5\cdot10^{-7}\).
This includes the preceding case. For \(g>.6\), the
[earlier jet argument](ALL_MODE.md#4-consequences-and-replay)
gives \(K<48\lambda^2\), sufficient for the remaining assertion.

We have \(g<1/3\) and
\(k(g)\le K+30|\lambda|\) as in the
[quadratic estimate](QUADRATIC_MODE.md#1-localizing-the-initial-slope).
Put \(C(y)=8y^2(1-y)(3-4y)\), so \(-k'(y)=C(y)(3y-1)\).
On \([1/3,1/2]\) we have \(.98<C<1.3\). The minimum is at an
endpoint by the sign of \(6-21y+16y^2\), and the replay checks
the upper bound in 64 rational bins. On \([0,1/3]\), \(C<.99\).
Integration therefore gives
\[
        30|\lambda|\ge k(g)-K\ge (.98a^2-.99(2r)^2)/6 .
\]
It follows that \(r>.012\) and \(a/r<3\), using \(a>.0272\).
Hence \(-1.0041<\xi<2^{16}\).

The useful additional information comes from comparing \(K\) with
\(k(s)=\mathcal F(g,r^2,0)\). In terms of \(A=a/r\),
\[
 \begin{aligned}
 W &= \frac{K-k(s)}{r^2}
 = 4g(1-g)\left((1+g^2)/2+\xi r^2\right)\xi
     + 2gP_i\lambda/r^2,\\
 A^2 &= 1 - 6W/\overline C,\qquad .98<\overline C<1.3 .
 \end{aligned}                                                   \tag{3}
\]
Here \(\overline C\) is the mean of \(C\) with positive weight
\(3y-1\) between \(s\) and \(m\). When they coincide \(W=0\).
This equality also holds without any sign condition on \(\xi\).

The fine run of the localization checker gives \(r>.025\) and
\[
     |\xi|\le H\varepsilon/r^3,\qquad
     \varepsilon=0.00000050001
\]
with the following shared binary64 breakpoints. At a shared boundary
either enclosing panel is sufficient.

| \(r\) | \([.025,.05]\) | \([.05,.125]\) | \([.125,.27]\) | \([.27,.4]\) | \([.4,.5]\) |
|---|---:|---:|---:|---:|---:|
| \(H\) | 1 | 1.5 | 2.25 | 3.5 | 6 |

To reproduce this implication, the initial left endpoint of the
first panel is \(.012\), and all of \([-1.0041,2^{16}]\) is
tested in signed dyadic bins including the innermost bin down
to zero. Use (3) to discard any cell with \(a^2<.0272^2\).
Accept the stated bounds only when the entire remaining cell
satisfies them. For both runs all other cells must be excluded
by the [reference-minimum flow](SCALED_MODE.md#tests-in-the-first-checker)
with the [signed damping update](QUADRATIC_MODE.md#2-following-the-damped-mode).
The first run uses \(5.1\cdot10^{-6}/r^3\) for the bound on
\(|\kappa|\), and the second uses \(\varepsilon/r^3\).
At negative \(\xi\) the earlier two bounds on \(a/r\) apply,
including \(A^2\le1+19|\xi|+5|\kappa|r\) when \(|\xi|\le1/16\).
Before using a flow test at positive \(\xi\) we check
\(r|\kappa|\le4\xi/3\). Otherwise subdivision is required.
No integration is needed on a retained cell.

In particular \(|\xi|<.033,\ |\xi r^2|<.000021\), so
\(.249<P_i<.447\). The coefficients of \(\xi,\lambda/r^2\)
in (3) are below \(.5,.3\), respectively. It follows that
\(.93<A<1.07\). As in the quadratic proof define
\[
   b=\tfrac23(1-1/A),\qquad \mu=\xi/A^2+2.25b^2 .
\]
Then \(|b|<.051,\ |\mu|<.045\). The [transfer](uniform_cut.cpp)
keeps the sign information in (3). For each angular bin, alternate
the intersection \(r\in a/A\) and the interval evaluation of
\(A\) from (3) five times. Take the largest allowed bound on
\(|\xi|\) over all intersecting panels, using their respective
lower endpoints after intersection. Repeat the entire procedure
three times, subdivide the resulting \(\xi\) interval, and run
the five intersections again before evaluating \(b,\mu\).
Every step intersects necessary bounds. No convergence assumption
is made.

## 4. Absolute estimates for the variation

Write a subscript \(c\) for the derivative in
\(\mathcal U_i=\log(g^2P_i)\) at fixed \(K,c\).
As in [the scaled variation](SCALED_MODE.md#variation-at-fixed-c),
the interval of radius \(10^{-4}\) about \(h_i\) at fixed
\(\mathcal U_i\) has
\[
 |\lambda|<.001,\qquad
 |\lambda_{\mathcal U_i h_i}|<1.2,\qquad
 |\lambda_{h_i h_i}|<6,\qquad \lambda_{h_i}<3.
\]
Here the axis starts with \(|\lambda|\le5\cdot10^{-7}\) and
the same bounds on \(P_i,g\) as in that proof.
In addition \(\lambda_{h_i}>1.4\) on this segment. Indeed
\(|P_i-(1+g)^2/4|<.000021\) at the center and below \(.001\)
throughout, while \((6-4g)(1+g)^2/4-2g^2\ge1.5\) there.
Thus the unique affine zero is in this segment, with
\(\ell\le|\lambda|/1.4\).
Subtract the affine derivative as before. Since
\(|h'_{\rm aff}|\le1/6\) and \(V>7a\),
\[
 |\lambda_c|\le(1.2+6/6)\ell+3\ell/V
      \le (1.6+.31/a)|\lambda|,\qquad g_c>.329 g .
\]

Define \(N=\mathcal F_g-3a\mathcal F_v\).
Before relying on a tangent test the checker verifies
\[
 1\le\mathcal F_v/g\le2.1,\qquad
 N/a>\begin{cases}.32&\sup a<.25,\\.40&\sup a\ge.25.\end{cases}
\]
Consequently
\[
  v_c+3ag_c=-\frac{Ng_c+2gP_i\lambda_c}{\mathcal F_v}<0 .
\]
Normalize the variation by \(\delta v+3a\delta g=a^2\),
so that \(\delta\mu=1\).
This gives \(|\delta\lambda|\le18|\lambda|\).
In detail, the loss from the second term of the numerator,
divided by \(ag\), is at most
\(\epsilon_0=5\cdot10^{-7}(1.6+.31/.0272)/.0272\).
For \((u,b_*)=(.25,.32),(.5,.40)\) the replay checks
\[
    (1.6u+.31)\cdot 2.1 < 18(.329 b_*-\epsilon_0).
\]
The same [axis formula](QUADRATIC_MODE.md#4-reaching-the-cone)
for \(\delta b\) verifies \(0\le-\delta b\le\min(2,8g)\).
These checks use only the axis data. A state exclusion can
dispense with them because its estimates on the undifferentiated
orbit are independent of the assumed derivative ranges.

For the variation transfer, keep the base divisor \(\lambda\)
fixed in the definitions of the oscillator variables.
In [the double-end equations](SCALED_MODE.md#3-the-varying-oscillator-at-the-double-end)
write \(w=ax, D=a Q, k_*=\lambda/a^3\) and
\(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda)\).
Here \(|k_*|<.025\). With \(w_0=2^{-16}\), bootstrap
\(|Y|\le1.1,\ |\delta Y|\le22\) up to \(w_0\).
In equation (5) of that proof the \(j\)-fold integrals then
have bounds \(1.1w^j/j!,22w^j/j!\).
Substituting with \(|b|<.051,\ |\mu|<.045\) gives
\[
 .999w\le D\le1.001w,\qquad |\delta D|\le D,\qquad
 G\ge g+.79aw,\quad |\delta G|\le 4g+2aw\le10G .
\]
The integral equation \(W=-10D^{-3}\int_0^w D^2Y\) and its
variation imply \(|W|\le4.4,\ |\delta W|\le4(22+5\cdot1.1)=110\).
Integration of \(Y_w=GW/a\) and its variation from zero now
improves the bounds to \(1.01,19\), using \(G<1\).
At \(w_0\), \(\sqrt{DG/(10a)}<.008\), with logarithmic
variation of magnitude at most 6.
Thus the initial unsheared energy and relative variation bounds
of [the damped mode](QUADRATIC_MODE.md#2-following-the-damped-mode)
hold with \(E=1.1, T=20\), including the variation of the weight.
These two letters designate the bounds in that energy update.

## 5. Reaching an incoming cone

Use the propagation, whole-step bounds, moving denominator bound,
canonical conversion and differentiated radial test of
[the quadratic proof](QUADRATIC_MODE.md#4-reaching-the-cone).
They apply for the enlarged axis ranges by §4.
The only changes inside the steps are the trial bounds and retry
counts, which still require the strict containment check.
The radial contradiction at a completed step is used already
when \(w>.6\). A provisional contradiction inside a step still
forces subdivision.

The [transfer grid](uniform_cut.cpp) consists of adjacent closed
dyadic intervals in \(m\) covering \([44880,65536]/131072\).
The left endpoint has \(a\in(.0272,(169/1024)^2)\).
The following table uses the first applicable strict upper bound
on \(q=\sup a\) and the cut \(w=1-n/65536\).
For each angular interval the signed slope interval of §3
is split into the indicated number of parts with shared endpoints.

| Upper bound on \(q\) | \(n\) | Parts | Cone |
|---:|---:|---:|---|
| .0289 | 9216 | 12 | [original](ALL_CONE.md) .17 row |
| .0361 | 9216 | 12 | original .19 row |
| .0625 | 8192 | 8 | original .25 row with \(M_* = 1.5\) |
| .09 | 6144 | 4 | original .30 row |
| .16 | 2944 | 4 | A |
| .25 | 1200 | 4 | B |
| .335 | 768 | 4 | C |
| .35 | 500 | 4 | [quadratic](QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test) |
| .40 | 552 | 4 | quadratic |
| .46 | 552 | 8 | quadratic |
| remaining | 590 | 8 | quadratic |

Here the table records the binary64 decisions. A comparison
\(q<c\) with a rounded decimal threshold requires \(q\)
to lie strictly below the exact decimal as well. The replay
uses stricter state and width bounds and larger upper barrier
coefficients. In (2) the coefficient of \(\sqrt M\) in row B
is rounded with a possible error below \(10^{-15}\), absorbed
by the decrease of more than \(.001\) in the constant term.
All state-based exclusions use necessary inequalities on the
base solution only. The radial test using differentiated energy
applies with the current allowance in (2), because it estimates
\(D_1-Y\delta R\) independently of that allowance.

Each surviving terminal slice either contradicts the stable
upper barrier or radial bound, or satisfies the cone test.
A stable tangent would remain tangent at the cut under the
fixed-direction variation. The cone excludes this, proving the
theorem without an assumption about the component of the shot.

## 6. Replay

From this directory, using Python 3 and Clang C++20, run

~~~sh
python3 -B verify_uniform_mode.py
~~~

The [driver](verify_uniform_mode.py) checks the digests of the three
parent sources before generating its checkers and uses the
[binary64 assumptions](QUADRATIC_MODE.md#6-replay) of those programs.
The optional selections are `--part cones`, `--part axis`, and
`--part cut`. All arithmetic assertions and subdivision limits
remain enabled. The three cone tests passed with 994,220,
974,188 and 1,216,902 cells. Both localization passes together
used 3,195 cells and 3,219,871 steps, with 275 retained leaves.
The fresh transfer grid had 5,108 boxes, of which 1,572 were
excluded early. At the cuts there were 15,532 radial exclusions,
21,956 upper barrier exclusions, 31,828 direct inclusions and
2,733 inclusions using differentiated energy.
