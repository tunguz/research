# A slope-dependent length bound from the oscillation count

**Theorem.** Normalize the inward slopes to \(a+h=1\), and let
\(\ell\) be the volume-coordinate length in this normalization.
At every order \(n\ge4\) with \(K>0\),
\[
             \boxed{\ell>\frac32+\frac{(a-h)^2}{4}.}               \tag{1}
\]
This includes regular resonances with a nonzero regular mode.
It needs no differentiability of the set of matches. The mean of
\(G\) is therefore greater than \(2/9\). For comparison, the
[variance argument](four_analytic.md) gave \(137/200\) for the
length at order four.

The proof bounds the rotation of the mode even if we let the
warp factor vary freely subject to a spectral inequality. The
[replay](four_length_replay.txt) bounds the angle by \(15.455\)
in the excluded region. Order four needs \(5\pi\).

[Section 6](#6-explicit-time-bounds-for-the-order-four-search) also
bounds the proper distance at order four and controls the volume
remaining beyond any sufficiently late cut.

## 1. A consequence for possible maxima

Reflect so \(h\ge a\). Write \(P_*=\log K_{\rm aff}\).
At a smooth stationary point of \(F_1\), or a singular maximum
with indefinite angle Hessian, use the
[supporting field](four_localize.md#2-a-supporting-field-at-singular-points)
normalized by \(\dot T=1,\ T=\frac23\log K\).
It has \(\dot h=0,\ \dot\ell=3/(2\sqrt2 P_{*,\ell})\).
Then the following two tests cover the full slope range.

* For \(1/2\le h\le5/8\), one needs
  \(\dot\ell>\ell^3/(2\sqrt2)\) and \(\dot\ell>6/5\).
* For \(5/8\le h<1\), one needs
  \(\dot U_L<-\dot\ell/100,\ \dot U_R>1+\ell\) and strictly
  positive variation flux throughout, where \(U=\log(G^2P)\).
  Here the smaller slope is on the left. The end selected by
  [central flux](four_exhaust.md) may be different.

Indeed, with the six shifts \(c_i\) of [the affine product](four_analytic.md),
\[
 \ell^3P_{*,\ell}=\sum_i\frac{c_i^2}{1+c_i/\ell}.
\]
At fixed \(\ell\) the sum is symmetric and convex in \(h\)
since \(u^2/(1+u/\ell)\) has positive second derivative.
At \(h=5/8\) it is convex in \(1/\ell\in[0,2/3]\), with
endpoint values \(285/128\) and \(203337/68200\), both below 3.
In particular \(P_{*,\ell}<7531/8525\), proving both length tests.

For the other case [the endpoint law](four_localize.md#3-a-slope-threshold-for-the-sign-of-the-variation-flux)
gives
\[
 \frac{\dot U_L}{\dot\ell}=\frac{2\sqrt2}{3}
 \left(S-\frac{2h-1}{\sqrt2(1-h)}\right),\qquad
 S=\frac32\left(\frac1{\ell-1/2}+\frac2{\ell+3h-2}
                   +\frac1{\ell+(3h-1)/2}-\frac4\ell\right).
\]
At fixed \(\ell\), \(S\) decreases with \(h\). At \(h=5/8\)
it decreases with \(\ell\) by Jensen's inequality for inverse squares,
since the four shifts sum to \(-5/16\). Hence \(S<311/682\).
Substitution proves the strict bound on \(\dot U_L\). The endpoint
law and flux derivative give the other two signs. These tests are
necessary. They do not exclude a maximum on their own or assume a
supporting field at a singular match with semidefinite angle Hessian.

## 2. A lower bound for the spectral spread

Suppose (1) fails. Then \(d=(2-\ell)/3>0\). Put
\[
 \alpha=a/d,\qquad\beta=h/d,\qquad
 y=(x-2a)/d+3/2,\quad q=Q/d^2,\quad R=q_y,\quad s=R+2y .
\]
Here \(x\) is the volume coordinate and \(q\) is a rescaled metric
coefficient, unrelated to the initial jet ratio in the endpoint tests.
The [spectral inequalities](../../../ADS_PENCIL.md#1-nested-symmetric-matrices)
give \(\alpha,\beta>1\). The equation \(Q_{xx}=6G-2\) gives
\(s_y=m=6G\in(0,6)\). The endpoints in \((y,s)\) are
\[
 (3/2-2\alpha,3-3\alpha),\qquad (2\beta-3/2,3\beta-3).
\]
Reflection negates both coordinates and exchanges the slopes.

The shifted matrix \((\mathcal J_1-(4a/3-d)I)/d\) in the same
reference has trace \(s\). Its ordered eigenvalues increase from
\((1-2\alpha,1-\alpha,1)\) to \((-1,\beta-1,2\beta-1)\).
At every point the smallest is at most \(-1\) and the largest
at least 1. Half the sum of squared deviations from the mean is
given by [identity (10)](../../../ADS_PENCIL.md#2-the-cubic-pencil-and-its-roots).
Thus
\[
 R^2+(4-m)q\ \ge\ F(s),\qquad
 F(s)=\begin{cases}
  1+s^2/3 & |s|\le1,\\
  (3+|s|)^2/12 & |s|\ge1.
 \end{cases}                                                    \tag{2}
\]
For \(|s|\le1\) the minimizing triple is \((-1,s,1)\). For
\(s\ge1\) it is \((-1,(s+1)/2,(s+1)/2)\). Both follow by moving
the outer entries toward the mean subject to their bounds.
Negation treats \(s\le-1\).

## 3. An upper bound for the phase speed

For the regular mode \(W\), equal to \(G'''/G\) in the non-affine
case, the [mode equation](../../../ADS_PENCIL.md) gives
\[
 Y=Q^2W,\qquad Y_{yy}+VY=0,\qquad
 V=(8m/3-2)/q-2R^2/q^2 .
\]
The nonzero regular endpoint values of \(W\) give double zeros of
\(Y\). Integrate the lifted angle \(\tan\theta=2Y/Y_y\) from each
end in its inward coordinate, starting at 0. Its derivative is
\(2\cos^2\theta+(V/2)\sin^2\theta\). Zeros of \(Y\) in the open
interval are simple, crossed with positive angular speed. The
sum of the two angles at \(y=0\) is exactly \((n+1)\pi\), including
when the cut is a zero, since reversing the coordinate reverses
the derivative of \(Y\).

For an upper estimate replace \(V\) by \(V_+=\max(V,0)\).
This gives a nondecreasing comparison angle. The singular
endpoints cause no difficulty since \(V_+\) vanishes in a
neighborhood of each axis. Compare first at distance \(\epsilon\)
with the actual angle there and then pass to the limit by continuous
dependence for the bounded comparison equation.

Fix a lower bound \(1\le f\le F(s)\) on a step. Put
\(t=f/q,\ z=R^2/f,\ v=zt,\ U=fV_+\). Then
\[
 m\le4+(z-1)t,\qquad U=((8m/3-2)t-2zt^2)_+,\qquad
 U\le\min(25/2,343m/100,49m/(12z)).                              \tag{3}
\]
Omit the last bound when \(z=0\). For that bound maximize the
quadratic in \(t\) without constraints and use \(m\le6\).
For the others \(U=0\) up to \(m=3/4\). Above this,
\(t\le4-m+v\), so maximize
\((8m/3-2-2v)_+(4-m+v)\) over the feasible \(v\ge0\).
Up to \(m=15/7\) the maximum is \((8m/3-2)(4-m)\), whose ratio
to \(m\) is at most \((38-16\sqrt3)/3<3.43\). Above \(15/7\)
it is \((3+m/3)^2/2\), at most \(25/2\) and with decreasing
ratio to \(m\).

### Concave majorants

Use grid spacing \(H=1/1024\). In a step starting at \(y=iH\)
with initial \(s\) in \([j,j+1]H\), we have
\(s\in[j,j+7]H,\ R\in[j-2i-2,j-2i+7]H\).
Take \(f\) to be the minimum of \(F\) on that \(s\) interval
and \(r_0\) the distance of the \(R\) interval to zero.

For \(k=0,\ldots,255\), the [rational verifier](four_length.py)
prepares an upper bound on \(U\) whenever
\[
 l=(k/128)^2\le z\le u=((k+1)/128+10H)^2 .
\]
If \(u<1\) we have \(m\le4\), otherwise use 6. On each successive
interval \([a_0,b_0]\) of width \(1/128\) above \(3/4\), maximize
\(((8b_0/3-2)t-2lt^2)_+\) for \(t\ge0,\ a_0\le4+(u-1)t\).
Cap at \(25/2\). Either this constant or the linear majorant
\(m\min(343/100,49/(12l))\) suffices. The script chooses one on
each interval. It proposes a piecewise linear function on **integer**
knots in \(m\), then checks nonnegativity, concavity, and dominance
of the chosen majorants at both ends of every interval by exact
integer arithmetic. Thus the proposal algorithm needs no accuracy
assumption. Divide by \(f\) to obtain a concave majorant \(W_*(m)\)
of \(V_+\). For \(r_0/\sqrt f\ge2\) one may directly use
\(W_*(m)=49m/(12r_0^2)\).

## 4. Continuous coverage by the grid

Take dyadic upper bounds \(A\ge\alpha,\ B\ge\beta\) on the
\(H\) grid. From \(y=3/2-2A\) to zero use the constant state
range \(3-3A\le s\le3B-3\). Initialize angle bounds zero at
every node. Any actual start later in the grid may be preceded
by constant \(s\) and zero potential. This padding only increases
the comparison angle. It works also for a fractional first step.

Represent an upper angle bound at a row by linear interpolation
of nodal values \(P_j\). In an input cell start a comparison
solution at this interpolated value, which dominates the incoming
angle by scalar uniqueness. Use the actual \(V_+\) along the path.
Its speed lies in \([0,\Omega]\) for
\[
 \Omega\ge\max(2,\tfrac12\min(12.5/f,24.5/r_0^2))
\]
by (3). Thus it stays between the smaller input value and the
larger plus \(H\Omega\). Enclose \(\sin^2\theta\) on this interval
in \([L,U_b]\). As a function of the potential \(v\in[0,2\Omega]\),
the maximum of \(2+(v/2-2)u\) over \(u\in[L,U_b]\) is convex.
Its chord over that range and the majorant give an upper speed
\[
 C(m)=2(1-L)+\tfrac12\left[L+(U_b-L)(1-2/\Omega)\right]W_*(m).
\]
The substitution is valid even if \(W_*\) exceeds \(2\Omega\),
because the chord has nonnegative slope. By concavity and Jensen,
the end angle is at most
\[
                 P(s_0)+H C((s_1-s_0)/H).
\]

For the next row raise the nodal bound at \(j+z\) to at least
\(P_j+H C(z)\) and similarly at \(j+1+z\) from \(P_{j+1}\), for
each integer \(0\le z\le\mathrm{cap}\) with destination in range.
This suffices for every real path. In the plane of \(s_0/H\)
and mean \(m\), partition by the input cell, the integer knots
of \(C\), and the output cell containing \(s_0/H+m\). Each
polygon has integer vertices since its sides are vertical,
horizontal or diagonals of slope \(-1\) at integer offsets.
The required inequality against the interpolated output is affine
on each polygon and holds at the vertices by the updates.

Repeat from the other end with \(A,B\) exchanged. At zero the
two arguments are \(s,-s\). Their interpolated sum is bounded by
its maximum over the nodes. This still permits arbitrary different
interior controls on the two sides.

For \(x_0=h-a\in[0,1)\), a failure of (1) gives
\[
 \alpha\le6(1-x_0)/(2-x_0^2),\qquad
 \beta\le6(1+x_0)/(2-x_0^2).
\]
These right sides are decreasing and increasing respectively.
Use the left and right endpoint bounds on each interval of width
\(1/32\), rounded up to the grid by integer division. Skip an
interval if \(A\le1\). The [grid verifier](four_length.cpp) checks
all 25 remaining pairs and obtains a sum strictly below \(15.7079\),
contradicting \((n+1)\pi\ge5\pi\).

## 5. Arithmetic and replay

Use IEEE binary64, round to nearest, correctly rounded square root,
gradual underflow, and no fast math or contraction. The implementation
checks the format, rounding mode and underflow in each thread.

* Grid endpoints, \(r_0\), and their squares are exact dyadics.
  The operations for \(f\) and \(128r_0/\sqrt f\) have relative
  error below \(10^{-14}\) for nonzero input. The index is obtained
  by multiplying the latter by \(1-10^{-12}\), flooring and
  clipping at 256. This biases the lower endpoint down. Since
  \(f\ge1\) and \(|R|\le r_0+9H\), the extra \(H\) in the table
  covers the bias. The last bin uses the direct linear bound.
* Increase the computed speed bound by \(10^{-11}\) and the
  upper angle endpoint by a further \(10^{-12}\). All input
  nodal values are checked in \([0,100)\). At the midpoint,
  reduce modulo the nearest binary64 value of \(\pi\), using a
  multiple of modulus at most 32. The code checks \(|x|<1.58\)
  after reduction. The degree-19 sine series has error at most
  \(1.58^{21}/21!\). The absolute polynomial sum is below 2.4
  and fewer than 60 elementary rounding factors enter each term.
  Including argument reduction, midpoint rounding and squaring,
  \(10^{-11}\) bounds the error in \(v=\sin^2\theta_{\rm mid}\).
  For radius \(r\), use variation at most
  \(r\sqrt{4v(1-v)}+r^2\) by Taylor's theorem. Adding \(10^{-9}\)
  under the radical covers the midpoint error. The further
  \(10^{-10}\) in the radius estimate covers the midpoint value
  error and rounding of this expression even for \(r\le51\).
* The cost uses that computed guarded speed as \(\Omega\).
  The table entries are at most 32, and the scale factors at
  most 1. The absolute error of evaluating the chord and adding
  its increment to an input value is below \(10^{-12}\) by the
  binary64 unit roundoff \(2^{-53}\), including the linear last
  bin. Each update adds \(10^{-11}\) before taking a maximum.
  The final sum has error below \(10^{-12}\), absorbed by the
  gap to \(5\pi\). The printed estimates include \(10^{-7}\)
  before rounding to seven decimal places.

From the problem directory, using Python 3 and a C++17 compiler,

~~~sh
python3 -B research/detached/general/four_length.py --jobs 16
~~~

This is a computer-assisted proof outside Lean.

## 6. Explicit time bounds for the order-four search

Return to order four and orient from the
[flux-selected end](four_exhaust.md). In this section \(a\) is its
normalized inward slope and \(h=1-a\), **in either order of size**.
Use proper distance \(ds=dx/\sqrt Q\) on \([0,S]\). Set
\(q=\sqrt Q,\ r=Q_x/q\), with primes now denoting proper distance.
These replace the rescaled variables of §§2–4. Then
\[
 \boxed{\begin{aligned}
 S&<\min\left(74+\log(a/h),\ 196+\tfrac{21}{2}\log\frac{169}{32K}\right),\\
 \ell&<5\cdot10^{15}a,\qquad a>3\cdot10^{-16},\\
 \int_s^S q\,dt&<a\exp(72-s)\qquad(4\le s\le S).
 \end{aligned}}                                                   \tag{4}
\]
For example, a solution still present at proper distance 100
has less than \(10^{-12}\) of volume-coordinate length remaining
in the unit starting slope. This controls the remaining length.
It gives no corresponding truncation error for the derivatives
of the matching map. The large upper bound on \(\ell\) is
conservative, but it is uniform even at arbitrarily small \(K\).

### Controlling growth from the selected end

We have \(q'/q=r/2,\ q''=(3G-1)q,\ r'=6G-2-r^2/2\).
The [flux inequality (4)](../order_three/reversal.md#a-restriction-at-every-interior-sample)
gives \(32G<16+r^2\) whenever \(G\ge2/3,\ r>0\).
Consequently
\[
 \begin{array}{ll}
 r'\le1-5r^2/16 & (r\ge4/\sqrt3),\\
 r'\le2-r^2/2 & (2\le r\le4/\sqrt3).
 \end{array}
\]
In the first range compare with the solution
\((4/\sqrt5)\coth(\sqrt5 s/4)\) with a pole at zero. One may
first move the pole a little to the right and then take a limit.
This range ends by time \(15/8\). In the second range,
\((r-2)/(r+2)\) decays at rate at least 2, starting below \(0.08\).
At \(s=4\) it is below \(1/801\), if still positive. Both thresholds
have strictly negative derivative at contact. Hence
\[
                         r\le R=401/200\quad(s\ge4).
\]

For the [proper-distance mode](../../../BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\(Z=Q^{7/4}W\), put \(c=35/12,\ d=35/48,\ p=10/3,\ b=c^2-d\).
Away from zeros,
\[
 Z''+VZ=0,\qquad V=p-d r^2+c r',\qquad
 u=Z'/Z+c r,\qquad -u'=(u-cr)^2+p-d r^2=:A(u,r).
\]
For \(e=1/32\) or \(2\), \(A>0\) when \(-e\le r\le R\).
Define \(f_e(u)\) as the maximum of \((r+e)/A(u,r)\) on that
interval. Then
\[
            f_e(u)A(u,r)\ge r+e\qquad(-\infty<r\le R).               \tag{5}
\]
Indeed the difference is a convex quadratic in \(r\), vanishing
at the maximizer. This is an interior minimum of the difference
or its derivative at \(R\) is nonpositive. Thus the inequality
extends to the left even where \(A\) can change sign.

Here are details of the rational check in
[time_cost](four_length.py). In \(z=r+e\) the denominator is
\(bz^2-2(cu+be)z+C,\ C=(u+ce)^2+p-de^2\). Differentiate the
quotient to obtain the maximizing
\(z=\min(\sqrt{C/b},R+e)\). On every cell in \([-18,18]\) of
width \(1/1024\), lower bound \(\sqrt{C/b}\) by minimizing the
square and taking an integer square root rounded down at scale
\(10^9\). If this proves the constraint \(z=R+e\) active, use the
maximum of \((R+e)/A(u,R)\) on the cell. Otherwise bound the
quotient by the reciprocal of a positive lower bound on
\(2(\sqrt{bC}-cu-be)\), using \(bz+C/z\ge2\sqrt{bC}\).
Round each upper endpoint up at the same scale. Outside this range
\(z=R+e\), and \((R+e)/(u-cR)^2\) bounds the integrand. This gives
\[
                 \int_{\mathbb R} f_{1/32}<11.2,\qquad
                 \int_{\mathbb R} f_2<25.6 .
\]
At most five nodal intervals meet any \([4,s]\).
Integrating (5) by a primitive of \(f_e\) on each one gives
\[
             2\log(q(s)/q(4))+e(s-4)\le5\int_{\mathbb R} f_e .
\]
This uses no monotonicity of \(u\), and no lower bound on \(r\).

On \(0\le s\le4\) we have \(q(s)\le a\sinh(\sqrt2 s)/(2\sqrt2)
<51a\) by comparison with \(q''=2q\). For \(e=1/32\), integrating
the resulting exponential upper bound gives
\(\ell\le (204+64\cdot51\exp(28))a<5\cdot10^{15}a\). Combine
with (1) to bound \(a\). For \(e=2\) one has
\(q(s)<51a\exp(68-s)\) beyond time 4, giving the tail estimate.
At distance \(1/2\) from the other end,
\(q(S-1/2)\ge h\sin(1/2)/2>.235h\) by \(q''\ge-q\).
Thus \(S<68.5+\log(51/.235)+\log(a/h)<74+\log(a/h)\) if
\(S\ge4.5\). For shorter lengths use \(a>3\cdot10^{-16}\)
directly.

### A cutoff depending only on K

For \(S>6\), on \([4,S-2]\) we also have \(r\ge-3\)
by comparison at the other end with
\(\sqrt8\coth(\sqrt2(S-s))\).
Use \(U=\log(G^2P),\ L=P/G,\ J=K/(GP^2)\). The
[energy estimates](../../../EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
give \(rU'\ge6G-4,\ L+J\le r^2+4\le13\).
Since \(e^U=K/(LJ)\), \(4K/169\le e^U\le1/8\).
Concavity in the volume coordinate gives
\(\int(-U')_+\le\log(169/(32K))\). If \(G>2/3\) then \(r<0\)
by the flux bound and energy. Therefore
\[
 V=\tfrac{25}4-\tfrac{35}4G+\tfrac{35}8r'
   \ge\tfrac5{12}+\tfrac{35}8(r'-(-U')_+).
\]

Let \(\chi\) be the minimum of 1 and three times distance to
the ends of this subinterval. Then
\(\int\chi^2\ge S-6-4/9\), and integration by parts gives
\(\int r'\chi^2\ge-3-R\) using the two monotone pieces of
\(\chi^2\). Take the minimum also with three times distance to
each of the at most four interior mode zeros to form \(\psi\).
The [nodal cutoff argument](../../../ORDER_LENGTH.md#3-cutoffs-at-the-ends-and-at-the-mode-zeros)
gives \(\int V\psi^2\le\int(\psi')^2\le6(1+4)\).
Since \(V\le15\), restoring each notch costs at most \(15\cdot4/9\).
Thus
\[
 \frac5{12}(S-6-4/9)
 \le6+\frac{38}3\cdot4+\frac{35}8
        \left(3+R+\log\frac{169}{32K}\right).
\]
This proves the other time estimate in (4), including shorter
intervals trivially. In particular the search has an explicit
finite time bound on every positive angular band. The bound
diverges as \(K\downarrow0\) if the opposite slope also goes
to zero. The small-\(K\) sign exclusion is still existential.
