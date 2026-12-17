# A quadratic curvature bound with the angular constant free

For regular stable half-lines with \(Q_x(0)=1\), write
\[
 g=G(0),\quad v=G_x(0),\quad \lambda=G_{xx}(0)=-S,\quad
 P=v+2g(1-g),\quad D=\lambda+2(1-g)(P-g),
\]
\[
 K=2gPD=k(m),\quad k(y)=8y^3(1-y)^2(1-2y),\quad
 1/3<m<1/2,\qquad a=3m-1 .
\]
Use the [oriented normal](halfline_interval.md) \(\Phi\) and vary \(v\)
at fixed \(g,\lambda\), so \(X=\partial_P+2(1-g)\partial_D\).

**Computer-assisted theorem.** Over the full positive angular range,
\[
     |S|\le 2\cdot10^{-6}a^2\quad\Longrightarrow\quad X\Phi>0 .
\]
In particular \(|S|\le 7.83\cdot10^{-11}\) suffices uniformly, by the
[upper angular theorem](contact_upper.md). This improves the
[previous uniform width](contact_small.md). For each fixed \(g,S\)
the displayed condition cuts out an initial interval of admissible
slopes, because \(XK>0\) and \(a\) decreases with \(K\). Hence the
[two-point theorem](halfline_order.md) gives at most one stable shot
in that interval. The result is outside Lean.

## 1. Initial slope

We adapt [the quadratic mode estimate](../../../QUADRATIC_MODE.md).
Its projection at fixed \(K\) differs from the derivative here.
In particular, we must allow **small** initial volume gaps and
include the explicit variation of the angular potential.

Suppose the claimed sign fails and put \(\epsilon_0=2\cdot10^{-6}\),
\(\epsilon=\epsilon_0a^2\), \(f(y)=2y^3(1-y)\). We can assume
\[
 g<1/2,\quad g^2P<7/128,\quad
 a>(81/1024)^2,\qquad \log(f(m)/(g^2P))>a/10000
\]
by the [warp](contact_interval.md), [volume](halfline_order.md#5-a-region-of-existence-and-uniqueness),
upper angular and [small-gap](halfline_comparison.md) results.
As in [the affine exclusion](contact_small.md), take \(\lambda\ne0\).
The axis inequality
\((1/g+2/P)v+2\lambda/P\ge0\) gives \(v\ge-\epsilon\).

We first show \(g<1/3\). Otherwise \(k(g)-K\le(9/16)\epsilon\).
Indeed at fixed \(g\) the derivative of \(2gPD\) in \(v\) at
\(\lambda=0\) is \(4g(1-g)(2P-g)\). For \(v\ge0\) it is positive
and the loss from \(\lambda\) is at most \(2gP\epsilon<
(21/64)\epsilon\). For \(v<0\) we have \(\lambda\ge0\) and the
derivative is bounded above by \(4g(1-g)(3g-4g^2)\le9/16\)
between \(v\) and 0. But
\[
 f(m)-f(g)>f(m)(1-e^{-a/10000})-\epsilon/4>4.5\cdot10^{-6}a ,
\]
using \(f(m)\ge4/81\).
Since \(0<f'\le1\), we have \(m-g>h a,\ h=4.5\cdot10^{-6}\).
Integrating \(-k'(y)=8y^2(1-y)(3-4y)(3y-1)\) on the last \(ha\)
of this interval gives
\(k(g)-K\ge(4/9)h(1-3h)a^2>(9/16)\epsilon_0a^2\), a contradiction.

Set \(r=(1-3g)/2,\ \xi=v/r^2-1\). The rest of
[the initial localization](../../../QUADRATIC_MODE.md#1-localizing-the-initial-slope)
applies. In detail, \(P<11/4\) gives \(k(g)\le K+30\epsilon\).
For \(r\le a/3\) the lower bound \(4a^2/(9\cdot81\cdot6)\)
on the difference contradicts this, so \(r>a/3>2^{-9}\).
The same small-\(g\) argument excludes \(g<.001,\ v<.01\).
Use the following two enlarged ranges in the reference calculation.

| \(r\) | Bound on \(|\lambda|/r^2\) | Excluded \(\xi\) |
|---|---:|---|
| \([2^{-9},1/2]\) | .000019 | \([-1.001,-2^{-7}]\cup[2^{-7},2^{21}]\) |
| \([2^{-8},1/2]\) | .00000215 | \(11/262144\le|\xi|\le2^{-7}\) |

The first applies by \(v<11/4,\ v\ge-\epsilon\) and \(a/r<3\).
Equation (2) of the cited proof then gives
\(\Delta=|(a/r)^2-1|\le7/128+5(.000019)<.056\), hence
\(r>2^{-8}\) and \(\epsilon_0(a/r)^2<.00000215\).
The second row gives precisely the hypotheses for (3) there, so
\[
 b=\tfrac23(1-r/a),\quad \mu=(r/a)^2\xi+2.25b^2,\qquad
 |b|<\min(.000104,.0004509(1-2m)),\quad |\mu|<.00004209 .
\]

## 2. Variation and cone

Differentiate in the direction \(\delta=a^2 X\), freezing \(m,a\)
as chart parameters. Thus \(\delta b=0,\ \delta\mu=1,\ \delta\lambda=0\),
and
\[
                  \delta K=2ga^2(D+2(1-g)P)>0 .
\]
The physical scalar equations have no explicit \(K\). We may therefore
use the same oscillator and [cut propagation](../../../QUADRATIC_MODE.md#4-reaching-the-cone)
with these initial derivatives. No derivative estimate at fixed projection
is needed.

For clarity, at \(w=ax\le2^{-16}\) the bound on \(|\lambda|/a^3\)
on the physical inputs is now .00032. The propagation uses a slightly
larger enclosure on each mesh box. In [equation (5) and the initial bootstrap](../../../SCALED_MODE.md#one-envelope-for-the-state-and-variation),
write \(Q_*=aQ\). With \(|Y|\le1.2,\ |\delta Y|\le160\), bound
each \(j\)-fold integral by \(1.2w^j/j!\) or \(160w^j/j!\),
respectively. Substitution gives
\[
 .999w\le Q_*\le1.001w,\quad |\delta Q_*|\le Q_*,\quad
 g+.99aw\le G\le.335,\qquad |\delta G|\le1.01aw\le G\cdot1.03 .
\]
Here \(|\delta G|\le a(w+.00032\cdot160w^2/2)\).
The integral equation gives \(|W|\le4.8,\ |\delta W|\le664\).
Integrating from \(Y(0)=1,\ \delta Y(0)=0\) improves both bootstrap
bounds. The weight \(\sqrt{Q_*G/(10a)}\) is below .01 and its
logarithmic variation has magnitude below 1.02. This proves the
starting bounds \(E=2,\ T=200\).

Use the same terminal test (4) with \(D_1>0\), which allows
[arbitrary increasing \(K\)](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
In the second evaluation of \(D_1-Y_{\rm can}\delta R\), add
\[
           -\tau\frac{e^{-2\chi}\delta K}{2a^2G^3L_{\rm ph}^2}
\]
to the right of [equation (7)](../../../SCALED_MODE.md#two-evaluations-of-the-radial-face).
This follows by differentiating \(2Rp=\mathscr D+3Z^2\) in the
frozen chart. All other appearances of the reference equilibrium in
the conversion are fixed. The state barriers apply on the base shot.
At the cut the positive cone gives the stated orientation for \(X\).

## 3. Replay

From the problem directory run

~~~sh
python3 -B research/detached/general/interior_curvature.py
~~~

The [driver](interior_curvature.py) pins both original C++ sources.
It adds a finer step retry to the first propagation and extends the
second angular mesh to \(j=43964\) in units of \(1/131072\).
All other mesh and arithmetic conventions are those of
[the quadratic replay](../../../QUADRATIC_MODE.md#6-replay).
The two localization passes used 1,178 and 1,598 cells. Of 5,220
transfer boxes, 1,753 were excluded early. The terminal intervals
gave 1,031 radial and 15,955 barrier exclusions, with 43,657 direct
and 11,695 differentiated-energy cone successes.
