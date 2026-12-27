# First opposite turn on a \(C^1\) ball

[Arb calculation](continuum_return.py) · [Exact identities](continuum_algebra.py) ·
[Record](continuum_return.json) · [Slab bounds](continuum_return.slabs.gz) ·
[Regularity proof](continuum_proof.md)

Use the prescribed incoming generator, physical log radius \(s\), and
the rising RT wave \(f\). On the closed set
\[
 w_0(0)=0,\qquad
 \epsilon=\max(\|w_0-f\|_\infty,\|w_0'-f'\|_\infty)\le10^{-10},
\]
the solution on the core exists at least through \(T+10^{-4}\).
Its **first** positive central turn is opposite and simple. The
following bounds use the true physical half-period \(T\).

| Input radius | Bound on \(\lvert s_{\rm turn}-T\rvert\) | Lower bound on speed magnitude |
|---|---:|---:|
| \(10^{-10}\) | \(5.80\,10^{-5}\) | 15.11 |
| \(3.5\,10^{-11}\) | \(1.99\,10^{-5}\) | 15.42 |
| \(2\,10^{-27}\) | \(1.13\,10^{-21}\) | 15.59 |

The speed is \(\partial_s n(s,0)\). Each assertion includes all higher
regularities with the indicated \(C^1\) bound. This gives the timing
conclusions needed here independently of both historical perturbed
return packets. It gives no assertion about a full \(T+.08\) slab,
a prescribed second-derivative gain, or an attraction radius.

## 1. Four norms on the true characteristics

Use the [Bondi and radial identities](continuum_proof.md). Fix the
initial additive constant in \(h\) so \(u=h-h_*\) has initial mean zero,
and evolve both primitives without re-centering. Always compare at the
same \(s,y\). Write
\[
 q=u-A_0u=y\,\Delta n,\quad
 U=\|u\|_2,\quad V=\|u\|_\infty,\quad
 W=\|\Delta w\|_\infty,\quad D=\|\Delta w_y\|_\infty .
\]
Initially \(V\le\epsilon/2\) by integrating the Lipschitz inequality in
the second variable, and
\(U^2=\frac12\int\!\int(u(y)-u(z))^2\,dy\,dz\le\epsilon^2/12\).
Work up to first exit from \(W\le r=.002\).
Evaluate radial variations along \(w_\theta=w_*+\theta\Delta w\),
\(0\le\theta\le1\), using a dot for \(\partial_\theta\). Unsubscripted
coefficients in segment formulas refer to \(\theta\). Put
\[
 S=b_y/y=2A_2(n^2G),\qquad F=yb,\qquad
 L=nF,\quad M=n(1-F),\quad
 A=\int_0^y Lq,\quad B=\int_y^1 Mq.
\]
Since \(\int_0^1G=1,\ F'=G\), differentiation including the
normalization gives
\[
 \dot G=4G(A-B),\quad
 \dot b=-4[(1-F)A/y+b B],\quad
 \dot b_y=4[(yS+1/y^2)A-yS B].
\]
Indeed \((A-B)'=nq\), the integral of \(\dot G\) is zero by Fubini,
and \((y\dot b)'=\dot G\). All expressions at zero are limits.

Along the **perturbed** transport \(\mathcal D=\partial_s+(y-b_1)\partial_y\),
\[
 \mathcal D u
 =\int_0^1[b_y u+Ku]\,d\theta,\qquad
 Ku=aA+dB-b_y A_0u,\quad
 a=4[nG-(w_*-n)(1-F)/y],\quad d=-4[nG+(w_*-n)b].
\]
This follows from \(\mathcal D h_1=(G_1-b_1)n_1\). The velocity
difference multiplies \(w_*\). It never multiplies a perturbed gradient.

## 2. An energy estimate with linear cost per radial grid

The exact identity \(\|q\|_2^2+|\int u|^2=U^2\) follows by integrating
\((y(A_0u)^2)'=2u A_0u-(A_0u)^2\). This map is onto
\(L^2\oplus\mathbb R\). Its inverse is
\(u(y)=q(y)+m-\int_y^1 q(z)/z\,dz\), first for test functions away
from zero, then by isometry and density. Thus the squared norm of the
row \(K(y,\cdot)\) is exactly
\[
 a^2\int_0^y L^2+d^2\int_y^1 M^2
 +y S^2+2d b_y Q(y),\qquad Q(y)=\int_y^1 M(z)/z\,dz.                 \tag{1}
\]
In particular its square root bounds the forcing per unit \(U\) in the
\(V\) equation. With \(\ell^2=\int_0^y L^2\), use
\(\ell/y\le\sup_{[0,y]}|nb|\sqrt{y/3}\) also on the first cell.
There the checker bounds the row norm by the triangle inequality,
charging \(\sqrt y |S|\) for the average. This handles the logarithm
in \(Q\). Integration gives \(H\ge\|K\|_{\rm HS}^2\).

For the real symmetric part \(K_s\),
\(\|K_s\|_{\rm HS}^2=(\|K\|_{\rm HS}^2+\operatorname{tr}(K^2))/2\).
The trace can be bounded with only two more scalar integrals. Expand
\(q=u-A_0u\) and write \(P(y)=\int_0^y L(z)/z\,dz\). For \(z<y\),
\[
 \begin{split}
 K(y,z)&=a(y)[L(z)+P(z)-P(y)]-d(y)Q(y)-S(y),\\
 K(z,y)&=d(z)[M(y)-Q(y)].
 \end{split}
\]
Consequently for \(m_0'=d,\ m_1'=dL-nb\,m_0,\ m_i(0)=0\),
\[
 \operatorname{tr}(K^2)=2\int_0^1(M-Q)
        [a m_1-(d Q+S)m_0]\,dy.                                  \tag{2}
\]
Here \(m_1(y)=\int_0^y d(z)[L(z)+P(z)-P(y)]\,dz\). On the first
cell the doubled integral over \(z<y\) concerns just the first square.
By \(2|ab|\le a^2+b^2\) its upper bound is the integral of (1) over
that cell. The Hilbert–Schmidt estimates justify all pairings.

The constant unit vector satisfies \(K1=-b_y\). The negative part of
\(K_s\) therefore has squared Hilbert–Schmidt norm at least
\((1-b(0))^2\) by testing on this vector. If \(C\) bounds (2), the
numerical upper rate of \(K\) is bounded by
\[
 \sqrt{\min(H,(H+C)/2)-(1-b(0))^2}.
\]
Use a lower bound on the subtracted square. This argument uses the
spectral decomposition of a real compact self-adjoint kernel. It avoids
a radial eigenvalue calculation.

Let \(k\ge\sup|b_y|\) on the segment, and \(m\) bound
\(r\|\dot b_y\|_\infty/W\). Integration by parts in the true transport
has a nonpositive axis flux and zero outer flux. The remaining diagonal
coefficient is \((1-b_{1,y})/2+\int_0^1 b_{\theta,y}\,d\theta\).
Since \(|b_{\theta,y}-b_{1,y}|\le (1-\theta)m\), this is bounded by
\((1+k+m/2)/2\). Adding the previous square root gives the rate
\(\lambda\) used in \(U'\le\lambda U\). The mismatch term matters
because the segment and the transported solution have different speeds.

## 3. Pointwise comparison

Dots below refer to the same variations. Let \(Z=6n^2G-3S\),
\(C_w=2w_*-3n\). The inhomogeneous part of the wave difference
after removing the true diagonal \(2b_{1,y}-1\) is the segment integral of
\[
 w_{*,y}\dot b+C_w\dot b_y+2yn^3\dot G+Zq.
\]
The last term costs \(2|Z|V\). The first three cost at most
\(4\sqrt{(A_1\ell/y)^2+(B_1\|\mathbf1_{[y,1]}M\|_2)^2}\ U\), with
\[
 A_1=-(1-F)w_{*,y}+C_w(y b_y+1/y)+2y^2 n^3G,\qquad
 B_1=-b w_{*,y}-C_w b_y-2yn^3G.
\]
One can always bound the three terms separately. Near zero use
\(|A|/y^2\le\sup_{[0,y]}|nb|V\) since \(|q|\le2V\).
The code selects a complete pair of costs per cell before taking
the two maxima.

Differentiating along the true foot yields the diagonal \(3b_{1,y}-2\)
for the slope difference. The rest is
\[
 \Delta b\,w_{*,yy}+3\Delta b_y w_{*,y}
   +2 b_{1,yy}\Delta w+2\Delta b_{yy}w_*+\Delta R_y,\qquad
 R_y=Z(w-2n)+2n^3G+4y^2 n^5G-3b_{yy}n.
\]
Only the background uses a second wave derivative. For \(C^1\) data the
slope equation is the derivative of the integrated characteristic
formula, as in [the regularity argument](continuum_proof.md).
Use \(|\dot n|\le W/2\) and
\(|\dot G|\le G\sup |n|\,W\) from the oscillation of \(\dot{\log g}\).
Writing \(d_X\) for absolute variation bounds per unit \(W\), use
\[
 d_{n^2G}=|nG|+n^2d_G,\quad d_S=2A_2 d_{n^2G},\quad
 d_{b_{yy}}=2(d_{n^2G}+d_S),\quad d_Z=6d_{n^2G}+3d_S .
\]
The product rule on the displayed \(R_y\), with
\(|w_\theta-2n|\le|w_*-2n|+r\), gives the code's slope cost
and \(m=r\sup y d_S\).

On each slab the four inequalities have lower triangular form
\[
 U'\le\lambda U,\quad V'\le k V+vU,\quad
 W'\le(2k-1)_+ W+b_U U+b_V V,\quad
 D'\le(3k-2)_+D+e_U U+e_V V+e_W W .
\]
Inequalities for suprema are understood via characteristic integrals.
For a diagonal \(p\ge0\) and forcing \(f\) use
\((X_{\rm in}+\Delta s\sup f)e^{p\Delta s}\) as a bound throughout,
evaluating the four rows in order. This remains valid for partial
slabs. At the axis
\(2\partial_s n=b(0)w_y(0)-w(0)\), so the error costs at most
\((D+|\Delta b(0)|\,|w_{*,y}(0)|+W)/2\).

## 4. Enclosures and stopping argument

The checker recomputes [the RT jets](high_source.md) at 160 bits on
1,024 optical by 384 radial cells. Use \(t=1-x,\ y=tE,\ dy=J\,dt\).
The mesh is in \(t\) and is generally nonuniform. The optical grid
has width \(2\pi/1024\). Midpoint derivatives, Taylor errors, tails,
the RT correction and axis limits are included by the jet procedure.
The powers in each normalized positive average use endpoint ratios
\((t_i/t_{i+1})^{p+1}\) for weight \(t^p\). Taking the hull of the
old and updated integral enclosures bounds every partial average, since
the partial cell average lies inside the same integrand enclosure.
Partial ordinary integrals use the hull of zero and the full cell
interval cost, also for signed integrands.

An extra normalization uses \(b_*(0)=\nu J_*(1)/c\), where \(J_*(1)\)
is the exponential of the negative ray integral of field 2, as in
[the phase calculation](phase_source.md). Intersect the resulting
\(b_*(0)g_*\) with the independent normalized \(G_*\).
Along the segment \(|n-n_*|\le r/2\). The oscillation of
\(\log(g/g_*)\) is at most
\(\int_0^1 2y(r/2)(2|n_*|+r/2)\,dy\). The same number bounds
\(|\log(G/G_*)|\) by positivity of the normalizing integral.
All perturbed comparisons use the physical radius of the background
grid. There is no assumption that a perturbed ray stays in a radial bin.

Start in the cell containing the true turn and end at the ceiling of
its optical phase plus \(2\pi+10^{-4}/\inf c\), in grid units.
The background clock converts the steps to upper bounds for physical
time. The coefficients repeat under simultaneous scalar reversal,
including the trace product. The [checked cells](continuum_return.json)
are 720 through 1744 inclusive before reducing modulo 1024.
At radius \(10^{-10}\), \(W<.001751<.002\), so first exit is impossible.
Bounded \(w\) suffices for continuation. The derivative error at the
axis is below .480. [The independently verified RT windows](phase_source.md)
give departure and arrival slopes with magnitude above 15.592 and a
positive intervening velocity above 1.404. The velocity error is below
.000876, so signs persist. At \(T\) the background velocity vanishes.
The perturbed slope and the verified time extension give a unique
crossing, with time error at most the velocity error divided by the
lower speed. This proves the table.

The default run regenerates all field and comparison rows. The short
check authenticates the compressed rows and repeats propagation.

~~~sh
.venv/bin/python -B output/verification/reduced/continuum_return.py --workers 10
.venv/bin/python -B output/verification/reduced/continuum_return.py --check
~~~
