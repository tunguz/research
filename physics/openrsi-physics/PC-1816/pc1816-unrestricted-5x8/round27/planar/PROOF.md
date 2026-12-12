# A sharp single-plane trace test and quantitative coherence bounds

Work in the perpendicular type-3 frame $(u,v,w)$. Normalize the marginal by $g_w>0$, writing $x=g_u/g_w$, $y=g_v/g_w$ and $h=|G_{uw}|/g_w$. In the $(u,w)$ plane let $r\le s$ be the slopes of the two companion pairs from the bases through $v$. Their two azimuths are arbitrary. Select $u$ twice from the other two bases.

## Which populations can one plane exclude by itself?

For diagonal $G$ and $0<x,y\le1$, put
$$
 P=x^2/y,\qquad q=1/(4P),\qquad F(b)=(x-b)(x^2-b)-xyb.
$$
**For every orientation of the two companion pairs there is a strict planar trace obstruction if and only if**
$$
                 P>1/2,\qquad q<x,\qquad F(q)>0. \tag{1}
$$
Here a planar trace obstruction is a Hermitian $H$ supported on $(u,w)$ with nonnegative compression on the four selected perpendiculars and $\operatorname{tr}(GH)<0$, violating the necessary summed fifth-outcome inequality. The word and $H$ can depend on the two pairs. The sufficiency part of (1) also holds for any other coherences when $G_{uw}=0$. The optimality statement concerns this particular class of single-plane witnesses.

In the equal-population slice $x=y$, the sharp threshold is between $831838/10^6$ and $831839/10^6$. It is the root there of $(4x^2-1)(4x^3-1)-4x^3=0$. In the positive-factor range, $(x-q)(1-q/x^2)-q$ increases strictly with $x$ since $q=1/(4x)$ decreases. Where $x\le q$ or $x^2\le q$ the test cannot exclude. Thus every $x$ above this threshold and at most one is detected by the single-plane method.

## A two-slope alternative

When $G_{uw}=0$, any admissible planar form with negative trace has, up to positive scale, entries $H_{uu}=-1$, $H_{ww}=b\ge0$, $H_{uw}=\zeta$. On either companion pair with slope $d>0$, there is a valid selected perpendicular precisely when
$$
 \Re(\zeta e^{i\phi})\le (b-d^2)/(2d)
 \quad\text{or}\quad
 \Re(\zeta e^{i\phi})\ge(1-bd^2)/(2d).
$$
A slope of zero always has a valid choice. When $G$ is diagonal the necessary summed inequality is
$$
       (x-b)(x^2-b)\le xy(b+|\zeta|^2)\qquad (b<x).
$$
It follows by summing the fifth-ray compression test against the refined POVM weights. [Planar trace derivation](../../round22/endpoint/PROOF.md) · [Finite POVM version](../../round26/eight/PROOF.md)

Fix any $p\ge1/2$. If $s^2\le1/(4p)$, take $b=1/(4p)$ and $\zeta=0$. Otherwise take $b=0$. We show that some $\zeta$ of modulus $\sqrt p$ works for both pairs. For $d>0$ the first admissible arc has half-angle $L_d=\arccos(d/(2\sqrt p))$. The opposite arc for the larger slope exists and has half-angle $D_s=\arccos(1/(2s\sqrt p))$. It suffices that $2L_r+L_s+D_s\ge\pi$. The two center separations for the first arc at $r$ and the two arcs at $s$ sum to $\pi$, so one intersection must occur. At $r=0$ only the pair at $s$ needs a phase choice.

Since $L_r\ge L_s$, use $r=s$ in this test. For $z=s^2\le p$ one has $3L_s\ge\pi$. For $p\le z\le1$ the cosine comparison is
$$
     2z+1-4p\le \sqrt{(4p-z)(4p-1/z)}.
$$
Both factors under the root are nonnegative. The difference of squared sides multiplied by $z$ is $4(z+1)(z^2-3pz+p)$. The quadratic in $z$ is convex and its endpoint values on $[p,1]$ are $p(1-2p)$ and $1-2p$. This proves the comparison, including the endpoint $p=1/2$. [Arc geometry](../../round26/eight/PROOF.md)

Under (1), take $p<P$ sufficiently close to $P$ that $p\ge1/2$, $b=1/(4p)<x$ and $F(b)>0$. The small-slope alternative then strictly violates the trace inequality. On the large-slope alternative it reduces to $x^3\le xy p$, also strictly violated.

## Extremal orientations

If $P\le1/2$, take $r=s=1$ and azimuth separation $\pi/2$. Any admissible $b<x\le1$ requires each of $|\Re\zeta|$, $|\Im\zeta|$ to be at least $(1-b)/2$. The greatest possible trace violation is therefore bounded above by
$$
        (x-b)(x^2-b)-xy\big[b+(1-b)^2/2\big].
$$
This is convex on $[0,x]$ with coefficient $1-xy/2>0$. It is nonpositive at $b=0$ and $b=x$.

If $P>1/2$, use equal slopes $r=s=\sqrt q$ in the opposing azimuths $0,\pi$. When $b<q$ the two first inequalities cannot both hold, and the two second inequalities cannot both hold. An admissible choice needs $|\zeta|\ge(1-bq)/(2\sqrt q)$. The resulting upper bound on the violation is
$$
       (x-b)(x^2-b)-xy\big[b+(1-bq)^2/(4q)\big].
$$
It is convex since $1-xyq/4>0$. It vanishes at zero. At the other endpoint of $[0,\min(q,x)]$ it is nonpositive whenever $q\ge x$ or $F(q)\le0$. On any remaining interval $q\le b\le x$, the violation is at most $F(b)$, convex with nonpositive endpoints in the same case. This proves the converse in (1).

## Coherences required at an arbitrary marginal

The following rows hold uniformly over all four slopes, both azimuths, any finite fifth POVM and any finite number of Bob POVMs. Other entries of $G$ are unrestricted. Either anchor can be used as $u$.

| If $x\ge$ | and $y/x\le$ | required lower bound for $\lvert G_{uw}\rvert/g_u$ (strict) | Test radius $\rho$ |
|---|---|---|---|
| $5/6$ | $1$ | $1/1500$ | $911/1000$ |
| $7/8$ | $1$ | $1/50$ | $883/1000$ |
| $9/10$ | $1$ | $1/32$ | $866/1000$ |
| $1$ | $1$ | $1/13$ | $81/100$ |
| $7/8$ | $3/4$ | $1/12$ | $5/6$ |
| $13/20$ | $1/2$ | $1/24$ | $961/1000$ |
| $3/5$ | $1/2$ | $1/60$ | $1021/1000$ |

Indeed let $C$ be the compression of the normalized $G$ to $(u,w)$, and let $c$ be its column coupling that plane to $v$. The necessary inequality is
$$
  \operatorname{tr}(CH)\operatorname{tr}(C^2H)
       +c^*HCHc\le (x-h^2)y(b+|\zeta|^2),
       \qquad \operatorname{tr}(CH)<0 .
$$
The term involving $c$ is nonnegative. On the small-slope alternative $b=1/(4\rho^2)$, $\zeta=0$, the two negative traces have magnitudes $x-b$ and $x^2-b+(1-b)h^2$. For row parameters $x_0,\lambda,\epsilon$, the checker tests $0<b<\min(1,x_0,x_0^2)$ and $(x_0-b)(1-b/x_0^2)>\lambda b$. Its left side increases in $x$.

On the large-slope alternative $b=0$, $|\zeta|=\rho$. If $h\le\epsilon x$, the magnitudes of the two negative traces are at least $x(1-2\rho\epsilon)$ and $x^2-2\rho\epsilon x(x+1)$. The right side of the necessary inequality is at most $\lambda x^2\rho^2$. Dividing the trace product by $x^2$ leaves the lower bound $(1-2\rho\epsilon)(x-2\rho\epsilon(x+1))$, increasing in $x$. Each table row checks positivity of both factors and strict violation at $x=x_0$ using rational arithmetic. The singular marginals already fail word viability. [Exact verifier](verify.py) · [General planar inequality](../../round22/endpoint/PROOF.md)
