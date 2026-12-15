# Two angular tests for circular conics

Suppose one side has $m=5$ or $6$ inputs and some rank-one refinement in orthonormal coordinates has all its rays of the form
$$
 v(t)=(1,\sqrt2\cos t,\sqrt2\sin t)/\sqrt3 .
$$
Thus we allow arbitrary finite POVMs on the circular member of the [real conic family](../../round67/conic/PROOF.md). Assume that the real part $H$ of the marginal on this side, taken for a pure vector in the support of the state, satisfies
$$
 (1-\epsilon)D\preceq H\preceq(1+\epsilon)D,\qquad
 D=\operatorname{diag}(g,(1-g)/2,(1-g)/2),\quad 0<g<1 .
$$

**Theorem.** For $m=5$ take $\epsilon=1/8000$. For $m=6$ take $\epsilon=1/22000$. There is a deterministic response on the quantum support for **any number of opposite inputs** with arbitrary finite measurements. In particular the whole axial line $H=D$ is excluded. Imaginary entries of the marginal are unrestricted subject to positivity. The theorem leaves open other conics and arbitrary real parts of the marginal.

## A necessary condition for blocking a word

A word chooses one ray at each input. If an opposite input blocks it, every opposite answer gives a positive conditional matrix on the first side annihilating at least one chosen ray. They sum to the marginal. Taking real parts preserves positivity and annihilation because the rays are real. Congruence by $H^{-1/2}$ gives a POVM excluding the normalized vectors $H^{1/2}v(t)$. The [purity criterion](../../round38/strong/PURITY.md) gives a convex mixture $R$ of their projectors with $\operatorname{tr} R^2\le1/2$.

Apply $T=D^{1/2}H^{-1/2}$ and renormalize. This gives a convex mixture $R_0$ of projectors onto
$$
 u(t)=(\sqrt g,\sqrt{1-g}\cos t,\sqrt{1-g}\sin t).
$$
Indeed each transformed vector is proportional to $u(t)$. The eigenvalues of $T^*T$ lie between $1/(1+\epsilon)$ and $1/(1-\epsilon)$. Hence $\|TRT^*\|_F\le\|R\|_F/(1-\epsilon)$ and $\operatorname{tr}(TRT^*)\ge1/(1+\epsilon)$. A blocked word must therefore admit a mixture with
$$
 \operatorname{tr}R_0^2\le P=\frac12\left(\frac{1+\epsilon}{1-\epsilon}\right)^2 .
$$

## Two shapes in which a word cannot be blocked

Use degrees for angular widths. Write $w=1-g$ and $M_j=\mathbb E\exp(ijt)$ for the moments of any proposed mixture. Expansion of its squared entries gives
$$
 \operatorname{tr}R_0^2=g^2+w^2(1+|M_2|^2)/2+2gw|M_1|^2 .
$$
Each shape can be freely rotated.

* An arc of length $A$ on the ordinary circle. Center it at zero and let $c$ be any positive lower bound on $\cos(A/2)$. Put $x=\mathbb E\cos t$. The chord inequality $\cos^2 t\le(1+c)\cos t-c$ gives $|M_2|\ge[1+2c-2(1+c)x]_+$, where the subscript denotes the positive part. Also $|M_1|\ge x$. Minimizing this quadratic bound over $x\ge0$ gives
$$
 \operatorname{tr}R_0^2\ge
 g^2+\frac{w^2}{2}+\frac{gw^2(1+2c)^2}{2(g+w(1+c)^2)} .
$$
Indeed the minimizer $w(1+c)(1+2c)/(2(g+w(1+c)^2))$ lies before the bracket vanishes. Beyond that point the remaining term increases.
* An arc of length $B$ modulo $180^\circ$, which lifts to two opposite ordinary arcs. Here $|M_2|\ge\cos B$, so
$$
 \operatorname{tr}R_0^2\ge g^2+w^2(1+\cos^2 B)/2 .
$$

When the corresponding lower bound exceeds $P$, every rotation must miss at least one input in a putative obstruction. Otherwise choose all answers inside that rotation. No opposite input could block the word, so one can choose a compatible answer at every opposite input. A response for the refinement and pure vector descends to the original measurements and state by positivity.

## What one input can miss

Fix one input and ignore multiplicities. Its physical POVM weights divided by three give a probability measure with both first and second complex moments zero, by the entries of the identity resolution. This measure is independent of the mixture above. Every ordinary gap $l$ between consecutive answers has $l\le120$. In fact, centering that gap at zero, $(1+\cos t)(\cos(l/2)-\cos t)$ is nonnegative on the support and its mean is $\cos(l/2)-1/2$. Every gap $h$ after reduction modulo $180$ has $h\le90$ by the second moment.

Write $U_A=\sum_l(l-A)_+$ and $V_B=\sum_h(h-B)_+$. These are exactly the lengths of the sets of rotations missed by this input on the two respective circles. Individually $U_A\le3(120-A)$ and $V_B\le2(90-B)$ for the widths used here, by bounding each summand by its gap length times $1-A/120$ or $1-B/90$ respectively.

The key simultaneous estimate is
$$
 \frac{U_{90}}{90}+\frac{V_{60}}{60}\le\frac76 . \tag{1}
$$
Put $U=U_{90}$ and $V=V_{60}$.

1. If no projected gap exceeds $60$, then $V=0$.
2. If just one does, then $V\le30$. With at most two ordinary gaps above $90$, we have $U\le60$, as required. Otherwise there are exactly three. Retain only their three starting points. Their new gaps $d_i$ satisfy $l_i\le d_i<180$ and sum to $360$. After projection their gaps are $180-d_i$ in some order, since each $d_i$ lies between $90$ and $180$. Adding points only subdivides gaps, so
$$
 V\le\sum_i(120-d_i)_+\le\sum_i(120-l_i)=90-U.
$$
Combining with $V\le30$ proves (1).
3. If two projected gaps exceed $60$, write them as $90-a,90-b$ with $0\le a,b<30$. The rest of the projected circle is two closed intervals of total length $L=a+b=60-V$, possibly including singletons. Lifting gives four intervals separated by the alternating gaps. Each interval contains an answer, since omitting one would give an ordinary gap of at least $180-L>120$. Internal gaps in the intervals contribute nothing to $U$. For a projected gap of length $90-a$, consider the two ordinary gaps extending its two copies. Their total extension at the left ends is at most the length of the preceding projected interval, since its right endpoint is attained in at least one copy. The same holds at the right ends with the following interval. Thus the sum of the two extensions is at most $L$, and the total excess over $90$ is at most $(L-a)_+$. For the other projected gap the bound is $(L-b)_+$. Hence $U\le L$, which suffices. Three projected gaps strictly above $60$ are impossible.

## Combining the tests

For $90\le A<120$ the ratio $U_A/[3(120-A)]$ is at most $U/90$ term by term. Likewise for $60\le B<90$ the ratio $V_B/[2(90-B)]$ is at most $V/60$. For $0<B<60$ use $\min(h,B)\ge(B/60)\min(h,60)$ to get
$$
 V_B\le3(60-B)+(B/60)V.
$$
If both tests apply and every rotation misses an input then $\sum U_A\ge360$ and $\sum V_B\ge180$, summing over the $m$ inputs. Applying (1) forces
$$
 \frac{120}{120-A}+
 \begin{cases}
 90/(90-B)&B\ge60,\\
 (180-3m(60-B))/B&B<60
 \end{cases}
 \ \le\ \frac{7m}6 .
$$
If only one test is used, then $120/(120-A)\le m$ or $90/(90-B)\le m$ respectively.

## Rational verification

Run `python3 -B verify.py` here. The [checker](verify.py) gives a contiguous partition of $[0,1]$ for each $m$. On each interval it certifies one or two strict purity bounds and a strict violation of the corresponding counting inequality. Endpoints $0,1$ are included in the scalar tests by continuity. Physical singular states already admit a response by [Round 67](../../round67/state/PROOF.md).

The cosine bounds use $\pi<355/113$ from Machin's identity and alternating series through the negative degree-14 cosine term. Clearing the positive denominators gives polynomials in $g$ of degree at most three. For a cubic with samples $a,b,c,d$ at the equally spaced points of an interval, put $u=27b-8a-d$ and $v=27c-a-8d$. Its Bernstein coefficients are $a,(2u-v)/18,(2v-u)/18,d$. Their positivity suffices by the binomial theorem. All arithmetic uses rational numbers. The counting lemma and purity reduction are analytic.
