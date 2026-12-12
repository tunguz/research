# A finite fifth POVM with a support direction near the common perpendicular

If the support of one fifth effect contains a ray at projector distance at most $1/1000$ from the common perpendicular $w$, a deterministic Alice word survives. The four companion bases, all remaining fifth effects and the marginal eigenbasis are arbitrary. This gives an explicit radius for the finite-POVM sector previously obtained by compactness. For five projective measurements an earlier radius of $1/10000$ also allowed simultaneous movement of the first four bases. [Previous finite-POVM sector](../../round28/disks/PROOF.md) · [Projective neighbourhood](../../round22/endpoint/FIFTH.md)

There is a stronger conditional version for the repeated-eigenray calculation. Scale $G$ so that $G_{ww}=1$. If its two anchor populations lie in $[1/12,1]$ and $|G_{uw}|,|G_{vw}|\le h=177/100000$, any viable fifth support ray must be at distance **greater than $1/100$** from $w$. The anchor-to-anchor entry is unrestricted.

## Reduction to the conditional version

Let $f$ be the marked unit ray and $\eta=\|P_f-P_w\|$. A positive summand associated with its fifth effect annihilates $f$. It is bounded above by the trace-one marginal $G$, whose largest eigenvalue is below $L=59/100$. For each anchor $i$, take the zero-diagonal form $J$ supported on $(i,w)$ with unit off-diagonal modulus. Any phase admits an old word with nonnegative perpendiculars. On $f^\perp$, $J$ has at most one negative eigenvalue and its magnitude is at most $2\eta$, since $|w^*z|\le\eta$ for a unit $z\perp f$. Choosing the phase against $G_{iw}$ gives $|G_{iw}|\le L\eta$. This applies to arbitrary rank and weight of the marked effect. [Old-word phase tests](../../round28/disks/PROOF.md) · [Compression with the spectral bound](../../round28/ceiling/MARKED.md)

For $\eta\le1/1000$ neither anchor can have the largest population. Such an anchor would have $g_i\ge1/3$ and would require $|G_{iw}|>g_i/13\ge1/39$. Hence $g_w\ge1/3$, and on normalizing $g_w$ to one the two couplings have magnitudes at most $3L/1000=h$. Each normalized anchor population exceeds $(1/20)/L>1/12$ by the spectral bounds. [Largest-coordinate obstruction](../../round27/planar/PROOF.md) · [Least eigenvalue](../../round28/anchor/SPECTRUM.md)

## Bounding the slopes with small coupling

In a companion plane write $x$ for its anchor population and $y$ for the omitted anchor population. Let $r\le s$ be its two companion slopes. At $s>0$ there is an admissible form with diagonal $(-1,0)$ and off-diagonal modulus $Z_s=\sqrt{1+s^2}/(2s)$. Its phase is chosen at a corner to fit both qubit pairs. Extend the form by zero on the omitted anchor. [Corner construction](../../round27/diagonal/PROOF.md)

The two trace factors $-\operatorname{tr}(GH)$ and $-\operatorname{tr}(G^2H)$ are bounded below by $x-2h Z_s$ and $x^2-2(1+x)h Z_s-(h Z_s)^2$. For the second bound the terms involving $c=G_{uv}$ and the other anchor-to-$w$ coupling contribute at least $|c|^2-2|c|h Z_s\ge-(h Z_s)^2$. Positive terms may be discarded. Since $\det G\le xy$, positive lower bounds whose product exceeds $xy Z_s^2$ violate the general trace test. If this strict inequality holds with a test radius $R\ge1/\sqrt 2$ in place of $Z_s$, then $Z_s>R$. Thus the actual $s^2$ is at most $1/(4R^2-1)$. This upper bound also applies to $s=0$. [General trace test](../../round28/ceiling/PROOF.md)

## One marked word

Order the two anchor populations as $x\ge y$. Write $S,T$ for squared larger-slope bounds in the two planes. The form $\operatorname{diag}(S,T,-1)$ has four admissible companion choices. It remains admissible after adding $\delta I_2$ on the anchor block, with $\delta=1/500$. For a marked ray within $1/100$ of $w$ the resulting fifth perpendicular is also nonnegative. Thus $(S+\delta)x+(T+\delta)y<1$ excludes a whole population rectangle.

If a smaller slope in either plane is at most $9/10$, a second choice uses diagonal $(9/10,361/360,-1)$, swapping the anchors if needed. Give the coupling in that plane magnitude $z=1/20$ directed along its larger slope. In the first plane the required anchor diagonal is at most $\max((9/10)^2+2(9/10)z,1-2z)=9/10$ by convexity of the squared slope plus its signed linear correction. The other plane needs diagonal at most $1+z^2/(9/10)=361/360$. [Tilted witness construction](../../round27/diagonal/PROOF.md)

After the same diagonal increase, a unit vector in the marked perpendicular has expectation at least $\delta(1-\eta^2)-\eta^2-2z\eta>0$ for $\eta\le1/100$. The true witness trace is at most its diagonal trace plus $2zh$. If neither plane has a smaller slope at most $9/10$, all four slopes exceed $9/10$ and the previous all-state equatorial band applies. [Equatorial band](../../round24/band/PROOF.md)

The standard-library verifier bounds the two slopes and tries both marked-word tests on **733 closed population rectangles**, including 117 outside the ordered triangle. The radius bound used in a cell is a rational multiple of $1/8192$. Bisection selects the largest grid point for which the positive factor tests hold. Every exclusion uses exact rational comparisons. [Verifier](marked.py)
