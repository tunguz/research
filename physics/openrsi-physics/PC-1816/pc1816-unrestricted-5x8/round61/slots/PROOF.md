# Saturated answers and a quantitative two-input obstruction

Take four inputs on Alice and any finite number on Bob, with arbitrary finite measurements on two qutrits. Assume there is no deterministic response in the joint support. Use the [Round 60 reduction](../../round60/four/PROOF.md) to a full Schmidt rank state. Refine both parties to rank-one summands and merge parallel summands within inputs. Alice's normalized conditional vectors on Bob are called **steered rays**. Each input gives a finite ensemble with common mean projector $G$, Bob's reduced state. All retained weights are positive.

For an answer $a$ and an input on the other side, write $a\to b$ when $b$ is the sole compatible answer on that input. At 4×4 we use this convention in both directions.

**Theorem.**

1. For two steered unit vectors $p,q$ from different Alice inputs,
   $$
     |p^*q|^2 < 62001/63001,\qquad q\not\parallel Gp,\qquad p\not\parallel Gq .
   $$
2. For every ordered pair of answers from distinct Alice inputs there is a Bob input such that, conditional on the first answer, the probability of Bob giving an answer forbidden by the second exceeds $1/250$.
3. At **4×4**, the arrows form a matching when directions are forgotten. Any path $a\to b\to c$ has $c=a$. Both endpoints of a reciprocal pair have physical effect weight one and represent a common eigenray in Schmidt coordinates. This argument imposes no rank restriction up front. The [filtered-triple argument](FILTER.md) will force every original nonzero effect to have rank one.

The matching is an additional constraint on an exact support. In particular, two blocks on different input pairs cannot force a one-way chain of compatible choices through a shared middle answer. The proof uses the **same** Schmidt map on the two sides.

## A lower bound on coverage in every direction

Use the [stronger Round 60 bound](../../round60/stronger/PROOF.md)
$$
  u=3\operatorname{tr} G^2-1<U=141/8000.
$$
In particular $|3g-1|\le\sqrt{2U}$ for every unit vector $v$ with $g=v^*Gv$. This follows by Cauchy–Schwarz on the traceless parts of $G$ and $vv^*$. Define
$$
  T(g)=\frac{3/250-(3g-1)^2/3}{(1+g)^2},\qquad
  K(g)=\max\left\{\frac1{250},\frac{T(g)}{1-4T(g)}\right\}.
$$
Here $27/100<g<2/5$ and $0<T(g)<1/100$.

Fix the two answers $p,q$. For Bob input $y$ let $D_y$ sum all its effects annihilating $p$ or $q$, counting each once. For every unit $v$ we claim
$$
   \max_y v^*D_yv>K(g). \tag{1}
$$
Choosing $v=p$ proves part 2, since the effects annihilating $p$ contribute zero probability at that vector.

Suppose all these masses are at most $k=K(g)$. Take any completion of $p,q$ by steered rays $r,s$ from the two remaining Alice inputs. There is a Bob input blocking the word. For its effects $E_j$ use the isometry
$$
 V\xi=(\sqrt{E_j}\xi)_j .
$$
Partition the output coordinates into three sets. The first comprises the effects counted in $D_y$. Of the rest assign each to a ray $r$ or $s$ it annihilates. Let $\Pi$ project onto the first set. Then $\|\Pi Vv\|^2\le k$. The unit vector
$$
 v'=(I-\Pi)Vv/\|(I-\Pi)Vv\|
$$
is annihilated by the first projection. Thus $v',Vr,Vs$ are excludable by these three projections, even when some sets are empty.

For $z\in[0,1]$ put
$$
 f(z)=\left(\max\left\{0,\sqrt{(1-k)z}-\sqrt{k(1-z)}\right\}\right)^2.
$$
Since $|\langle v',Vv\rangle|\ge\sqrt{1-k}$, resolving $v'$ into its component on $Vv$ and the perpendicular part shows $|\langle v',Vr\rangle|^2\ge f(|v^*r|^2)$, and likewise for $s$. The function is increasing and convex in $z$ and decreasing in $k$, all weakly. For convexity, the function is zero for $z\le k$. On $z\ge k$ it equals $z+k-2zk-2\sqrt{k(1-k)}\sqrt{z(1-z)}$, a convex function since $\sqrt{z(1-z)}$ is concave. The two pieces join with slope zero at $z=k$.

Choose $r$ maximizing $x=|v^*r|^2$ across the two free ensembles, exchanging inputs if necessary. Then $x\ge g$. For every $s$ write $M=f(x)$, $z=f(|v^*s|^2)\le M$, $w=|r^*s|^2$. The [three-ray Gram inequality](../../round60/four/PROOF.md#from-purity-to-spanning) holds in every dimension. Applying it to the lifted vectors, then decreasing two of the squared overlaps, gives
$$
 M+z+w+2\sqrt{Mzw}\le1.
$$
In particular $\sqrt w\le\sqrt{(1-M)(1-z)}-\sqrt{Mz}$. Squaring this last bound and using $M(1-z)\ge(1-M)z$ yields $M+(3-4M)z+w\le1$. We also have $M+z+w\le1$. Average over $s$ with $r$ fixed and use convexity. With $h=r^*Gr$ the necessary condition is
$$
 M+\max(1,3-4M) f(g)+h\le1. \tag{2}
$$
The choice of the blocking input can depend on $s$. The lower bounds use the same $k$ for all choices.

For a sharper bound on $h$, project $G-I/3$ onto $vv^*-I/3$. Apply Cauchy–Schwarz to the residual and the analogous residual of $rr^*-I/3$. With $\alpha=3g-1$ and $\beta=3x-1$ this gives
$$
 6h\ \ge\ 2+\alpha\beta-\sqrt{(2U-\alpha^2)(4-\beta^2)} .
$$
Indeed the two squared residual norms are $(2u-\alpha^2)/6$ and $(4-\beta^2)/6$. Replacing $u$ by $U$ weakens the inequality. We also have $h>27/100$.

The exact interval check below shows (2) is impossible, proving (1).

## Consequences for a pair

Choose phases so that $p^*q=c\ge0$. Distinctness holds by Round 60. With orthonormal midpoint and difference vectors $v,w$ write
$$
 p=(v-\sqrt{\kappa}\,w)/\sqrt{1+\kappa},\qquad
 q=(v+\sqrt{\kappa}\,w)/\sqrt{1+\kappa},\qquad
 \kappa=(1-c)/(1+c).
$$
Every effect annihilating either $p$ or $q$ has expectation on $v$ equal to $\kappa$ times its expectation on $w$. Thus $v^*D_yv\le\kappa$ since $D_y\le I$. By (1), $\kappa>K(g)\ge1/250$. This gives the first overlap bound.

Now suppose $Gp=\ell q$. Here $c>0$ and $\ell>0$ since $G>0$. Let $d=w^*Gw$. The two components of this equality give
$$
 v^*Gw=\frac{\sqrt{\kappa}(g+d)}{1+\kappa}.
$$
In particular the entry is real. In a basis starting with $v,w$, keep the three diagonal terms and this pair of off-diagonal terms in $\|G-I/3\|_F^2$. Then
$$
 \frac u3 \ge \frac32(g-1/3)^2+
       2(d-(1-g)/2)^2+\frac{2\kappa}{(1+\kappa)^2}(g+d)^2
 \ge \frac32(g-1/3)^2+
       \frac{\kappa(1+g)^2}{2(1+3\kappa+\kappa^2)} .
$$
The second inequality minimizes over real $d$ by completing the square. Since $0\le\kappa\le1$ and $2U/3<3/250$,
$$
 \frac{\kappa}{1+4\kappa}\le
 \frac{\kappa}{1+3\kappa+\kappa^2}<T(g).
$$
This contradicts $\kappa>K(g)$. Exchange the answers for the other direction.

## The common state and the matching

In Schmidt coordinates conjugate the Alice rays once and let $S$ be the diagonal matrix of positive Schmidt amplitudes. In these coordinates both reduced matrices are $G=S^2$. A pair of physical unit directions $a,b$ is compatible precisely when $b^*Sa\ne0$. The physical measurement weights are positive and the weighted projectors sum to the identity on every input.

If $a\to b$, applying Bob's completeness identity to $Sa$ gives
$$
 Sa=t_b b(b^* Sa)
$$
where $t_b$ is the physical effect weight. Hence $Sa\parallel b$ and $t_b=1$. Every arrow therefore has a unit-weight target. The same argument gives $Sb\parallel c$ for $b\to c$. By invertibility and no repetitions on either side, indegree and outdegree are each at most one. If $a\to b\to c$ and $c$ belongs to the same input as $a$, compatibility of $a,b$ forces $c=a$. If the inputs differ, their steered directions are proportional to $Sa$ and $Sc\parallel S^2Sa$ respectively. This contradicts part 1. Finally the reciprocal case forces $Ga\parallel a$ and $b\parallel Sa\parallel a$, as claimed.

## Exact replay

Run `python3 -B verify.py` in this directory. The [checker](verify.py) proves the strict reverse of (2) on the whole rectangle $27/100\le g\le2/5$, $27/100\le x\le1$, restricting to $x\ge g$ and $\alpha^2\le2U$. It subdivides into 675 terminal boxes, reaching depth 15. It uses rational endpoints and outward integer square roots. On each box the largest possible $K(g)$ is bounded using the smallest $\alpha^2$ and the smallest $g$ in the denominator. This gives lower bounds on $f(x),f(g)$ at the lower endpoints. The checker caps its lower bound on $f(g)$ at $1/4$, making the left side of (2) weakly increasing in $M$. It minimizes $\alpha\beta$ at corners, maximizes the radical by bounding its factors separately and uses both lower bounds on $h$. A depth cutoff fails the replay if any box is uncertified.

The algebraic deductions are given above. The input purity bound has its [own integer replay](../../round60/stronger/replay.sh). No floating-point optimizer is required.
