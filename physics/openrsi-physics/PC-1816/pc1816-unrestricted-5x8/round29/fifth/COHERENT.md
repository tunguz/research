# Fifth rays in the plane complementary to the repeated eigenvector

Use $v$ for the repeated eigenray and $P=\operatorname{span}(u,w)=v^\perp$. Write $C=G|_P$, with diagonal $(a,d)$ and $C_{uw}=c\ne0$. For any unit $f$ in $P$, let $f'$ be its orthogonal qubit mate. If a fifth effect has $f$ in its support, viability requires
$$
                    C\in\operatorname{cone}(I_P,ww^*,f'f'^*).
$$
Here the cone consists of nonnegative linear combinations. Indeed, take any Hermitian $K$ on $P$ nonnegative against the three generators and extend it by zero on $v$. Select $u$ in both bases through $u$. In each basis through $v$, at least one companion has nonnegative $K$ expectation because the two expectations sum to $\operatorname{tr}K\ge0$. Select its mate. On the marked fifth perpendicular the compression is also nonnegative, since $K$ vanishes on $v$ and $f'^*Kf'\ge0$. The positive decomposition of this word implies $\operatorname{tr}(KC)\ge0$. Separation from a closed finitely generated cone proves the claim.

In particular the complex number $f_u\bar f_w$ must be a strictly negative real multiple of $c$. Neither component can vanish. If $t=|f_w|/|f_u|$ and $h=|c|$, the coefficient of $f'f'^*$ is $h(t+1/t)$. The two remaining coefficients are $a-ht$ and $d-a+h(t-1/t)$. Consequently
$$
 \frac{a-d+\sqrt{(a-d)^2+4h^2}}{2h}\le t\le \frac{a}{h}.
$$
These are necessary conditions for unrestricted companion axes.

There is a stronger conclusion if *both* companion pairs in $P$ have off-diagonal projector entries with phase different from that of $c$ modulo $\pi$. Rephase $u$ so $c$ is real and take the purely imaginary zero-diagonal form on $P$. Its pairings with $C$, $ww^*$ and $f'f'^*$ all vanish. In either companion pair one expectation is strictly positive. Select its mate. The two corresponding summands have zero trace against the form and hence have range in $v$. Projecting the word decomposition onto $P$ now gives $C\in\operatorname{cone}(ww^*,f'f'^*)$. This forces $t=a/h$, or equivalently $(Gf)_u=0$. Thus **at most one fifth support ray can lie in $v^\perp$ for these companion pairs**. It is the line perpendicular to $Gu$ in $P$.

## A uniform neighbourhood of the larger marginal eigenray

At trace one the entire closed hemisphere
$$
  \{s\in P:\ \|s\|=1,\quad \Re(\bar c\,s_u\bar s_w)\ge0\}
$$
has an excluded projector neighbourhood of radius $1/236$ for any marked fifth direction. This includes the larger eigenray of $C$, which is also the largest eigenray of $G$. Its $uw$ projector entry is $c/(\lambda_+-\lambda_-)$.

Take $J_{uw}=-c/h$, $J_{wu}=\overline{J_{uw}}$, with all other entries zero. Its trace on $G$ is $-2h$. Its old selections are admissible by the preceding qubit argument. Its compression on $s^\perp$ is nonnegative throughout the hemisphere, since the expectation on the qubit mate is $2\Re(\bar c\,s_u\bar s_w)/h$. For a marked direction $f$ within distance $\eta$ of $s$, project a unit vector in $f^\perp$ onto $s^\perp$. The difference has norm at most $\eta$ and $\|J\|=1$. The quadratic form on $f^\perp$ is therefore bounded below by $-2\eta$. Interlacing allows at most one negative eigenvalue there, and the positive fifth summand has operator norm at most $\lambda_{\max}(G)<59/100$. Thus $h\le(59/100)\eta$. The proved lower bound $h>1/400$ gives $\eta>1/236$. [Lower coherence gap](../disks/PROOF.md) · [Operator transfer](../../round28/ceiling/MARKED.md) · [Exact algebra checks](verify.py)
