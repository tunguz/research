# Every answer needs two different opposing inputs

Suppose one player, Alice, has four inputs, Bob has any finite number, and no deterministic response exists in their positive joint support. Allow arbitrary shared two-qutrit states and finite measurements. Refine effects to rank one, omit zeros and merge parallel effects within each measurement. A hit means a zero joint probability. The result applies on both sides at 4×4.

**Theorem.** Every Alice answer hits slots at **at least two different Bob inputs**. For each Alice answer there are at least two Bob inputs, each of which can block a word containing that answer for which deleting that position leaves a reply at every Bob input. More generally, fix any Alice answer at one position. At every Bob input it hits, select any one compatible reply. Among the other three Alice inputs form the union of answers hitting at least one selected reply. Then

* the physical rays of this union span the whole qutrit,
* their physical effect traces sum to strictly more than two, counting each answer once.

This strengthens the [Round 61 filter](../../round61/slots/FILTER.md). It applies to the actual weights, which need not be rational. The theorem uses only the intermediate bound $u=3\operatorname{tr}G^2-1<0.0039$ from the [new comparison](PROOF.md).

## Three lists after deletions

Use conjugated Alice coordinates and $S=\sqrt G$ with $G$ diagonal in the common Schmidt representation. The state is pure and $S$ invertible by [Round 60](../../round60/four/PROOF.md). The eigenvalues of $G$ are strictly between $m_0=0.303$ and $M_0=0.363$ since $\|3G-I\|_{\rm op}\le\sqrt{2u}$. All decimals below are rationals.

Delete some answers on three inputs. Let $R_i$ sum the retained physical effects at input $i$, $A_i=S R_i S$, $t_i=\operatorname{tr}A_i$ and $L=\sum_i\operatorname{tr}(I-R_i)$. Suppose every retained triple is excludable, allowing an arbitrary blocking measurement for each triple. The [triple average](../../round61/slots/FILTER.md#filtering-the-three-remaining-inputs) implies
$$
 F=\sum_{\rm cyc} t_k\operatorname{tr}(A_i A_j)
    +2\operatorname{Re}\operatorname{tr}(A_1 A_2 A_3)-t_1t_2t_3
  =4\operatorname{Re}\operatorname{tr}(A_1 A_2 A_3)-\det(G)T'\le0 ,
$$
where $T'$ is the coefficient of $xyz$ in $\det(x R_1+yR_2+zR_3)$. Indeed, the three-ray inequality on each triple remains valid on replacing the product of the absolute overlaps by the real part of the cyclic product. Multiply by the three Born probabilities and sum. If a list is empty $F=0$.

**A shared retained direction is impossible.** Suppose the three $R_i$ fix the same unit vector $z$. Write $R_i=zz^*+Q_i$ with $Q_i$ positive contractions on $z^\perp$. By separate affinity it suffices to show $F>0$ when all $Q_i$ are projections. Write $a=z^*Gz$, let $B$ be the complementary compression with eigenvalues $b\pm d$, $b=(1-a)/2$, and put $D_B=\det B$. We have $a>0.302$, $0.302<b<0.349$ and $0\le d<0.063$. The [block expansion and projection estimates](../../round61/slots/FILTER.md#trace-expansion) give the following.

* With any rank zero, $F\ge4m_0^3-2/27>0$. With two or three rank twos and no rank zero the bounds are $8m_0^3-4/27$ or $12m_0^3-6/27$, both positive.
* For ranks $(2,1,1)$ the lower bound is $4a^3-3\det G$. Indeed the extra term in the estimate is the squared overlap of the two lines times $\det G-D_B^2/(2b)>0$, since $\det G/D_B=1/(z^*G^{-1}z)>m_0>b/2$. Now $\det G\le a b^2$ by the Schur complement. **The crucial new comparison** is $4m_0^2>3((1-m_0)/2)^2$. It gives $4a^3-3ab^2>0$ for every $z$.
* For ranks $(1,1,1)$, with $3/2\pm h$ the eigenvalues of the sum of the three projections, the [three-lines estimate](../../round61/slots/FILTER.md#three-ranks-one) gives $F>0.001-0.01h+0.027h^2>0$. That estimate uses only the bounds on $a,b,d$ above and $a+2b=1$. It does not require a separate lower bound on the expectation of a physical Bob slot.

Thus the removed rays span the qutrit, since a perpendicular to all of them would be fixed by every $R_i$.

**The deleted weight exceeds two.** For general positive contractions, we prove
$$
 F>0.108(2-L).
$$
Again it suffices to use projections. If any is zero, $L\ge3$ and $F=0$. For $L=0$, $F\ge2/9$. For $L=1$, [Round 61](../../round61/slots/FILTER.md#how-much-total-weight-must-hit-a-compatible-slot) gives $F\ge 2H((1-\lambda_{\max}(G))/2)$ with $H(x)=-2x/3+2x^2+2x^3$, increasing on the relevant interval. This exceeds $0.108$ even at $(1-M_0)/2$. At $L=2$ the three subspaces have a common vector by codimension, so the strict positivity just proved applies.

For $L=3$ with positive ranks, $T'\le9/4$ by the [mixed determinant estimate](../../round61/slots/FILTER.md#arbitrary-answer-and-simultaneous-choices-across-bob-inputs). The real triple trace of positive contractions of norms at most $M_0$ is at least $-M_0^3/8$. Thus $F\ge-M_0^3/2-9/(4\cdot27)>-0.108$. For $L\ge4$ use $T'\le4$ instead to obtain $F>-0.216$. This proves the affine estimate and hence $L>2$ under excludability.

## Applying the filter

Fix an answer $p$ on the fourth input. For any subset of the opposing inputs choose a compatible reply at each and delete, on the other three Alice inputs, all answers hitting those replies. A retained triple together with $p$ cannot be blocked at any of the selected inputs. If we selected every input touched by $p$, any blocker must therefore exclude the retained triple alone. The two conclusions above apply.

Alternatively select just **one** input $y$, which may be arbitrary, and a compatible reply $f$. The removed physical rays are all perpendicular to $Sf$. Hence some retained triple is not excludable by any measurement. Its completion by $p$ must be blocked, and every blocker must use $p$ privately since the triple alone is not excludable. The input $y$ cannot be such a blocker. This works for each $y$, proving the two-input conclusion.

The [rational checker](filter.py) checks the new comparisons. The projection identities have their [own exact replay](../../round61/slots/filter.py).
