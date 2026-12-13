# A single Bob input cannot absorb an answer of degree one

Use the [rank-one setup](PROOF.md) with four Alice inputs and any finite number of Bob inputs. Assume every word is blocked, so there is no deterministic response. Call an Alice answer a hit on a Bob slot if the corresponding joint probability is zero. The slot's weight is the trace of its physical rank-one effect.

**Theorem.** Suppose all hits of an Alice answer $p$ lie at a single Bob input $y$. Write $G$ for the reduced state on Bob and $M=\lambda_{\max}(G)$. Then

* Every unit slot $f$ at $y$ compatible with $p$ satisfies $f^*Gf<(1-M)/2$.
* Every such $f$ is hit on at least two of the three other Alice inputs, with combined physical weight greater than $17/10$ on the three inputs.
* The total physical weight of the slots hit by $p$ is strictly greater than one.
* At most one answer across all Alice inputs has its hits confined to that specified $y$. Its steered ray $p$ satisfies $p^*Gp<\lambda_{\mathrm{mid}}(G)$, where the eigenvalues are counted with multiplicity.

Consequently **every Alice answer hits at least two Bob slots**. At 4×4 the same holds for every Bob answer. These statements apply after merging parallel summands within each input. The hit-weight assertion eliminates degree one since every individual weight is at most one. The [simultaneous selection test](#arbitrary-answer-and-simultaneous-choices-across-bob-inputs) below extends the bound of $17/10$ to answers that hit several opposite inputs.

### Rank of the original effects

At **4×4 every original nonzero effect on either side has rank one**. More generally, for four Alice inputs against any number of Bob inputs, this follows on Alice whenever a rank-one Bob refinement after merging has no direction repeated across inputs.

Indeed suppose Alice has an effect $E$ with range $H$ of dimension at least two. The steered span $SH$ has the same dimension since $S=\sqrt G$ is invertible in conjugated Schmidt coordinates. For each Bob ray not perpendicular to all of $SH$, the vectors $a\in H$ with $Sa$ perpendicular to that ray form a proper subspace. Choose a unit $a$ outside the finite union of these subspaces. Subtract $\epsilon aa^*$ from $E$ for $\epsilon>0$ below its least positive eigenvalue, and refine the remainder and all other effects. The steered answer along $Sa$ hits only rays perpendicular to the whole space $SH$. There is at most one such ray in dimension three, hence at most one slot since Bob has no repeated direction. This contradicts the two-hit conclusion. At 4×4, [Round 60](../../round60/four/PROOF.md) supplies no repetitions in either direction.

## Filtering the three remaining inputs

Fix a compatible $f$ at $y$. On each of the three other Alice inputs keep all answers compatible with $f$. Every triple from the retained lists must be excludable. Indeed adding $p$ gives a word that cannot be blocked at $y$ since it misses $f$. At the input blocking it, $p$ hits no slot. Thus the triple alone blocks that input.

Use common Schmidt coordinates with Alice's physical directions conjugated and $S=\sqrt G$. In these coordinates a physical Alice direction $d$ with weight $w$ contributes the unnormalized steered matrix $w Sdd^* S$. For $z=Sf/\|Sf\|$, the discarded effects are exactly those with $d\perp z$. The retained steered sum at input $i$ is therefore
$$
 A_i=S(P_z+Q_i)S,\qquad 0\le Q_i\le I-P_z,\qquad P_z=zz^* .
$$
This follows from the positive resolution of the identity on each input. If that input has no hit on $f$, then $Q_i=I-P_z$.

Let $t_i=\operatorname{tr} A_i$ and sum over cyclic triples $(i,j,k)$ of $1,2,3$. The [three-ray inequality](../../round60/four/PROOF.md#from-purity-to-spanning) gives the necessary condition
$$
 F=\sum_{\rm cyc} t_k\operatorname{tr}(A_i A_j)
  +2\operatorname{Re}\operatorname{tr}(A_1A_2A_3)-t_1 t_2 t_3\le0 . \tag{1}
$$
For each triple replace the product of absolute overlaps by the real part of their cyclic product, then sum with the unnormalized independent Born weights. The resulting expression is affine in each $Q_i$ separately. To show it is strictly positive, it suffices to check orthogonal projections on $z^\perp$ for each $Q_i$. Indeed a positive contraction is a convex combination of projections by its spectral decomposition. An input with no hit on $f$ keeps its specified rank-two projection throughout.

## Trace expansion

Let $m=\lambda_{\min}(G)$. From the [Round 60 addendum](../../round60/stronger/PROOF.md), $U=141/8000$ bounds $3\operatorname{tr}G^2-1$ from above. Hence
$$
 0.270<m\le M<0.396.
$$
All terminating decimals here are exact rationals. In a basis starting with $z$ write
$$
 G=\begin{pmatrix}a&v^*\\v&B\end{pmatrix},\qquad
 a=\frac{f^*G^2 f}{f^*G f}\ge f^*Gf,\qquad
 b=\operatorname{tr}(B)/2=(1-a)/2,\quad D=\det B .
$$
Identify each $Q_i$ with its two-dimensional restriction. Define
$$
 T=\sum_{\rm cyc} \left(\operatorname{tr}(Q_i)\operatorname{tr}(Q_j)-\operatorname{tr}(Q_iQ_j)\right).
$$
The coefficient of $tuv$ in $\det(tA_1+uA_2+vA_3)$ is $\det(G)T$, by factoring off both copies of $S$ and expanding the remaining two-dimensional determinant. Here $t,u,v$ in the determinant are formal scalars. The trace formula for the same coefficient gives
$$
 F=4\operatorname{Re}\operatorname{tr}(A_1 A_2 A_3)-\det(G)T. \tag{2}
$$
By block multiplication,
$$
 \operatorname{tr}(A_1 A_2 A_3)
 =a^3+a\sum_i v^*Q_i v+\sum_{\rm cyc}v^* Q_i B Q_j v
      +\operatorname{tr}(B Q_1 B Q_2 B Q_3).
$$
The real part of the cyclic sum is bounded below by $-\tfrac12\sum_i v^*Q_i B Q_i v$, by expanding the nonnegative quadratic form of $B$ on $\sum_i Q_i v$. Since $a\ge m>M/2$, the two terms involving $v$ have nonnegative combined real part. Thus
$$
 F\ge 4a^3+4\operatorname{Re}\operatorname{tr}(B Q_1 B Q_2 B Q_3)-\det(G)T . \tag{3}
$$
We use $\det G\le 1/27$, $\det G\le aD$ and $D\le b^2$, by arithmetic-geometric mean and the Schur complement.

## Projection ranks

If any $Q_i$ has rank zero, $T\le2$ and the last trace vanishes. So $F\ge4m^3-2/27>0$. If two $Q_i$ have rank two and the third has rank one, $T=4$ and the last trace is at least $m^3$. For three rank-two projections $T=6$ and that trace is at least $2m^3$. Thus $F>0$ in both cases, with no further assumption about $f$. This proves that at least two of the three inputs must hit $f$.

For the two remaining cases assume $f^*Gf\ge(1-M)/2$. Then
$$
 a\ge(1-M)/2>0.302,\qquad 0.302<b<0.349 .
$$

### One rank two and two ranks one

Take $Q_1=I$, $Q_2=rr^*$ and $Q_3=ss^*$. Write $c=|r^*s|$. Then $T=3-c^2$. By the two-dimensional identity $B^2=2bB-DI$,
$$
 \operatorname{Re}\operatorname{tr}(B^2 Q_2 B Q_3)
 \ge 2b |r^* B s|^2-D c |r^* B s|\ge -D^2 c^2/(8b).
$$
Insert this in (3). The coefficient of $c^2$ in the lower bound is $\det G-D^2/(2b)>0$, since $\det G/D=1/(z^*G^{-1}z)=f^*Gf>b/2\ge D/(2b)$. Therefore
$$
 F\ge 4a^3-3\det G\ge 4a^3-3M((1-M)/2)^2>0 .
$$
Here the last inequality uses $a\ge(1-M)/2$ and $5M<2$.

### Three ranks one

Write $Q_i=r_i r_i^*$ and let $3/2\pm h$ be the eigenvalues of $\sum_i Q_i$, so $0\le h\le3/2$. Taking the trace of its square gives $T=9/4-h^2$. Let $b_i=r_i^*B r_i$ and let $b\pm d$ be the eigenvalues of $B$. Then $d\le(M-m)/2<0.063$ and
$$
  \prod_i b_i\le \left(\frac{\sum_i b_i}{3}\right)^3
      \le(b+2dh/3)^3
      \le b^3+\frac{2h}{3}((b+d)^3-b^3).
$$
The middle inequality follows by taking the trace of $B\sum_i Q_i$ in the eigenbasis of $\sum_i Q_i$, and the last uses convexity.

The last trace in (3) is $\prod_i b_i$ times the cyclic product of inner products of the three unit vectors $B^{1/2}r_i/\sqrt{b_i}$ in complex dimension two. The real part of this latter product is at least $-1/8$. Indeed their Gram determinant vanishes, so twice the real part equals the sum of the three squared overlaps minus one. That sum is at least $3/4$ by the squared-trace bound on the sum of their projectors.

Using $\det G\le ab^2$, inequality (3) now gives
$$
 F\ge 4a^3-\tfrac12 b^3-\tfrac94 ab^2
       -\frac{(b+d)^3-b^3}{3}h+ab^2 h^2
    >0.001-0.01h+0.027h^2>0 .
$$
Here $ab^2\le1/27$ since $a+2b=1$. The final quadratic has negative discriminant and positive leading coefficient. This finishes the contradiction to (1) in every rank case when $f^*Gf\ge(1-M)/2$.

## Weight consequence

At input $y$ write $W$ for the combined weight of slots hit by $p$. Every compatible slot is below the proved threshold and all slots have expectation at most $M$. There is at least one compatible slot by completeness. Thus
$$
 1=\operatorname{tr}G<MW+\tfrac{1-M}{2}(3-W).
$$
Since the right side equals one at $W=1$ and is nondecreasing, this forces $W>1$. At maximal entanglement even this inequality is impossible. In particular the argument also rules out no hits at all.

Put $L=(1-M)/2$. The slots at $y$ with expectation at least $L$ have total weight greater than one by the same estimate, since some slot is below $L$. There are at least two distinct such directions and they are all perpendicular to $p$. They therefore determine $p$ uniquely, and the [no-repetition theorem](../../round60/four/PROOF.md) and within-input merging give at most one such answer. In particular, at 4×4 each party has at most four answers with hits on just one opposite input.

Let $R$ sum the compatible effects at $y$. Since $Rp=p$ and $0\le R\le I$, one has $R\ge pp^*$. Write $t=\operatorname{tr}R=3-W<2$. Then
$$
 p^*Gp + m(t-1)\le\operatorname{tr}(GR)<Lt,
 \qquad p^*Gp<L+(L-m)(t-1)\le 2L-m=\lambda_{\mathrm{mid}}(G).
$$
Here $L\ge m$ since it is the average of the two smaller eigenvalues.

## How much total weight must hit a compatible slot?

For every compatible $f$ at the single input $y$, the physical weight of all answers hitting $f$ on the other three Alice inputs satisfies
$$
 L_f=\sum_{i=1}^3\operatorname{tr}(I_2-Q_i) > 17/10 .
$$
Moreover, on each of those three inputs there are at least two answers compatible with $f$. A sole compatible answer would force the retained physical projector sum to have rank one. This means $Q_i=0$ and was ruled out regardless of the expectation of $f$.

To prove the weight bound, we use the strict affine estimate
$$
 F>17/100 - L_f/10 .
$$
It suffices again to check projection triples. If a projection has rank zero, $L_f\ge2$ and $F>0$. Otherwise let $n=L_f$ count the rank-one projections. We no longer assume the lower bound $(1-M)/2$ on $f^*Gf$.

* For $n=0$, $F=3\operatorname{tr}G^2+2\operatorname{tr}G^3-1\ge2/9>17/100$.
* For $n=1$ the three retained matrices are $G,G,SPS$, where $P$ has rank two. Put $H(t)=-2t/3+2t^2+2t^3$. From (1) and $\operatorname{tr}G^2\ge1/3$, we get $F\ge\operatorname{tr}(P H(G))$. The function $H$ is convex and increasing for $t\ge0.270$. In the eigenbasis of $G$ the diagonal of $P$ consists of numbers in $[0,1]$ summing to two. Thus $\operatorname{tr}(P H(G))$ is at least the sum of the two smallest eigenvalues of $H(G)$, which is at least $2H((1-M)/2)>2H(0.302)>7/100$.
* For $n=2$ we still have $f^*Gf\ge m>b/2$ since $b<0.365$. The rank $(2,1,1)$ calculation gives $F\ge4a^3-3\det G\ge4a^3-3a(1-a)^2/4$. This last function increases on $[0.270,0.396]$ since its derivative is $12a^2-3b^2+3ab>0$. At $a=0.270$ it exceeds $-3/100$.
* For $n=3$ the normalized cyclic product bound alone gives $F\ge4m^3-M^3/2-(9/4)/27>-13/100$.

The estimate follows in every case, hence also for the original contractions. Now (1) forces the stated strict lower bound on $L_f$.

## Arbitrary answer and simultaneous choices across Bob inputs

The single-input hypothesis can be dropped from the **weight bound on the other three inputs**. This gives the following necessary condition directly on all four Bob lists at once.

Fix **any** Alice answer $p$ at input $x$. Let $Y$ be the set of Bob inputs with at least one slot hit by $p$. At every $y\in Y$ select one slot $f_y$ compatible with $p$. On the other three Alice inputs form the union of answers hitting at least one selected $f_y$, counting each answer only once. Then

1. **The total physical weight of this union exceeds $17/10$.**
2. It meets at least two of the three inputs, or it exhausts one input.

This holds for every simultaneous selection. At 4×4 it also applies after exchanging Alice and Bob. For a fixed zero pattern, each union gives a strict linear inequality on the same physical weights used on every other selection.

Indeed remove the union from the other three inputs. Every retained triple, together with $p$, has response $f_y$ available at each $y\in Y$. A blocking input must lie outside $Y$, hence blocks the triple without using $p$. This proves (1) of the filtered-triple calculation, now with
$$
 A_i=S R_i S,\qquad 0\le R_i\le I_3,
 \qquad L=\sum_i\operatorname{tr}(I_3-R_i),
$$
where $R_i$ is the retained physical effect sum and $L$ counts the union's weight. The $R_i$ need not fix a common vector. If any list is exhausted then $L\ge3$, so both assertions already hold.

For completeness, if only one list is affected and its retained matrix is $A\ne0$, the other two sums are $G$. Directly from (1),
$$
 F=\operatorname{tr}\left[A\left((\operatorname{tr}G^2-1)I+2G+2G^2\right)\right]
 \ge(-2/3+2m+2m^2)\operatorname{tr}A>0.
$$
The same test applies if no list is affected. This proves assertion 2.

We show $F>17/100-L/10$ for arbitrary $R_i$. Again it suffices to use projections, now of ranks zero to three in the full space. If some $R_i=0$ then $F=0$ and $L\ge3$, as needed. If the three ranges have a common unit vector, write $R_i=P_z+Q_i$ for that vector $z$. The preceding affine estimate applies because any $z$ has the form $Sf/\|Sf\|$ by invertibility. In particular this covers $L\le2$ since codimensions add as an upper bound on the codimension of an intersection.

It remains to consider three positive ranks with $L\ge3$. Write $T'$ for the coefficient of $\alpha\beta\gamma$ in $\det(\alpha R_1+\beta R_2+\gamma R_3)$. The same trace identity as before gives
$$
 F=4\operatorname{Re}\operatorname{tr}(A_1 A_2 A_3)-\det(G)T'.
$$
We use $\operatorname{Re}\operatorname{tr}(A_1 A_2 A_3)\ge-M^3/8$. To prove this, normalize by $M$ so that each matrix is a positive contraction and reduce the trilinear expression to projections. If one projection has rank zero or three the trace is nonnegative. If one is $uu^*$ and the others are projections $V,W$, its real part is
$$
 \tfrac12 u^*((V+W)^2-(V+W))u\ge-1/8
$$
by completing the square. Finally, if all three have rank two, write them as $I-P_i$ for rank-one projections $P_i$. The real trace is then $\sum_{i<j}\operatorname{tr}(P_iP_j)-\operatorname{Re}\operatorname{tr}(P_1P_2P_3)\ge0$, since the cyclic product of absolute overlaps is at most the average of the squares of its first two factors.

* When $L=3$ the positive ranks are $(1,2,3)$ or $(2,2,2)$ up to order. For the former $T'=2-\operatorname{tr}(R_1 R_2)\le2$ in that order. For the latter, write $R_i=I-P_i$ as above. Expanding the mixed coefficient gives $T'=2-2\operatorname{Re}\operatorname{tr}(P_1P_2P_3)\le9/4$ by the projection bound. Hence $F\ge-M^3/2-(9/4)/27>-13/100$.
* When $L\ge4$, the three ranks sum to at most five and their product is at most four. By multilinearity $T'$ is a sum over one orthonormal basis vector per range of the squared absolute determinants of the triples. Each determinant has modulus at most one, so $T'\le4$. Thus $F\ge-M^3/2-4/27>-23/100$.

This proves the strict affine estimate for all projections and by convex combination for all contractions. Applying $F\le0$ gives assertion 1.

## Replay

Run `python3 -B filter.py` in this folder with assertions enabled. It checks the mixed-determinant, block-trace and Cayley–Hamilton identities by formal polynomial expansion, then checks the rational constants and quadratic signs. The final control takes $G=\operatorname{diag}(0.272,0.364,0.364)$, $f$ on the first axis and projections of ranks $(2,1,1)$ with the two lines orthogonal. Here the lower expectation hypothesis fails and (1) can have the other sign. This control tests the limitation of the averaged inequality. It does not construct a game.
