# Two close companion pairs at arbitrary latitude

Let $u,v$ be the two repeated rays in the first four qutrit bases. In the pair of bases through $i$, let $\Delta_i\in[0,\pi/2]$ be the acute separation of the two **full** unoriented companion Bloch axes in $i^\perp$. Define $\tau_i=\tan(\Delta_i/4)$. All companion latitudes and azimuths are free. The fifth Alice measurement may be any finite POVM. Bob may use any finite number of finite POVMs.

**Theorem.** With perpendicular anchors, if $\tau_u+\tau_v\le1/8$, some deterministic Alice word survives at every shared state. Equal separations may range through $4\arctan(1/16)$ (about $14.3^\circ$). If one pair coincides, the other may range through $4\arctan(1/8)$ (about $28.5^\circ$). The earlier three-reference-basis bound corresponds to $\sin(\Delta_i/4)\le1/266$ for both pairs. [Earlier bound](../../round20/disjoint/PROOF.md)

More generally, write $t=\operatorname{tr}(G^2)$, $g_i=i^*G i$ and $D_i=\tau_i(1-g_i)$ for a trace-one marginal $G$. Every viable marginal satisfies
$$
       3t+2t^2-1\ \le\ (1+\sqrt t)^2(D_u+D_v)+4D_uD_v .              \tag{1}
$$
This retains every marginal coherence in $t$. Equation (1) also holds when the repeated rays have arbitrary mutual overlap.

## Merging the two measurements at an anchor

Pair the two qubit outcomes by their larger overlap and phase each matched pair to have inner product $\cos(\Delta_i/2)$. The two unit midpoints form an orthonormal qubit basis. To see this, the change-of-basis matrix $W$ has nonnegative diagonal $\cos(\Delta_i/2)$ and opposite-conjugate off-diagonal entries by unitarity. Then $(I+W)/\sqrt{2+2\cos(\Delta_i/2)}$ is unitary. With $\theta_i=\Delta_i/4$, the two occurrences matched to a nominal midpoint $a$ are
$$
              \cos\theta_i\,a+\sin\theta_i\,b,\qquad
              \cos\theta_i\,a-\sin\theta_i\,b .
$$
Here $b$ is its orthogonal qubit mate, up to phase. For coincident rays the choice of $b$ is immaterial. Adjoin the unchanged anchor to the two midpoints.

Refine the fifth measurement into positive rank-one terms $\omega_j f_jf_j^*$ with $\sum_j\omega_j f_jf_j^*=I$. A perfect strategy for the original measurement supplies one for the refinement by using the original outcome labels. If all words can be excluded at $G$, then $G$ is invertible, by the finite-setting rank argument (the argument uses only the resolution of $I$). For a word chosen below, let $T=G^{1/2}$. Every excluding Bob setting gives positive summands of $G$ supported on the five selected perpendiculars. Conjugating its summands by $T^{-1}$ and applying a Naimark dilation gives five orthogonal outcome bins which annihilate the five respective steered vectors. This holds for mixed shared states as well. [Conditional operators and the rank argument](../../round16/planes/PROOF.md)

Draw independently one midpoint-or-anchor outcome $a$ through $u$, one such outcome $b'$ through $v$, and one fifth ray $f$, using their Born weights $\|Ta\|^2,\|Tb'\|^2,\omega_j\|Tf_j\|^2$. Use the corresponding four matched rays and $f$ as the actual word. Identify the normalized steered nominal vectors with their isometric images in the word's dilation. Denote their projectors by $A,B,F$. Combine the first two outcome bins into the projector $P$, and the next two into $Q$. On a nominal midpoint $a$, each of the first two bins takes $Ta$ to $\pm\tau_u$ times its projection of $Tb$, using the two annihilation equations. By orthogonality of the bins,
$$
                \|P Ta\|\le\tau_u\|Tb\|.
$$
For a repeated anchor choice this left side is zero. Project the nominal steered vector onto $I-P$ and normalize, obtaining a ray with projector $A'$. Its projector distance from $A$ is at most $d_a=\tau_u\|Tb\|/\|Ta\|$, or zero on the anchor. If the projection vanishes, extend the dilation by an unused dimension and choose any unit vector in $I-P$ there. Its distance is $1\le d_a$. With $B'$ and $d_{b'}$ defined using $Q$ and the second pair, the three projectors $A',B',F$ admit an exact three-bin exclusion. The auxiliary dimensions can themselves be assigned to bins orthogonal to their chosen rays. Summing $d_a$ with the nominal weights gives $2\tau_u\sqrt{g_{a_1}g_{a_2}}\le D_u$ by AM–GM, and analogously $\mathbb E d_{b'}\le D_v$. The bounds $d_a,d_{b'}$ depend only on their own nominal choices.

## The three-ray determinant with two perturbations

For rank-one unit projectors define
$$
 S(A,B,F)=\operatorname{tr}(AB+BF+FA)+2|\operatorname{tr}(ABF)|.
$$
Exact three-bin exclusion implies $S(A',B',F)\le1$. In the Gram matrix of the three unit vectors, each pair's overlap is contributed by only one bin, since the other two bins kill one of these vectors. Replacing each off-diagonal entry of that bin's two-by-two Gram block by minus its absolute value preserves positivity. Adding the blocks gives a real positive matrix with diagonal one and off-diagonal entries $-r_{ij}$, the negatives of the absolute overlaps. Its determinant is $1-S$.

For $\xi$ a unit phase, replace $2|\operatorname{tr}(ABF)|$ by $2\operatorname{Re}(\xi\operatorname{tr}(ABF))$ to give $S_\xi$. The coefficient of $A$ in this expression is $M=B+F+\xi BF+\bar\xi FB$. Write $r=\sqrt{\operatorname{tr}(BF)}$. For any vector, the absolute contribution of the last two terms is at most $r$ times the sum of the $B$ and $F$ expectations. Thus $0\preceq M\preceq(1+r)(B+F)\preceq(1+r)^2 I$. A difference of two unit projectors at distance $d$ has positive and negative parts of trace $d$, giving $|\operatorname{tr}((A-A')M)|\le d(1+r)^2$. The coefficient bound for a change in $B$ is $(1+\sqrt{\operatorname{tr}(AF)})^2$.

Choose $\xi$ attaining $S$ for the nominal projectors and expand the bilinear difference to $(A',B')$. The mixed part has absolute value at most $4d_a d_{b'}$. The trace of $(A-A')(B-B')$ is bounded by $2d_a d_{b'}$ using the trace and operator norms. The trace of its product with $F$ is bounded by $d_a d_{b'}$ since $F$ has trace one. Therefore
$$
 S(A,B,F)\le 1 + d_a(1+\sqrt{\operatorname{tr}(BF)})^2
                + d_{b'}(1+\sqrt{\operatorname{tr}(AF)})^2
                +4d_a d_{b'} .
$$
Every nominal ensemble has mean $G$ on the original three-dimensional space. Nominal pair and triple traces are unchanged by their word-dependent dilation. Independence gives $\mathbb E\operatorname{tr}(BF)=t$, and Cauchy–Schwarz bounds the corresponding mean square root by $\sqrt t$. The mean of $S$ is at least $3t+2\operatorname{tr}(G^3)\ge3t+2t^2$, by the triangle inequality and spectral Cauchy–Schwarz. Averaging the last display proves (1).

## Uniform purity elimination

Put $s=\sqrt{t-1/3}$, so $0\le s\le1$, and $L=\tau_u+\tau_v$. The traceless part of $G$ has Frobenius norm $s$. Orthogonality of $u,v$ gives
$$
 D_u+D_v\le 2L/3+s\sqrt{\tau_u^2+\tau_v^2-L^2/3}
          \le L(2/3+5s/6).
$$
For $L\le1/8$ use $D=D_u+D_v\le1/12+5s/48$. Also $(1+\sqrt t)^2\le 5/2+11s^2/4$ by the tangent inequality for the square root at $t=1/3$. Use $4D_uD_v\le D^2$. Subtract the resulting upper bound on the right of (1) from $2/9+13s^2/3+2s^4$, its left side. Dropping the positive fourth power and bounding the negative cubic by its quadratic at $s\le1$ gives
$$
                    \frac1{144}-\frac5{18}s+\frac{8771}{2304}s^2>0 .
$$
Its leading and constant coefficients are positive and minus its discriminant is $2371/82944$. This contradiction includes the boundary. [Exact rational replay](verify.py)

## A conditional test when just one pair is close

Fix the two occurrences of $u$ and average only the midpoint outcomes through $v$ and the free outcomes. Write $R=(G^2)_{uu}/g_u$ and $J=(G^3)_{uu}/g_u$. The same proof, with $A$ fixed and $d_a=0$, gives
$$
              2R+t+2J-1\le(1+\sqrt R)^2 D_v .                       \tag{2}
$$
The mean nominal cyclic trace is $J$, the mean of the two squared overlaps involving $u$ is $R$ in each case, and $\mathbb E\sqrt{\operatorname{tr}(AF)}\le\sqrt R$. Exchanging $u,v$ gives another necessary inequality. This tests a specified complex marginal against one within-plane separation even if the other pair ranges over all separations.

## One basis near the coordinate frame in each plane

There is another all-state exclusion, with no angular separation condition, when **one** of the companion bases in each anchor plane is near its coordinate pair. Precisely, suppose that its nearer-to-coordinate ray is at Fubini–Study angle $\theta$ from the corresponding coordinate with $\tan\theta\le 1/250$, independently in each plane. The other companion basis in each plane and the fifth Alice POVM are arbitrary.

Call the two nearly coordinate settings the two parents. Choose $i=u$ or $i=v$ as the central outcome in both parents and in the remaining setting through $i$. Two selected rays are exactly $i$. The other is proportional to $i+\eta w$ with $|\eta|\le 1/250$. After steering and dilation their combined bin projects $Ti$ with norm at most $|\eta|\|Tw\|$. Merge this bin and average over the other setting and the free measurement as in the three-ray test above. With $q_i=|\eta|\sqrt{g_w/g_i}$ this requires
$$
       2(G^2)_{ii}/g_i +t+2(G^3)_{ii}/g_i-1\le q_i(1+\sqrt t)^2 .    \tag{3}
$$
Here the two unmerged ensembles both have mean $G$. Put $a=g_w$, $s=(1-a)/2$ and take $i$ with $g_i\ge s$. For $a\le1/2$ we have $q_i\le\sqrt2/250$, and $t\ge t_0=a^2+2s^2\ge1/3$. The scalar spectral moment bounds $(G^2)_{ii}/g_i\ge g_i$, $(G^3)_{ii}/g_i\ge g_i^2$ follow from Jensen's inequality on the eigenvalues. The function $t-q_i(1+\sqrt t)^2$ is increasing for $t\ge1/3$, since $1-q_i(1+\sqrt3)>0$. Substituting $t_0$ in (3) thus yields
$$
        -(a-1/2)+2(a-1/2)^2\le (1+\sqrt{t_0})^2\sqrt2/250 .
$$
For $a\le1/4$ the left side is at least $1/4$ and the right side is at most $4\sqrt2/250$, a contradiction. For $1/4\le a\le1/2$, convexity gives $t_0\le3/8$ and the right side is less than $3/200$. Thus $a\ge1/2-h$ with $h=3/200$, including the case $a>1/2$.

Now choose the nominal central outcome $w$, one of the complementary pair from each of the other two settings, and a free outcome. The two parent bins receive steered versions of $w+\eta_1 u,w+\eta_2 v$. Projecting the nominal central steered vector off their merged bin changes its projector by at most $d=(1/250)\sqrt{(1-a)/a}$. An excludable four-ray word has sum of its six squared overlaps at most three: in the dilation the sum of the four rank-one projectors is bounded above by $3I$ and has trace four, so the trace of its square is at most ten. Moving one projector changes the three terms involving it by at most $3d$. Thus the conditional Born average $L$ of the nominal six squared overlaps satisfies $L\le3+3d$.

The exact four-setting star calculation bounds the same average below by
$$
        L\ge\frac{28}{9}
          +\frac{(219/8)v+(85/2)v^2+(27/2)v^3}{9(a+g_u g_v)},
          \qquad v=a-1/2 .
$$
It uses only the three fixed coordinate projectors, the resolutions of the two complementary planes, and the free resolution of $I$. In particular its lower bound is valid for complex, nondiagonal marginals and an arbitrary finite fifth POVM. [Star average and derivation](../../round19/pairs/ENDPOINT.md) · [Original exact star proof](../../round5/rigidity4/REPORT.md)

For the polynomial check, put $x=g_u$, $y=g_v$ and $p=xy$. Dropping the nonnegative coherence terms of the star average gives $L\ge N/(a+p)$, where
$$
 N=(a+y)a+(a+x)a+a^2+(a+p)a+(a+y)(x^2+a^2)+(a+x)(a^2+y^2).
$$
Subtract the cubic in the displayed numerator from $9N-28(a+p)$. The remainder is $(19+18a)((1-a)^2/4-p)\ge0$. The verifier establishes this degree-three identity by exact interpolation after $a=1-x-y$.

For $-h\le v<0$ the displayed fraction is bounded below by $-[(219/8)h+(27/2)h^3]/[9(1/2-h)]$. For $v\ge0$ it is nonnegative. Also $3d<16/(5\cdot 250)$. These inequalities give a strict contradiction, replayed in rational arithmetic. At the exact central geometry the parents coincide and the four-setting star theorem already applies. The estimate allows the two parents to tilt independently in their different planes.
