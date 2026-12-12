# Disjoint repeated rays constrain both companion angles

Take five complex qutrit bases. Two share the ray $u$, two others share $v$, and the fifth basis $D$ is free. This is the structure of $5\times8$ type 3. Let $p=|\langle u,v\rangle|^2$. In the plane $v^\perp$, the two companion bases are orthonormal pairs. Let $c\in[1/2,1]$ be their larger squared overlap, matching the two outcomes in each pair in the order attaining $c$. At the trace-one marginal $I/3$, viability requires
$$
                      (5-3p)c\le4+2p .
$$
The same bound applies independently to the companion bases in $u^\perp$. In particular **both pairs must have $c\le4/5$ at the orthogonal endpoint $p=0$**. The high-energy outcome test below further requires **$p<1/8$**, improving Round 19's $p<2/15$. Thus **both companion pairs must have $c<34/37$** throughout the remaining type-3 domain at $I/3$. The result allows arbitrary finite Bob POVMs, and the orientation of $D$ is unrestricted. [Earlier bound on $p$](../../round19/pairs/PROOF.md) · [Incidence and exact verifier](verify.py)

If the free basis is unbiased to the axes adapted to the two repeated rays, the complete range of $p$ and all four companion rotations are excluded throughout the joint marginal and projector neighbourhood of radius $1/1440$. [Unbiased fifth-basis theorem](FOURIER.md)

## A sum over two matched pairs

Call the two matched pairs of rays $(a_j,b_j)$, $j=0,1$. Select $u$ twice, $a_j$ and $b_j$ in their respective bases, and $x\in D$. If every such word were excludable, the sum of the four-state inequality over $x$ would require
$$
        A_j+B_j+c+3\sqrt{c A_j B_j}\le3,
        \qquad A_j=|\langle a_j,u\rangle|^2,\quad B_j=|\langle b_j,u\rangle|^2 .
$$
Indeed the sum of the three squared opposite-pair products is $A_j+B_j+c$, and each of the three summed cross terms is at least $\sqrt{c A_jB_j}$ by completeness and the triangle inequality. [Four-state certificate](../../round6/rigidity_c2/REPORT.md) · [Free-basis summation](../../round19/pairs/PROOF.md)

Write $z=(I-P_v)u$. After phasing the two columns of the change-of-basis matrix so their diagonal entries are real positive, it has the form $W=sI+tJ$ with $s=\sqrt c$, $t=\sqrt{1-c}$ and $J$ skew-Hermitian and unitary. In detail, unitarity gives the off-diagonal entries opposite conjugate, of common modulus $t$. This includes $c=1$ by continuity, or simply take $W=I$. Thus the real part of $\langle z,Wz\rangle$ is $s\|z\|^2$. Expanding this inner product in the two matched bases gives
$$
       \sum_j\sqrt{A_jB_j}\ \ge\ |\langle z,Wz\rangle|\ \ge\ s(1-p).
$$
Summing the two word bounds now gives $2(1-p)+2c+3c(1-p)\le6$. The resulting upper bound $(4+2p)/(5-3p)$ increases strictly with $p$. The argument tests the relative rotation between two whole bases even when each individual companion ray stays far from both repeated rays.

An explicit robustness estimate is available without matching the repeated occurrences exactly. If the actual projectors lie within operator distance $\delta$ of the nominal five bases and $G$ is the actual trace-one marginal, put $e=6\|G-I/3\|_{\rm op}+12\delta$. For $e<1$ the same argument gives $(5-3p)c\le4+2p+144e$. Compress the conditional operators back to the nominal perpendicular planes as below. The normalized steered overlaps then differ from their nominal values by at most $e$, as in Round 19. Telescoping the six four-factor monomials in the four-state inequality adds at most $24e$ per word. There are six words in the sum. [Overlap transfer](../../round19/pairs/PROOF.md)

## A high-energy fifth outcome gives $p<1/8$

The bound holds even on the closed region $\|G-I/3\|_{\rm op}+2\delta\le1/120000$ around each nominal geometry, with arbitrary splittings of its repeated occurrences. Use the nominal rays throughout. Put $e=6\|G-I/3\|_{\rm op}+12\delta\le1/20000$. If every actual word could be excluded, every nominal shortened three-ray or four-ray word would satisfy its overlap inequality with additive errors $f=12/20000$ and $24/20000$, respectively. This follows by compressing the actual positive operators back to the nominal planes and steering by the compressed marginal separately for each word. Each normalized overlap changes by at most $e$. [Transfer theorem and constants](../../round19/pairs/PROOF.md)

For a free outcome $x$ put $A=|\langle u,x\rangle|^2$, $B=|\langle v,x\rangle|^2$. The three-ray word $(u,v,x)$ requires $p+A+B+2\sqrt{pAB}\le1+f$. Summing over all three $x$ gives $p\le(1+3f)/5$, since $\sum_x\sqrt{AB}\ge\sqrt p$. Choose one $x$ with $A+B\ge2/3$ and exchange $u,v$ if necessary so $A\ge B$. For a band $l\le p\le h$, with $l\ge1/8$, write
$$
 M=(1/3-l+f)^2/(4l),\qquad a=(2/3+\sqrt{4/9-4M})/2,\qquad b=M/a .
$$
Here $AB\le M$, $(A-B)^2\ge4/9-4M$, $A\ge a$ and $B\le b$. Let $P=I-P_v$. Work in $v^\perp$ using the normalized projections of $u$ and $x$, whose absolute overlap is $q=|\langle Pu,Px\rangle|/g$, where $g=\sqrt{(1-p)(1-B)}$. The reverse triangle inequality gives
$$
 q\ge \frac{\sqrt a-\sqrt{h B}}{\sqrt{(1-l)(1-B)}}\ge
       \frac{\sqrt a-\sqrt{h b}}{\sqrt{(1-l)(1-b)}} .
$$
The second step uses $b<h/a$, which makes the first expression decreasing in $B$. Split $[1/8,(1+3f)/5]$ at $2/15,3/20,1/6$. On all four bands the verifier proves
$$
             \sqrt A>698/1000,\qquad g>843/1000,\qquad q>16/25 .
$$
It rounds the square root in $a$ down and the one in its subtracted term in the last bound up. [Exact four-band reduction](verify.py)

Choose the qubit coordinates so the two projected rays are $(1,0)$ and $(q,v_1)$ with $v_1\ge0$. Write $(q,v_1)=((1-t^2)/(1+t^2),2t/(1+t^2))$. The $q$ bound puts $0\le t<47/100$. The two companion bases through $v$ consist of the columns $(1,H),(-\bar H,1)$ and $(1,K),(-\bar K,1)$, with division by $\sqrt{1+|H|^2}$ or $\sqrt{1+|K|^2}$ respectively. Choose the nearer outcome to $(1,0)$ first and exchange bases if necessary so $|H|\le|K|\le1$. Complex conjugation lets $\operatorname{Im}H\ge0$.

Each of the four choices $(i,j)$ of companion outcomes completes $(u,u,x)$ to a word. Their four distinct slots have opposite-pair products with common denominator $N=\sqrt{(1+|H|^2)(1+|K|^2)}$. List their numerators as follows:
$$
 U_H=(1,|H|),\quad X_H=(|q+\bar H v_1|,|v_1-Hq|),\quad
 T=(|1+\bar H K|,|H-K|),
$$
with $U_K,X_K$ defined the same way. The three numerators are
$$
  a'=\sqrt A\,T_{i\mathbin{\rm xor}j},\qquad b'=g(U_H)_i(X_K)_j,\qquad
  c'=g(X_H)_i(U_K)_j .
$$
If $u$ or $x$ coincides with another ray, the measurement can simply have an empty bin for a duplicate slot and the same test applies. The necessary four-state bound with propagated error requires
$$
  2500(a'^2+b'^2+c'^2+a'b'+b'c'+c'a')\le2503N^2
$$
for all four choices. The score increases in all its nonnegative arguments, so the universal lower bounds for $\sqrt A,g$ suffice.

The checker subdivides $(\operatorname{Re}H,\operatorname{Im}H,\operatorname{Re}K,\operatorname{Im}K,t)$, starting with the full closed product of the parameter intervals. It discards boxes violating $|H|\le|K|\le1$; otherwise it tries all four pairs. Every arithmetic interval is rounded outwards on a $2^{-20}$ grid, complex moduli use lower integer square roots, and $N^2$ is bounded above. The largest weighted side is bisected if needed. All **357,258** closed leaves pass, with maximum depth 39. All pre-comparison products fit in signed 64-bit integers (the real and imaginary chart coordinates have magnitude at most one). Since $p\ge1/8$ would require this chart to contain a feasible point, the bound follows. [Integer interval checker](qubit_boxes.cpp)

## At all shared states when both pairs approach coincident bases

More generally, suppose every labeled Alice basis is matched, outcome by outcome, to one of **three complete orthonormal reference bases**, with maximum projector operator distance $\delta\le1/266$. Then some word survives every finite Bob POVM **at every shared state**, with arbitrary complex marginal. This also holds for any finite number of Alice bases and for independent movements of individual occurrences. An unused reference basis can be included when fewer than three are needed.

For type 3 choose as reference bases the two midpoint bases and $D$. In each companion plane the midpoint rays, phased as above, are the columns of $(I+W)/\sqrt{2+2s}$ in the first basis. These are orthonormal since $W+W^*=2sI$, and have squared overlap $(1+s)/2$ with each corresponding original ray. The shared ray itself stays fixed. Consequently if for **both** companion pairs $\sqrt c\ge1-2/266^2$, all states fail for every choice of $p$ and $D$.

To see the general result, choose a triple of rays $(a,b,c)$, one from each reference basis. Select the matched outcome in each actual basis. An excluding Bob setting would decompose $G$ as a sum of positive conditional operators, each annihilating its actual selected ray. Compress each operator $X$ to the nominal perpendicular plane with projector $Q$. The difference $X-QXQ$ has operator norm at most $2\delta\operatorname{tr}X$ since the actual selected projector annihilates $X$ and $X-QXQ=(I-Q)X+QX(I-Q)$. The compressed summands therefore decompose $G_w$ with $\|G_w-G\|_{\rm op}\le e=2\delta$ and annihilate the nominal triple, grouping by reference basis. The effective matrix can depend on the word.

In this triple write $q_i=\langle i,Gi\rangle$, $d_{ij}=|\langle i,Gj\rangle|$ and
$$
        F(G)=\sum_{\rm cyclic}d_{ij}^2q_k+2d_{ab}d_{bc}d_{ca}-q_aq_bq_c .
$$
The nominal decomposition requires $F(G_w)\le0$ by the homogeneous three-ray inequality. This holds at singular matrices as well: if a diagonal factor vanishes its row and column do too. Otherwise use the normalized states $G_w^{1/2}i/\sqrt{q_i(G_w)}$ on the support of $G_w$. [Three-ray inequality](../../round18/transversals/PROOF.md)

Sum over the 27 triples of complete bases and set $t=\operatorname{tr}G^2\ge1/3$. The squared terms each sum to $t$, the diagonal product sums to one, and the absolute cyclic product has sum at least $\operatorname{tr}G^3$ by completeness. Since $\operatorname{tr}G^3\ge t^2$ by Cauchy–Schwarz with $\operatorname{tr}G=1$, this gives $\sum_w F(G)\ge3t+2t^2-1$.

Every factor in $F$ changes by at most $e$ upon replacing $G$ with the respective $G_w$. For a product of three nonnegative factors its change in magnitude is at most $e$ times the sum of their pair products, plus $e^2$ times their sum, plus $e^3$. The following table bounds these sums over triples, separately for each monomial.

| Monomial at $G$ | Pair products | Single factors |
|---|---:|---:|
| $q_aq_bq_c$ | $9$ | $27$ |
| Each $d_{ij}^2q_k$ | $3t+6\sqrt t$ | $9+18\sqrt t$ |
| Each $d_{ab}d_{bc}d_{ca}$ | $9t$ | $27\sqrt t$ |

For example $\sum_{ij}d_{ij}^2=t$, $\sum_{ij}d_{ij}\le3\sqrt t$, and $\sum_{ijk}d_{ij}d_{jk}\le3t$ by Cauchy–Schwarz on the full triple sum. With the indicated multiplicities the total error is at most
$$
 e(9+27t+18\sqrt t)+e^2(54+108\sqrt t)+162e^3 .
$$
Use $\sqrt t\le t+1/4$. Subtracting the resulting bound from $3t+2t^2-1$ gives a quadratic in $t-1/3$ with strictly positive coefficients at $e=1/133$. The constant coefficient is $53077/42347466$. The error bound increases with $e$, so the contradiction holds throughout the closed ball. [Exact polynomial check](verify.py)
