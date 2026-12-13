# Four outcomes, a unit effect, and a phase test

Consider a four-input party Alice, with Bob also on four inputs of four directions each. Work after the [rank-one reduction](../../round61/slots/FILTER.md). Use the positive effect weights and common state of the [amplitude formulation](../../round61/joint/PROOF.md). Let $p$ denote a unit Alice ray steered onto Bob. A hit means $p$ is perpendicular to a physical Bob ray. If all Alice words are blocked, take independent draws with the actual Born probabilities. For a triple write
$$
 f=x+y+z+2\sqrt{xyz}
$$
for its squared steered overlaps $x,y,z$. Call a word robust at margin $e$ if all four triples have $f>1+e$.

**Result.** A rank-one qutrit measurement with four directions has a real gauge, meaning that in some unitary coordinates its four physical directions have real representatives. Fix any such coordinates for each Bob input separately. Designate one physical direction $b_0$ of each input, and set
$$
 m=\max_{1\le j\le3}|b_0^* b_j|.
$$
For an Alice answer hitting $b_0$, choose real orthonormal axes in $b_0^\perp$ and write its steered vector $p_0$ there as $(z_1,z_2)$. Define
$$
 \delta=2|\operatorname{Im}(\overline z_1 z_2)| .
$$
This quantity is independent of phase and of the chosen real axes in the plane. If the input blocks a robust word at margin $e>0$, exactly one chosen Alice answer hits $b_0$, and that answer satisfies
$$
 \boxed{\delta+4\delta^2+23m>e.} \tag{1}
$$
Consequently, in an obstruction both parties must admit the following.

* The [stronger robust comparison](../gram/PROOF.md) gives a blocker and pin satisfying (1) for $e=3/1000$. Thus the strategy is impossible if each Bob input has a designated direction with $m\le 1/16000$ and every Alice pin there has $\delta\le1/700$. The choices are independent at different inputs. If the designated slot has physical weight one, $m=0$ and (1) requires $\delta>1/340$ at that blocker. When all four inputs have such a slot and all their pins are real in the respective gauges, this excludes the entire class.
* The words passing (1) for $e=1/500000$ at **every blocker** include a set with probability above $0.084$ and sum of physical trace products above five. In particular there are at least six distinct such words. A blocker with a designated weight-one slot must then have $\delta>1/500100$ on the corresponding pin.
* The independent comparison below gives a blocker with (1) at $e=1/8000$ without the newer archives. The phase test has no dependence on the Schmidt spectrum beyond the existence of a robust word.

## Geometric proof

The matrix with columns $\sqrt{t_j}b_j$ has orthonormal rows by the resolution of the identity. Rephase the columns so its one-dimensional kernel has a real generator. Its rows and a real orthonormal basis of the same row space are related by a unitary matrix. This gives the claimed gauge. If $t_0=1$, the other three directions are in $b_0^\perp$ by positive completeness.

For a robust word every blocker uses all four positions privately by the [three-ray inequality](../../round60/four/PROOF.md#from-purity-to-spanning). With four slots there is exactly one hit per chosen answer and per slot. Label the word so $p_i$ hits $b_i$. Project $b_i$, for $i=1,2,3$, into $b_0^\perp$ and normalize to obtain real unit vectors $d_i$. Each is defined by within-input distinctness. The three projected vectors resolve the identity in this real plane with weights $t_i\|\Pi b_i\|^2$ for the plane projection $\Pi$. Hence their real orthogonal complements $u_i$ do as well, by rotating the plane.

For $i>0$ let $q_i$ be $p_i$ orthogonally projected into $d_i^\perp$ and normalized. Since $p_i\perp b_i$, $|p_i^*d_i|\le |b_i^* b_0|\le m<1$, giving $\|q_i-p_i\|\le\sqrt2 m$. Thus
$$
 q_i=r_i u_i+c_i b_0,\qquad r_i\ge0,
$$
after applying the same phase to $p_i,q_i$. The $c_i$ may be complex. First replace the pin $p_0$ by any real unit direction $a$ in the plane. Write $u_i=(A_i,B_i)$ relative to $a$ and its real perpendicular, choosing signs so $A_i\ge0$. If an $A_i$ vanishes then $q_i\perp a$ and every triple containing this pair qualifies by Bessel's inequality. Otherwise some pair $i,j$ has $u_i^T u_j\le0$. In fact if $s_i$ denotes its positive frame weight, then for every $i$ the resolution of identity gives $\sum_j s_j (u_i^T u_j) B_j=B_i$. If all pairwise inner products were positive, divide this equation by its counterpart for $A_i$. Each $B_i/A_i$ would be a strictly positive weighted average of all three ratios, impossible at the maximum unless all are equal. Equal ratios contradict spanning.

For this pair, $B_i B_j\le-A_i A_j$. Put $v_i=r_i A_i$ and likewise for $j$. Then
$$
 |q_i^*q_j|\le r_i r_j |B_i B_j|-v_i v_j+|c_i c_j|
 \le\sqrt{(1-v_i^2)(1-v_j^2)}-v_i v_j .
$$
This is exactly $f\le1$ for the triple $a,q_i,q_j$.

Now take $a$ to be the leading eigenvector of the real symmetric matrix $\operatorname{Re}(p_0p_0^*)$ on the plane. It has trace one and determinant $\delta^2/4$, so its smaller eigenvalue is $d=(1-\sqrt{1-\delta^2})/2\le\delta^2/2$. The actual pin gives squared overlaps $r_i^2((1-d)A_i^2+d B_i^2)$, differing from $v_i^2$ by at most $d$. The product of the two absolute overlaps increases by at most $d+\sqrt{d(1-d)}$. Indeed for the unit two-vectors $(|A_i|,|B_i|)$ and $(|A_j|,|B_j|)$, the square of the normalized overlap product is
$$
 ((1-d)|A_i A_j|+d|B_i B_j|)^2
 +d(1-d)(|A_i B_j|-|A_j B_i|)^2 .
$$
The determinant in the second term has modulus at most one. Multiplying back by $r_i r_j\le1$ proves the estimate. Thus $f$ rises by at most $4d+2\sqrt{d(1-d)}\le\delta+4\delta^2$. Finally returning to $p_i,p_j$ changes the three absolute overlaps by at most $\sqrt2 m,\sqrt2 m,2\sqrt2 m$. The function of these three moduli has partial derivatives bounded by four on the unit cube. This costs at most $16\sqrt2 m\le23m$, proving (1).

## Quantitative triple margins from exact certificates

Here the opposite party can have any finite measurements. We use the [Round 61 branch comparison](../../round61/selection/PROOF.md) with its original integer archives. Replace the branch convention so branch 1 now includes any word with some $f\le 1+e$, choosing such a triple as $012$, with $0<e\le1/1000$. Branch 0 remains inside the old branch 0. The only newly signed terms are the local factors C, D, K on branch 1. Full permutation averages keep the same unconditional expectations. In Round 61 notation, with $s=x+y+z$ and $p=\sqrt{xyz}$, the possibly negative factors satisfy
$$
 C=3(1-s)\ge-3e,\quad
 D=27((1-s)^2-4p^2)\ge-14e,\quad
 K=9(1-s)-2T_3\ge-9e .
$$
Indeed $|T_3|\le9p$. By AM–GM, $27p^2\le s^3\le(1.001-2p)^3$, giving $p<7/54$. Only when $s+2p>1$ can $D$ be negative, and then $-D\le 108pe$.

To bound the squared multiplier polynomials tightly, write the six overlap variables as $y_{ij}=3|p_i^*p_j|^2-1$. On the distinguished triple the three squared overlaps lie in the nonnegative simplex with sum at most $1.001$. On the other three edges they lie in the unit cube cut by sum at most two, since blockability gives $\sum_i p_i p_i^*\preceq3I$. This cut cube has seven vertices, all binary, since two fractional coordinates can be varied in opposite directions and one alone cannot be forced by the integer sum. Use the $4\cdot7$ product vertices, transformed to $y$ coordinates.

Each multiplier $Q$ of C, D, K has degree at most three. For each monomial replace its factors by evaluations on different members of three independent samples from these vertices and average over the six assignments, padding missing factors by ones. Use the same samples for all monomials. The resulting polarized polynomial has expectation $Q(y)$ when the vertex distribution has mean $y$. By Jensen, its expected square bounds $Q(y)^2$ from above. Take the weighted sum over all multiplier columns and the average over the six triple permutations. The maximum over 4,060 vertex multisets is an upper bound, computable using only integers with a common denominator. This preserves correlations between the different multipliers.

The [checker](verify.py) replays the three archives. After dividing by the original normalization $24d_{\rm cert}^2$, the loss in the probability lower bound is at most the table coefficient times $e$.

| Range of $3\operatorname{tr}G^2-1$ used | Loss coefficient | Upper factor $c$ for one word |
|---|---:|---:|
| 0 to 0.004 | 673 | 0.354 |
| 0.004 to 0.010 | 685 | 0.36452 |
| 0.010 to 0.017625 | 758 | 0.375 |

For $e=1/8000$ this leaves probability strictly above $0.002$. For $e=1/500000$ it leaves probability above both $0.084$ and $5c^4$. The bound $\Pr(w)\le c^4\prod_{i\in w}t_i$ follows by the same trace estimate and arithmetic–geometric mean as in Round 61. Also run `sh ../gram/verify.sh` for the stronger $3/1000$ margin. The checker verifies each $c$ directly against the right endpoint of its range.

Run `python3 -B verify.py` in this folder, with the [Round 60 prerequisites](../../round60/stronger/replay.sh) as in Round 61. Also run `sh ../gram/verify.sh` for the stronger $3/1000$ margin.
