# Four inputs against at most three answers per input

**Theorem.** Let Alice hold a qutrit and have four inputs with arbitrary finite POVMs. Bob can have any finite number of inputs, in any dimension, with at most three nonzero effects at each input. If Alice's marginal is $I/3$, there is a deterministic response in the support. In particular this covers all projective measurements on Bob's qutrit. The same proof works for $\|3G-I\|_{\rm op}\le 10^{-6}$ with $G$ Alice's marginal.

The number of **answers**, as opposed to the number of inputs, matters here. A measurement with four nonzero effects can exclude four rays without excluding any of their triples. This is exactly the distinction needed by [the four mutually unbiased bases](../../round51/geometry/PROOF.md). The result therefore does not prove a general four-input exclusion.

## Reduction to one triple in every word

Take the actual conditional states on Alice's space, $F_{yb}=\operatorname{tr}_B[(I\otimes B_{yb})\rho]$. At each input they sum to $G$, even for a mixed state. Set $M_{yb}=G^{-1/2}F_{yb}G^{-1/2}$, with zero terms discarded. They form POVMs. Refine Alice to rank one. An outcome with effect $tuu^*$ has probability $w=t u^*Gu$ and normalized steered direction $p=G^{1/2}u/\sqrt{u^*Gu}$. Its joint probabilities are $w p^*M_{yb}p$. Each Alice list has mean projector $G$ with these weights.

Choose one such answer at each Alice input, called a word. If there is no response, some Bob input has every answer forbidden by the word. Assign each effect to one selected ray it annihilates. There are at most three such rays, so we may complete the assignment to **three distinct input positions** by adding unused positions. Those three unit rays can be excluded by a POVM. As in the [triple inequality](../../round51/geometry/PROOF.md#the-word-test), for their three squared overlaps $a,b,c$ this implies
$$
 a+b+c+2\sqrt{abc}\le 1.
$$
Indeed the Gram matrix of the three rays is a sum of positive semidefinite matrices each missing one row and column. Each off-diagonal pair can occur in only one of the three summands after merging the assigned effects. Replacing it by minus its modulus retains positivity. Take the determinant of the sum. This argument works with any ranks and also with coincident directions.

## Polynomial test

Draw a word independently using Alice's probabilities. Choose any qualifying triple and move it to positions $0,1,2$, leaving the other ray at position 3. Finally permute the triple uniformly and conjugate the whole word with probability $1/2$. Write $E$ for the expectation after these operations. No independence is assumed after relabeling.

Put $h_{ij}=3p_i^*p_j$ including $h_{ii}=3$. The matrix has determinant zero. A directed edge $ij$ represents $h_{ij}$, and a string represents a product. A reversed edge is its complex conjugate. Every degree-$d$ monomial has modulus at most $3^d$. Put $u=h_{01}h_{10}$, $v=h_{02}h_{20}$ and $w=h_{12}h_{21}$. The triple test makes all three multipliers nonnegative,
$$
 A=1,\qquad C=9-u-v-w,\qquad D=9C^2-4uvw.
$$

For a polynomial $f$ let $[f]$ be the **sum**, without division, of its images under all 24 permutations and both conjugations. For any monomial $m$ with exactly one incoming edge $ji$ and one outgoing edge $ik$ at $i$, let $m'$ replace those two factors by $h_{jk}$. If $j=k$, the replacement is 3. Then
$$
 E\big([m-m']\big)=0
$$
at $G=I/3$. The full symmetrization undoes the dependence on which triple was chosen. Before relabeling the conditional mean of $h_{ji}h_{ik}$ given the other three rays is $9p_j^*G p_k=h_{jk}$. For general $G$ the same calculation bounds $|E([m-m'])|$ by $48\cdot3^{d-1}\|3G-I\|_{\rm op}$. Only these fully symmetrized contractions use independence.

The [certificate](certificate.json.gz) gives integer polynomials whose verification needs no solver. The [checker](verify.py) forms
$$
 R=\sum_{b\in\{A,C,D\}} b\sum_t |f_{bt}|^2
    -\sum_m z_m[m-m']-\det(h)\sum_n d_n n.
$$
Here $f_{bt}$ have real integer coefficients, and $z_m,d_n$ are signed integers. The final sum is written with $n$ ranging over monomials. All terms have degree at most 12. The file stores the three lists as `squares`, `contractions` and `determinants`. In an entry of `squares`, a row of pairs of an edge string and a coefficient specifies one polynomial before taking its modulus squared. The empty string represents one. The scale `den` is informational, with the final polynomial in units of `den` squared.

Collect the terms of $R$ **only** up to permutations of the triple and conjugation, which preserve $E$. For the stored certificate, the constant and the absolute expectation bound for every other term combined are
$$
 -829915796217105311536210,\qquad
 93946641131946522249.
$$
On the other hand the weighted sum of squares is nonnegative, the determinant terms vanish and the contraction errors give
$$
 E(R)\ge-737475192281642704785225252864\,\|3G-I\|_{\rm op}.
$$
These estimates contradict each other under the theorem's hypothesis. Thus some word has no qualifying triple. For this word one can select a compatible Bob answer independently at every input. The resulting deterministic response descends from the refinement.

## How the certificate was found

I used a numerical moment relaxation with a distinguished triple. Monomials of degree at most six with the same phase change under rephasing the four rays can be grouped into Gram matrices. The same construction with degrees five and three gives the two matrices localized by $C$ and $D$. I imposed the determinant and conditional mean equations, then searched for a separating combination. Factoring the numerical positive matrices and rounding the factors gives the integer rows. The remaining polynomial need not vanish exactly. The absolute tail bound above is why solver tolerance, conditioning, any omitted monomials and the numerical matrix factorizations cannot affect the proof.

Run `python3 -B verify.py` in this folder. Python 3.9 or newer with the standard library is sufficient.
