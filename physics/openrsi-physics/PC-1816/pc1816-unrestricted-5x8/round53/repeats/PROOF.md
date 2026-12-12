# Two disjoint repeated directions with a common state

**Theorem.** On a four-input party, suppose a physical unit ray occurs on inputs 1 and 2, and a second ray occurs on 3 and 4. Each of the four occurrences has effect weight at least $1/3$, meaning that a positive multiple of its unit projector with at least this coefficient occurs in a rank-one refinement. Then there is a deterministic response in the support for any two-qutrit state and any finite number of arbitrary opposing POVMs.

The rays need not be orthogonal. In particular this removes the orthogonality hypothesis of [Round 5, theorem S3](../../round5/rigidity4/REPORT.md) and lowers the required weights from one. Together with the two-overlapping-pairs result S1 in the same report, it implies that **at most one direction can repeat on four projective inputs** in any perfect nonclassical game. Indeed, two repeats with an input in common give the S1 configuration, and disjoint pairs give this theorem. Three occurrences of a single ray are already impossible by choosing that ray three times and a nonorthogonal steered answer on the fourth input.

## Coordinates and two inequalities

Use a pure component and the [steered coordinates](../../round51/geometry/PROOF.md). Singular Schmidt support gives a response. For a positive definite marginal $G$ of trace one, every input selects unit projectors with mean $G$ under its Born distribution. Assuming no classical response, each selected word is antidistinguishable. The repeated directions after steering must be orthogonal. Otherwise the word choosing both repeats twice could not be excluded, by inserting a sum of excluding effects in their inner product. Denote these orthogonal steered rays by $p,q$ and take a unit $e$ orthogonal to both. Write $P=pp^*$ and $Q=qq^*$.

Two elementary consequences of word exclusion will be used.

* A fixed unit ray $q$ and independent draws from two lists of common unnormalized mean $A$ and mass $\alpha=\operatorname{tr}A$ must satisfy
  $$
  \alpha q^*Aq+q^*A^2q\ \le\ e_2(A)
  =\big((\operatorname{tr}A)^2-\operatorname{tr}A^2\big)/2
  $$
  if every resulting triple can be excluded. This follows by averaging the [triple test](../../round51/geometry/PROOF.md#the-word-test), using the real cyclic product as a lower bound on its modulus.
* Given four independent draws of respective unnormalized means $A,A,B,B$ and masses $\alpha,\alpha,\beta,\beta$, the [exact qutrit four-state inequality C2](../../round6/rigidity_c2/REPORT.md) gives
  $$
  (\alpha\beta)^2 \ \ge\
  \operatorname{tr}(A^2)\operatorname{tr}(B^2)
  +2(\operatorname{tr}AB)^2+2\operatorname{tr}(A^2B^2)+\operatorname{tr}(ABAB).
  $$
  In C2 each of the three products of opposite absolute overlaps is squared once and each two of them are multiplied once. The squared terms give the first two terms on the right. Replacing each cross product by its real cyclic product and averaging gives the final two traces with the indicated multiplicities.

For $A=G-wP$, $B=G-zQ$ positive semidefinite and $a=e^*Ge$, the second bound implies
$$
 (\alpha\beta)^2\ge6a^4. \tag{1}
$$
Indeed $Ae=Be$ and both have expectation $a$ there. The trace $\operatorname{tr}(AB)$ includes $a^2$, two nonnegative diagonal products and squared moduli off the diagonal. Also $\operatorname{tr}(A^2B^2)=\|AB\|_F^2\ge\operatorname{tr}(ABAB)$ by Cauchy–Schwarz. The top eigenvalue of $A^{1/2}BA^{1/2}$ is at least $e^*ABAe/a=e^*B^3e/a\ge a^2$, by testing $A^{1/2}e$ and using convexity. Its squared Hilbert–Schmidt norm $\operatorname{tr}(ABAB)$ is therefore at least $a^4$. Finally each individual squared norm is at least $a^2$. With $w=z=0$, (1) gives $a<2/3$.

## What the two repeated rays cost

In the basis $(p,q,e)$ put
$$
 G=\begin{pmatrix}x&c&d\\ \bar c&y&f\\ \bar d&\bar f&a\end{pmatrix},
 \qquad s=(x+y)/2=(1-a)/2,\quad
 v^2=((x-y)/2)^2+|c|^2,\quad h=|d|^2+|f|^2,\quad R=v^2+3h/4 .
$$

The maximum mass removable along $p$ is $w_*=(p^*G^{-1}p)^{-1}$, and similarly $z_*=(q^*G^{-1}q)^{-1}$. This is the Born mass of a physical weight-one answer on the corresponding ray. With the stated weights we can remove exactly $w=w_*/3$ on both first inputs and $z=z_*/3$ on both last inputs, splitting parallel portions if needed. The remaining lists have means $A,B$ from (1). Write $W=(w+z)/2$.

Select $q$ twice and draw the first two answers from the residual lists. The triple bound reduces to
$$
 2y^2+2|c|^2+|d|^2+2|f|^2\le a(x-w).
$$
Interchanging $p,q$ gives the corresponding inequality for $B$. Summing and dividing by two yields
$$
 a(s-W)\ge2(s^2+R). \tag{2}
$$
In particular $a\ge1/2$ and $R/s\le a-1/2$.

To bound $W$ from below take the Schur complement $K$ of $a$ in $G$, with diagonal entries $x',y'$ and average $s'=s-h/(2a)>0$. Then
$$
 3W=\frac{\det K}{2}\left(\frac1{x'}+\frac1{y'}\right)
 \ge\frac{\det K}{s'}\ge s-\frac{R}{s}. \tag{3}
$$
For the second inequality, the leading two-by-two block has eigenvalues $s\pm v$, so the rank-one subtraction in the Schur complement gives
$\det K\ge s^2-v^2-(s+v)h/a$ by the adjugate formula. Subtracting $s'(s-R/s)$ from this bound gives
$$
 h\left(\frac34-\frac{s+R/s+2v}{2a}\right)\ge0.
$$
Here $s+R/s\le a/2$ and $v\le s\le a/2$.

Combining (2) and (3) gives
$$
 2s^2(a-3s)\ge(6s-a)R,\qquad
 (6s-a)W\ge s(4s-a).
$$
The first displayed coefficient on the left follows by multiplying the upper bound on $W$ minus the lower one by $3as$. Since $6s-a>0$, we have $a\ge3/5$. Now
$$
 \frac{a}{\sqrt{\alpha\beta}}\ \ge\ \frac{a}{1-W}
 \ \ge\ \frac{a(6s-a)}{6s-a-s(4s-a)}\ \ge\ \frac9{14}.
$$
The last difference after cross multiplication is $(5a-3)(12-17a)/2\ge0$. This contradicts (1) since $6\cdot9^4>14^4$.

The [integer checks](verify.py) cover the expansions and the final contradiction. The four-state inequality used here has its own [exact verifier](../../round6/rigidity_c2/verify_c2_4outcome.py). This proof does not exclude a lone repeated ray or disjoint repeats of arbitrarily small weight.
