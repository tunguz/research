# A larger all-state neighbourhood of the Fourier point

For both signs of the round-eleven phase chart, seven finite complex Bob POVMs cannot cover the Alice words anywhere in the following closed box. Its first three half-angles lie within $1/1100$ of $(4142136,3178372,4142136)/10^7$, and its fourth lies in $[1-1/1100,1]$. This is the same rational centre as the round-eleven $1/100000$ box, with each width enlarged by a factor $1000/11$. The exact Fourier point lies inside. Its first and third half-angles are $\sqrt{2}-1$ and its second is $\sqrt{3}-\sqrt{2}$, each within $10^{-7}$ of the corresponding centre entry. [Original certificates](../../../round11/order5_m6/REPORT.md)

The verifier reuses the 25 words and integer Hermitian forms from round eleven. For each triple or quadruple of words, a target form $H$ must be positive semidefinite on every eligible support for a steered effect that excludes them together. A form $C_w$ for an auxiliary word must be positive semidefinite on each of its six perpendicular planes. If a game covered all the words, those supports would give $\operatorname{tr}(HG)\ge0$ for the common setting and $\operatorname{tr}(C_wG)\ge0$ for every auxiliary word. The verifier checks $-(H+\sum C_w)\succ0$, contradicting these inequalities for any trace-one marginal $G$.

## Enclosing signs throughout a cell

For every pair of the 18 Alice rays, interval arithmetic certifies that its cross product is nonzero. For triples, a determinant interval containing zero is treated as possibly coplanar. Enumerating the choices of a selected ray in each word then gives a superset of all possible common supports on the cell. These consist of whole perpendicular planes and perpendicular lines. For a unit ray $v$, the trace and determinant of the restriction of $H$ to its perpendicular plane are $\operatorname{tr}(H)-v^*Hv$ and $v^*\operatorname{adj}(H)v$. Nonnegativity of both is equivalent to positivity on the plane. The quadratic form on a line uses the unnormalized vector $u=\overline{v\times w}$.

The checker encloses those scalars on each of the 16 corners using outward-rounded integer intervals. To extend the corner values to the cell interior, let $h_i$ be the coordinate widths. Successive one-variable linear interpolation and the sup-norm contraction of each interpolation operator give a total scalar error at most
$$
 \tfrac18\sum_i h_i^2\sup |\partial_{ii}f|.
$$
Each independent rotation angle in the CKM unitary is $2\arctan t$. The phase factor uses this angle or its reflection. Each variable enters one unitary factor whose first two angular derivatives have operator norm at most one. Since the first two half-angle derivatives have magnitude at most 2 and 4, a seed column satisfies $\|v'\|\le2$ and $\|v''\|\le8$ along each coordinate. The five phase copies preserve these bounds. Consequently $|(v^*Hv)''|\le24\|H\|_F$. A perpendicular line vector has $\|u\|\le1$, $\|u'\|\le4$, and $\|u''\|\le24$, giving $|(u^*Hu)''|\le80\|H\|_F$. The plane determinant uses the same column estimate with $\operatorname{adj}(H)$ in place of $H$.

## From forbidden subsets to seven settings

Split each sheet at the midpoints of its first two coordinates to obtain four closed cells covering it. For each cell the verifier retains only bundles with certified signs. It applies the five rotations to each forbidden subset. Rotation also conjugates the putative shared marginal, so a contradiction valid for all marginals transfers to every shift.

Any single measurement can cover only a set that contains no forbidden subset. The verifier enumerates every inclusion-maximal such set on the 25 words. An exhaustive cover search chooses an uncovered word and branches over every maximal set containing it. The recursion ends when all words are covered, seven settings are exhausted, or their combined capacity is too small. It rejects every seven-cover in all eight cells. From this directory run `python3 -B verify_capacity.py`. [Verifier](verify_capacity.py) · [Interval and cofactor checks](capacity_box.py)
