# When ternary measurements share three zeros

Assume a 4×4 obstruction with arbitrary finite POVMs and any shared state. Work in Schmidt coordinates with one side conjugated, merge parallel rank-one terms within an input and omit zero terms. A ternary input then gives an orthonormal basis with weights one, by the square resolution of the identity. Write $G$ for the common marginal in these coordinates and $S=G^{1/2}$. Put
$$
 D=3G,\qquad U=141/8000,\qquad R=0.188,\qquad
 B=0.972,\qquad C=0.00907,\qquad s=0.036 .
$$
Decimals denote rationals. Round 60 gives $\operatorname{tr}(D-I)^2<3U$ and $\|D-I\|_{\rm op}<R$.

**Theorem.** Suppose the 3×3 joint probability table for two ternary inputs has exactly three zeros, one in each row and column. Neither of these inputs can have another such partner. Furthermore, no answer on either of these two inputs can be the source or target of a sole compatible reply at any other opposite input, even a nonternary one. All other ternary tables touching this pair have at most two zeros, in separate rows and columns.

## A lower bound affine in the marginal

In the [coverage proof](../slots/PROOF.md), let $D_y$ be the sum of all opposite effects annihilating at least one of two fixed steered rays from different inputs. For any unit $v$ with $g=v^*Gv$ we also have
$$
 \max_y v^*D_yv>C+s(3g-1). \tag{1}
$$
Use exactly the same lifted three-vector inequality (2) there with $k=C+s(3g-1)$. Its proof requires only $0<k<1$. The [checker](verify.py) verifies the contradiction on 5,920 rational boxes in $a=3g-1$ and $x$, the largest squared overlap with $v$ in the two remaining lists. It skips boxes disjoint from $x\ge g$ or $a^2\le2U$, uses the largest $k$ in a box and rounds all subtracted radicals up. It caps the lower bound on $f(g)$ at $1/4$ so $M+\max(1,3-4M)f(g)$ with that replacement is nondecreasing in $M$. The bound on $h$ there uses the least endpoint product and the least absolute values in the intervals, with zero allowed inside them.

## A cone containing directions from at most one input

Fix any unit physical direction $e$ and put $d=e^*De=1+a$, $h=De-de$. Among steered rays on the opposite party, at most one input can have a direction proportional to $e+t$ satisfying
$$
 t\perp e,\qquad \operatorname{Re}(t^*h)\ge Bd\|t\|^2. \tag{2}
$$
Here and below a steered ray on a party means an answer of that party mapped by $S$ into the other party's coordinates.

Suppose two different inputs have such rays. Write their two offsets as $m+w,m-w$ and set $M=\operatorname{Re}(m^*h)$. Averaging (2) gives
$$
 M\ge Bd(\|m\|^2+\|w\|^2).
$$
An effect annihilating $e+m+w$ or $e+m-w$ has the same quadratic form on $e+m$ and $w$. Apply (1) at $v=(e+m)/\sqrt{1+\|m\|^2}$, use $D_y\le I$ and $D-I\succeq-RI$, and multiply through by $1+\|m\|^2$. This gives
$$
 \|w\|^2>C+sa+2sM+(C-sR)\|m\|^2.
$$
Hence
$$
 C+sa+(1+C-sR)\|m\|^2 < (1/(Bd)-2s)M
 \le (1/(Bd)-2s)\,\|m\|\,\|h\| .
$$
In the decomposition along $e$, the complementary block of $D-I$ has trace $-a$ and squared Frobenius norm at least $a^2/2$. Therefore $\|h\|^2\le3U/2-3a^2/4$. The checker proves the last strict inequality impossible by bounding the quadratic discriminant strictly below zero on 79 intervals covering $[-R,R]$.

In particular an arrow from $e$ to $b$ gives $b\parallel Se$ by positive completeness, so $Sb\parallel De$ and (2) holds with $t=h/d$. An arrow from $b$ to $e$ gives $Sb\parallel e$, also in (2).

## How the three zeros fill the cones

In the two orthonormal bases $A,F$ let $K=\sqrt3 A^*S F$. In Alice coordinates $K K^*=A^*D A$, abbreviated to $D'$ here. A principal two-dimensional block with eigenvalues $v\pm l$ satisfies
$$
 6(v-1)^2+2l^2\le 3U,\qquad
 \frac{|D'_{ij}|^2}{D'_{ii}D'_{jj}}
 \le\frac{l^2}{v^2}\le\frac{3U}{2-U}<B(1-B).
$$
For the first bound keep the two-dimensional block and the remaining diagonal in the squared norm. For the second use the determinant $v^2-l^2$ and $D'_{ii}D'_{jj}\le v^2$. The last comparison follows by completing a square, checked with exact fractions.

Order rows and columns so that the nonzeros are $K_{ii},K_{i,i+1}$ with cyclic indices. Set $t_i=|K_{i,i+1}|^2/D'_{ii}$. Then
$$
 t_i(1-t_{i+1})=|D'_{i,i+1}|^2/(D'_{ii}D'_{i+1,i+1}) < B(1-B).
$$
If $1-B\le t_i\le B$ then $t_{i+1}>t_i$. If $t_i>B$ then $t_{i+1}>B$. Cycling proves either all $t_i<1-B$ or all $t_i>B$. Make the larger entries diagonal by a column permutation if needed.

Now column $i$ has direction $e_i+T e_j$ in these coordinates, with $T=K_{ji}/K_{ii}$ and $j$ the unique other nonzero row. Since those rows share only this column,
$$
 \operatorname{Re}(\overline T D'_{ji})=|K_{ii}|^2 |T|^2>B D'_{ii}|T|^2 .
$$
This puts a steered column inside every cone at Alice. Applying the same argument to $K^*$ fills all three cones at Bob. The dominant positions agree since $B(1-R)>(1-B)(1+R)$. No other input can fill any of these cones. Any two zeros in a row or column of another ternary block would leave a sole compatible answer. Three zeros without such an arrow would fill all three cones again. This proves the theorem.

The final check in `python3 -B verify.py` enumerates the 3×3 binary tables admitting a nonzero determinant term. It checks the combinatorial cases for sole replies and permutations of three zeros. A marked position represents a sole reply in either direction or a dominant match for the three-zero permutation case.
