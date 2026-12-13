# Common Gram matrices across two and four receiving inputs

## A global exclusion by two planes

**No player's physical rays can all lie in the union of two complex planes in a counterexample.** This holds with any finite input and answer counts and any shared two-qutrit state. In particular, in the full-rank pure state reduction at 4×4, for any two distinct answers of one player there must be an input of the other player admitting a common compatible reply. This conclusion also applies when the two answers belong to the same input. If they have disjoint compatible replies at one input, then at some other input there are **at least two** common compatible replies. At four inputs, the same pair can therefore witness at most three of the [Round 62 occurrences](../../round62/coupled/PROOF.md).

Use rank-one physical effects after refinement, with zero terms removed. For the two-plane statement it is enough that each original effect have range in one of the two planes, so a refinement with this property exists. Passing to any pure vector in the support is sufficient since every positive probability for it also occurs in the original support. Use Schmidt coordinates, conjugating the party being steered from so that the steering map on its vectors is linear, $S=G^{1/2}$.

Let $p,q$ be unit normals to the two planes. Completeness gives
$$
 p^*q=\sum_j t_j(p^*b_j)(b_j^*q)=0
$$
at each input, as every product vanishes. Write $r$ for a unit vector completing $p,q$ to an orthonormal basis. For a pure state, the following more general condition suffices. Take orthonormal $q,r$ with $Sq\ne0$ such that at **each** input, a subset of physical effects in $\operatorname{span}(q,r)$ sums to
$$
 c_y qq^*+d_y rr^*,\qquad c_y>0,\quad d_y\ge 0. \tag{1}
$$
For the two-plane hypothesis, keep all $b_j$ with $b_j^*q\ne0$. These lie in $p^\perp$ and yield (1) with $c_y=1$ by the $q$ column of completeness. Use the branch with $Sq\ne0$, exchanging $p,q$ if needed. If neither survives, the state has Schmidt rank one and is a product.

Put $u=Sq$, $v=Sr$. We can choose one answer per input with nonzero steered vector $z$ so that the chosen vectors cannot be blocked. If $u,v$ are dependent, choose nonzero vectors on their common line by (1). If they are independent, write $H=\operatorname{span}(u,v)$ and seek a traceless Hermitian form $F$ on $H$ with $z^*Fz>0$ for every chosen vector. Indeed any blocking measurement compressed to $H$ would have each effect supported on the perpendicular line to one such $z$ or zero. Every nonzero compression would therefore have negative pairing with $F$, contradicting their sum $I_H$.

For explicit forms let $U=[u,v]$ on $H$, $a=u^*u$, $b=v^*v$ and $h=u^*v$. Prescribe
$$
 U^* F U=\begin{pmatrix} A & C \\ \bar C & D \end{pmatrix}.
$$
Multiplying by $(U^*U)^{-1}$ and taking traces shows tracelessness is equivalent to
$$
 b A+a D-2\operatorname{Re}(\bar h C)=0.
$$

* If $h\ne0$, take $A=2|h|^2$, $D=0$ and $C=bh$. Then each steered sum in (1) pairs with $F$ to give $2c_y|h|^2>0$.
* If $h=0$, take $A=a\epsilon$, $D=-b\epsilon$, $C=1+ik$ for real $\epsilon,k$. At $\epsilon=0$, the form on $z=su+tv$ has value $2(x-ky)$ for $x+iy=\bar s t$. Each vector with $st\ne0$ therefore forbids at most one choice of $k$ to keep this expression nonzero. Choose $k$ avoiding that finite list. At each input with any such vector the weighted average is zero by (1), so some value is positive. Choose $\epsilon>0$ sufficiently small to keep the finitely many positive choices positive. At each remaining input (1) supplies a vector on $u$, now positive as well.

The [checker](verify.py) verifies both trace identities and the difference identity for the two slopes in the orthogonal case. After substitution the polynomials have degree at most two in each real variable, so evaluation on the three-point product grid suffices.

This gives an unblocked word and thus a deterministic response. For the consequence concerning two answers, take their normalized steered rays as normals on the other side. No common reply everywhere would put that player's physical rays in the two planes. The [common Gram equation](../../round61/joint/PROOF.md) rules out a singleton common reply elsewhere when the intersection is empty at one input. This last use of Gram equality concerns the pure, rank-one reduced problem. At 4×4 all nonzero original effects in a counterexample have rank one and the state is pure by [Round 61](../../round61/slots/FILTER.md) and [Round 62](../../round62/geometry/MOMENT.md).

### How often can the same pair matter?

For same-side answers $p,q$ write $m(p,q)$ for the number of opposing inputs where their compatible reply sets are disjoint. At 4×4 count distinct directions, as in the [matching theorem](../../round61/slots/PROOF.md). We proved $m\le3$. Moreover **pairs with $m=3$ form a matching** on each side. To see this, fix $p$. At any input with at least two compatible replies to $p$, a partner $q$ would have to hit both these distinct slots. By invertibility and distinctness there is at most one such partner. Only one input can have a sole reply to $p$. Consequently the witnessing input sets for $p,q$ and $p,r$, $q\ne r$, intersect at most once. Two three-element subsets of four inputs would have at least two common elements.

If $p$ forces no reply, the stronger $\sum_{q\ne p}m(p,q)\le4$ follows. If $p$ does force a reply, every $q$ with $m(p,q)>0$ is steered perpendicular to the steered ray of $p$. The sole compatible reply is along that ray by positive completeness. Hence this particular input witnesses all such pairs, and $\sum_{q\ne p}\max(0,m(p,q)-1)\le3$ by counting the other three inputs.

## Dense blocks and real coordinates

From now on assume four inputs and four distinct directions per input on each side, with no deterministic response. Work in the [common Schmidt coordinates](../../round61/joint/PROOF.md) with Alice conjugated. A real input **with $G$** means its physical projectors and $G$ are simultaneously real in one unitary coordinate system. A common coordinate change on both sides preserves the amplitude equations. If $G$ is real then so are $S$ and $S^{-1}$. An unforced block has no row or column with three hits, where hits are zero probabilities.

**Consequences.**

1. If one unforced block has eight hits, both inputs are jointly real with $G$. With seven hits they are either jointly real with $G$ or neither input is real with $G$. In the latter case the imaginary part of $G$ in each input's real coordinates is a nonzero real skew matrix whose axis is determined by the unique opposing answer with just one hit. The axis is the direction of the slot it hits.
2. Suppose a center input with no unit-trace effect is real with $G$. An unforced block with at least five hits propagates its real coordinates to the other input if no two opposing answers hitting just one center slot hit the same slot. This works simultaneously for all opposing inputs satisfying the test. In particular they cannot all four do so by the [seven-dimensional span theorem](../../round62/geometry/MOMENT.md).
3. For a center input against two opposing inputs the previous [bound of 13 hits](../../round62/gram/PROOF.md) improves to **12** if both blocks are unforced and the three inputs are not jointly real with $G$. Even allowing forced replies, seven dense shapes fail outright and only eight shapes at 13 hits avoid the proof of reality of the center with $G$.

### Imaginary parts in a common four-row space

Let the four center directions be $a_i$ with weights $t_i>0$. The weighted columns $\sqrt{t_i}a_i$ form a coisometry. Rephase to make the unit null vector $d$ real and nonnegative, so $d_i^2=1-t_i$. Work in orthonormal coordinates making this frame real, as justified by its real Gram matrix $I-dd^T$. If there is no unit effect, all $d_i>0$. For each opposing direction $b_j$ with weight $s_j$, form the column
$$
 c_j=(d_i\sqrt{t_i s_j}\,a_i^* S b_j)_i.
$$
It sums to zero. Its zeros are exactly the hits. For the real rank-three matrix $R$ with rows $d_i\sqrt{t_i}a_i^*$,
$$
 \sum_{j\text{ in }y} c_j c_j^*=R G R^T
 \quad\text{at every opposite input }y. \tag{2}
$$
The imaginary part of (2) is zero precisely when $G$ is real. Each summand contributes a skew matrix with zero row sums.

* A double hit gives two opposite entries, hence contributes zero imaginary part.
* A single hit at $i$ contributes a multiple of the oriented triangle circulation on the three other indices. This is the unique skew direction on those indices with zero row sums. Any three different triangle circulations are independent, since each contains an edge absent from the other two.
* A column with no hits cannot contribute a nonzero multiple of just one triangle circulation. Otherwise one index would have zero imaginary products with all the rest. Its nonzero component fixes the phase and makes the entire column real.

Zero imaginary contribution means $c_j$ is real up to phase, hence so is $S b_j$ by injectivity of $R$. In an unforced block with at least five hits, either at most three columns have single hits and all others have double hits, or one has no hit and at most one has a single hit. Thus (2) gives assertion 2. With seven or eight hits neither input can have a unit effect. If it did, all double hits would have to include its unit slot since hitting two of the other three hits all three. At least three doubles would then force a triple in the transpose. At eight hits every column has a double hit. At seven there is one singleton and a nonzero imaginary sum can only be along its triangle. The missing row $i$ means $a_i^T\operatorname{Im}(G)=0$ since the weighted frame spans. Applying the same proof in the other direction gives assertion 1.

### The 13-hit count

Encode each column by the four-bit mask of its hit rows, row 0 first in the low bit. Use two lists of four masks. The [checker](verify.py) sorts columns within each list, exchanges lists, and minimizes over the 24 row permutations. No row or column may hit a whole input and no two columns share two hits. A row forcing a reply cannot force one in the second block. A column forcing a reply to a row forbids that row from forcing a reply in the other block by [Round 61](../../round61/slots/PROOF.md). Reject also zero common compatible columns for a row pair in one block and a singleton in the other. These tests leave 68 canonical shapes with at least 13 hits, all having exactly 13.

If no column has a triple hit, at least five columns have double hits, on distinct pairs. Hence no three center rays are dependent. Indeed some pair of any three shares a hit, which would then hit all three. Thus the center has no unit effect. There are at most three single-hit columns in the combined lists. If the two lists use disjoint singleton labels their imaginary sums in (2) can only agree at zero. This follows from independence of up to three triangles. If a column has no hit, there is at most one singleton in total and the no-hit rule above gives the same conclusion. If no singleton label is repeated all eight individual contributions vanish. This makes both opposing inputs real in the center coordinates.

If there is a triple, write $u$ for the one center slot outside it. Its effect has weight one and the other three rays lie in the perpendicular plane $P$. There is exactly one triple and all three double masks consist of $u$ and one of the other indices, each once, by the common-hit restriction and total of 13. Four singles remain. Write $v_i$ for a real unit normal in $P$ to the plane direction $a_i$ for $i\ne u$. Each opposing column with hit $i$ projects under steering to the line $v_i$ in $P$, except the triple which projects to zero. A double gives just this plane component and a single at $i$ has in addition a nonzero component along $a_u$. A single at $u$ is wholly in $P$.

When no single at $u$ occurs, both decompositions of the compression of $G$ to $P$ are positive sums of the three $v_i v_i^T$. These three matrices are independent. In a real linear basis taking the first two directions to the coordinate axes, the third alone has nonzero off-diagonal entry. Thus the sets of contributing lines must be identical. This excludes seven shapes. More generally if at least one list has no single at $u$, the compression is real. If also at least one list has at most one distinct plane label among its single hits, the off-diagonal vector from $a_u$ to $P$ is a complex scalar times a real direction. Rephasing $a_u$ makes $G$ real while keeping all center projectors real.

| Shape after the initial tests | Count | Conclusion |
|---|---:|---|
| No triple, singleton labels all distinct | 27 | Three inputs jointly real with $G$ |
| No triple, singleton repetitions confined to one input | 7 | Center real with $G$ |
| No triple, singleton label shared between inputs | 5 | Undecided |
| Triple, plane support mismatch | 7 | Excluded |
| Triple, real plane and at most one direction needed for the off-diagonal vector | 19 | Center real with $G$ |
| Triple, single at $u$ in both lists | 2 | Undecided |
| Triple, multiple single-hit plane labels on both lists | 1 | Undecided |

All eight shapes having no forced replies in either block occur in the first row. The other cases are necessary tests only. Run the enumeration with Python 3 and assertions enabled using the command below.

```sh
python3 -B verify.py
```
