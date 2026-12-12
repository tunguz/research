# Restrictions on selected triples

In a [full refinement](../../round43/COARSE.md), choose three answers per input on each side. A block is the resulting $3\times3$ probability table at one pair of inputs. A zero forbids that pair of answers. A classical response selects one answer per input on each side and avoids every zero. Existence on any selection gives a response on the original support. This argument places no completeness requirement on a selected triple.

Here are necessary conditions for a two-qutrit advantage, with all shared states and arbitrary finite POVMs allowed. Pass to a pure component and rank-one refinement as in the [full-rank reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover). A singular marginal already gives a classical response. The directions at each input span $\mathbb C^3$, so independent triples exist.

* At **$6\times7$**, every selection, even a dependent one, has a block with at least two zeros. In particular at maximal entanglement with projective measurements there must be a ray shared across the two parties after identifying the conjugate spaces. For two orthonormal bases with no common ray, two zeros in the same row or column are impossible. Two zeros in distinct rows and columns leave the two rows with at most one common nonzero position, hence with none by orthogonality. This again forces a common ray.
* At **$5\times8$** and **$4\times11$**, every selection of independent triples has at least two distinct blocks with at least two zeros each.
* At **$4\times4$**, take any selection of independent triples. Mark a block if one row or column has at least two zeros. There must be at least three marked blocks or two marked blocks with neither input in common. In particular if there are exactly two marked blocks, they must be disjoint as pairs of inputs.

These conditions leave other patterns open. A marked block of selected answers does not imply that a physical measurement had only three outcomes.

For the larger [projective maximal-entanglement exclusion through four against eight](PROJECTIVE.md) we also use same-party orthogonality.

## Six against seven

Suppose at most one zero occurs in each block. This part is purely combinatorial. Add zeros in blank blocks until every block has exactly one, preserving the absence of a classical response. Denote the forbidden Alice and Bob labels by $A_{xy}$ and $B_{yx}$, each in $\{0,1,2\}$.

Bob input $y$ blocks an Alice word $w$ exactly if the set
$$
\{ B_{yx}: w_x=A_{xy}\}
$$
contains all three labels. If there is no response, the seven Bob inputs must cover all $729$ words. The analogous statement with Alice and Bob exchanged is equivalent. If a row of $B$ omits a label it blocks no Alice words, so we can replace it with any surjective row. Now do the same for $A$ using the exchanged statement. Changing these Alice labels preserves surjectivity of $B$. Thus it suffices to rule out surjections on both sides. Independent permutations of the three labels at each input leave 90 possible Bob partitions of six inputs and 301 possible Alice partitions of seven inputs.

When $c_i$ coordinates of a Bob row are assigned label $i$, the number of words that row blocks is $\prod_i(3^{c_i}-2^{c_i})$. The three multiplicities up to permutation are $(2,2,2),(1,2,3),(1,1,4)$, with coverage $125,95,65$. If there are $q$ rows of the second type and $r$ of the third, then $7\cdot125-30q-60r\ge729$, so $q+2r\le4$.

[single.cpp](single.cpp) enumerates the Bob rows in the order of types $95,65,125$, sorting within each type. It takes the lexicographically first representative under permutations of the six Alice inputs. Within one type it suffices to test prefixes under the permutations preserving the completed types as multisets. If a sorted transformed prefix is smaller, extending and sorting can only decrease the same prefix. The table gives the number of resulting multisets.

| $q$ | $r$ | Multisets | After single-coordinate tests | Surviving assignments of the first three rows of $A$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 313 | 313 | 0 |
| 1 | 0 | 3,408 | 3,408 | 4,500 |
| 2 | 0 | 30,916 | 30,916 | 0 |
| 3 | 0 | 163,111 | 112,695 | 0 |
| 4 | 0 | 569,103 | 19,661 | 0 |
| 0 | 1 | 1,042 | 1,042 | 0 |
| 1 | 1 | 14,979 | 9,954 | 0 |
| 2 | 1 | 119,460 | 478 | 0 |
| 0 | 2 | 2,362 | 0 | 0 |

For each partially assigned $A$ and each choice of answers on its $d$ assigned rows, let $H_y$ be the set of Bob labels already hit at $y$ and let $u_{yi}$ count the remaining coordinates with $B_{yx}=i$. The necessary inequality is
$$
\sum_y\prod_i\left(3^{u_{yi}}-\mathbf1_{i\notin H_y}2^{u_{yi}}\right)\ge3^{6-d}.
$$
Each term counts the completions blocked by $y$, independently of all future Alice label assignments. The program filters the 301 choices of each row individually this way, orders the rows by surviving list size, and imposes the same test at each extension on all $3^d$ answer prefixes. All **904,694** Bob multisets fail by depth four.

## One exceptional block at five against eight

Suppose that at $5\times8$ every block except one has at most one zero. Choose the exceptional pair as the distinguished Alice and Bob inputs. Their selected triples are independent. Their amplitude matrix is a product of invertible matrices, so the expansion of its determinant contains a nonzero permutation term. Keep only these three matched entries allowed at this pair. Relabel the answers so matching requires the same label $t$ on both sides. As above, complete each remaining block to exactly one zero. These operations can only remove classical responses.

Call the remaining four Alice and seven Bob inputs ordinary. At every ordinary input use label zero for its answer in the zero against the opposite distinguished input. Write $p_i$ for the distinguished Bob label in the zero against ordinary Alice input $i$, and $q_j$ for the distinguished Alice label in the zero against ordinary Bob input $j$. For a fixed $t$, the ordinary Alice domains are
$$
D_i(t)=\{0,1,2\}\setminus\{0:p_i=t\},
$$
and the ordinary Bob domains have the same form with $q_j$. Write $d_i=|D_i(t)|$.

As in the six-input proof we may assume each ordinary input uses both labels 1 and 2 among its forbidden pairs against the ordinary opposite inputs. Otherwise that input blocks no words in the full table, so its own forbidden labels at ordinary pairs can be changed without affecting the obstruction. This preserves the distinguished pairs and the opposite labels. The two nonzero labels remain interchangeable. There are 25 choices for a Bob row $B_j$ of length four and 966 choices for an Alice row $A_i$ of length seven.

Fix $t$. A Bob row $j$ can block at most
$$
\prod_{b=0}^2\left(
\prod_{i:B_{ji}=b}d_i
-\mathbf1_{b\text{ still required}}\prod_{i:B_{ji}=b}(d_i-1)
\right)
$$
ordinary Alice words. Initially every Bob label is required except zero when $q_j=t$. In each factor every coordinate has at most one hitting answer. If the hitting answer is unavailable the upper bound is still safe. Summing over $j$ must give at least $\prod_i d_i$.

[one.cpp](one.cpp) orders the three labels of the distinguished pair by the multiplicities $(\#\{i:p_i=t\},\#\{j:q_j=t\})$. It sorts ordinary inputs by the corresponding distinguished label and sorts the ordinary Bob rows within each equal label. This gives **96** initial multiplicity patterns. At each partial choice of Bob rows, the checker uses the largest remaining contribution separately at each $t$. Exactly **308,395** full lists of Bob rows pass the three initial inequalities.

Finally fix the first ordinary Alice row $A_i$ and each answer $z\in D_i(t)$. Omit coordinate $i$ from the products and drop the requirement for label $B_{ji}$ whenever $A_{ij}=z$. The same inequality must hold on the remaining three coordinates for every allowed $(t,z)$. None of the 308,395 lists admits any first row satisfying these counts.

### Four against eleven

The one-exception argument at $4\times11$ is shorter. With one arbitrary block, again reduce it to a matching. Every entirely ordinary Bob input blocks at most five of the 81 words by the multiplicity formula for $(1,1,2)$. At the distinguished Bob input the three ordinary Alice inputs each have one forbidden pair. For a fixed distinguished Alice choice $t$, the matching leaves only label $t$ to hit there. If $c_t$ of the three ordinary inputs target it, at most $27-3^{3-c_t}2^{c_t}$ words with this fixed choice are blocked. Summing over $t$ gives at most 27, since $\sum c_t=3$ and the increments are decreasing. Thus all eleven inputs block at most $10\cdot5+27=77<81$ words.

## Four against four

Use Alice rays and Bob's conditional rays on Alice, so zeros are perpendicularities. Within a selected triple every two directions are distinct. Because the triple spans, each block has a nonzero entry in each row and column. If four entries in a rectangle are zero, the two row rays or the two column rays must be parallel. Otherwise two linearly independent rays would have two independent common perpendiculars. Parallel rays must have identical support on the opposite side.

If all marks can be confined to two blocks with a common input, exchange sides and permute inputs so the only possible marks are at $(0,0),(0,1)$. [four.py](four.py) reconstructs a Boolean formula with 1,236 variables and 10,410 clauses.

1. True entries of $E$ represent nonzero probabilities. Every row and column of a block contains a true entry. Outside the two indicated blocks any two positions in one row or column include at least one true entry.
2. A variable for each pair of slots in different inputs on the same side implies identical support. Every zero rectangle forces at least one such variable on its row or column pair. Actual parallelisms suffice to set these variables. No converse or transitivity is required.
3. For each of the 81 words on each side some opposite input must block that word, with at least one zero against each of its answers.
4. Choose the row-major lexicographically least $E$ under the remaining symmetries. This permits ordering adjacent answers in each input and adjacent inputs within the classes $\{0\},\{1,2,3\}$ for Alice and $\{0,1\},\{2,3\}$ for Bob. The comparison of Bob input groups interleaves their three columns in each row. Prefix variables are forced while the compared strings agree and can be false after the first difference.

The archived [proof](four.rup.xz) derives the empty clause. [rup.cpp](rup.cpp) rechecks all 483,822 additions by reverse unit propagation, temporarily assuming the negation of each proposed clause and requiring a conflict. Deletions merely discard available premises. The checker needs no SAT solver.

## Replay

Use Python 3.9 or later with the standard library and a C++17 compiler.

```sh
cd round51/frames
./verify.sh
```

The optional [generator](generate.py) uses the [Round 44 PySAT dependency](../../round44/requirements.txt), CaDiCaL 1.9.5 and the [Round 6 trimmer](../../round6/proj13/drup2lrat.c). To create a separate proof file run `python3 -B generate.py /tmp/four-new.rup.xz`. The trimmer and SAT search are outside the replay.
