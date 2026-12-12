# Four projective inputs on each side near maximal entanglement

**Theorem.** Let $\lambda_{\max},\lambda_{\min}$ be the largest and smallest eigenvalues of either marginal of a pure two-qutrit state. Arbitrary projective measurements at four inputs on each side always admit a deterministic response in the support if
$$
\frac{\lambda_{\max}-\lambda_{\min}}{\lambda_{\max}+\lambda_{\min}}
\le\frac{1}{10000}.
$$
This includes every spectrum with $|\lambda_i-1/3|\le 1/30000$ for all $i$. A mixed state also admits a response if it has a positive-weight pure component satisfying this hypothesis. The argument leaves other spectra and general POVMs open.

Refine the measurements into orthonormal bases. Any response at the refined level descends under merging. Write the state in Schmidt coordinates and conjugate the Bob bases. Up to one common positive scalar the joint amplitudes are $a_i^* M b_j$, where the positive diagonal $M$ is the square root of the marginal scaled by $\sqrt{2/(\lambda_{\max}+\lambda_{\min})}$. Put
$$
e=1/10000,\quad s=1/100,\quad \delta=1011/100000,\quad c=9797/10000.
$$
Then $\|M^2-I\|\le e$. Thus each $3\times3$ amplitude block $K$ satisfies
$$
\|K^*K-I\|,\ \|KK^*-I\|\le e.
$$
Assume there is no response.

## Separation and forbidden rectangles

First, distinct answer slots on the same side satisfy $|u^*v|<c$ for their ordinary unit rays. For two settings use the [Round 51 pair lemma](../../round51/pair/PROOF.md) on their **steered** rays, the normalizations of $Mu,Mv$. The least marginal eigenvalue is at least $(1-e)/(3(1+e))>333/1000$. With $a=27/200$, $b=15/14$, the pair lemma still works at $g=333/1000$. Indeed, its necessary inequality is
$$
4(1-a)z^2-2abz+(2-b)^2/2-b^2\le0
$$
for $z\ge g/(1-g)$ if the absolute steered overlap is at least $(1-k)/(1+k)$, where $k=a(b-1)/(b-a)=9/874$. The quadratic and its derivative are strictly positive at the lower endpoint. This applies on either side since each has four inputs.

The distance $d(u,v)=\sqrt{1-|u^*v|^2}$ is the norm of the residual after projecting $u$ onto the line of $v$. Applying $M$ to that residual gives a candidate approximation error for $Mu$ by a multiple of $Mv$. After normalizing, the new distance is at most $\sqrt{(1+e)/(1-e)}\,d(u,v)$. Hence
$$
 d(u,v)^2 > \frac{1-e}{1+e}
 \left(1-\left(\frac{1-k}{1+k}\right)^2\right)>1-c^2.
$$
Within one input separation follows from orthogonality.

Take any two Alice slots and two Bob slots. Write their respective column matrices as $A,B$. Both have smallest singular value at least $\sqrt{1-c}$ by their two-by-two Gram matrices. In three dimensions the planes $\operatorname{ran}A$ and $\operatorname{ran}(MB)$ intersect nontrivially. Choose a unit $x$ such that $MBx$ belongs to $\operatorname{ran}A$. Then
$$
\|A^*MBx\|\ge\sqrt{1-c}\|MBx\|\ge(1-c)\sqrt{1-e}>2\delta.
$$
If all four scaled amplitudes had modulus at most $\delta$, the Frobenius norm would be at most $2\delta$. Therefore **no rectangle** of four such entries exists, including rectangles across different inputs.

## Enlarging the forbidden set

In each block we construct a stronger classical constraint that contains all its genuine zeros. Every newly forbidden entry has modulus at most $\delta$. We use three shapes.

* Keep zero or one forbidden position if that was the original count.
* Mark one allowed position as a match and forbid exactly the other four positions in its row and column.
* Mark a permutation of three matches and forbid the six other positions.

No probability is assumed to vanish merely because it is small. A response avoiding the stronger constraints would avoid all genuine zeros.

**Two genuine zeros in a row or column.** Suppose row $i$ has only column $l$ left. Then $|K_{il}|^2\ge1-e$. The off-diagonal bound on $KK^*$ shows every other entry of column $l$ has modulus at most $e/\sqrt{1-e}<2e$. Mark $(i,l)$ and forbid the rest of this row and column. If a further genuine zero $(k,j)$ lies in the complementary square, column $j$ has two zeros. Apply the transposed argument to it. Its remaining position $(h,j)$ is a second match. The two matches together have six other positions in their rows and columns, all of modulus below $\delta$. The unique remaining corner is the third match, nonzero since its row has squared norm at least $1-e$ and its two other entries have modulus at most $2e$. A starting column with two zeros works by transposition.

**Exactly two genuine zeros in separate rows and columns.** Let them be $(i,j),(k,l)$ with $t$ the remaining column. The two rows intersect only at $t$, so $|K_{it}K_{kt}|\le e$. Exchange the two zeros if necessary to have $|K_{it}|\le s$. Mark $(i,l)$, since $|K_{il}|^2\ge1-2e$. For each other row $h$,
$$
 |K_{hl}|\le\frac{e+|K_{it}||K_{ht}|}{|K_{il}|}
 \le\frac{e+s(1+e)}{\sqrt{1-2e}}<\delta.
$$
Thus the four positions surrounding the match can all be forbidden.

**Three genuine zeros in separate rows and columns.** Permute to put the zeros on the diagonal. Each row has an entry of modulus at least $\sqrt{(1-e)/2}>1/2$. Relabel so $|K_{12}|>1/2$. Rows 1 and 3 only intersect at column 2, forcing $|K_{32}|\le2e$. The norm of row 3 gives $|K_{31}|>1/2$. In the same way $|K_{21}|\le2e$, then $|K_{23}|>1/2$ and $|K_{13}|\le2e$. Mark the three large entries and forbid the rest.

## Exact obstruction for the enlarged table

The preceding rectangle argument applies to the enlarged forbidden set. In particular the matches form a partial matching of the twelve slots on either side. If two matches shared an Alice slot, the two corresponding Bob columns would both be forbidden on the other two rows of her basis, a forbidden rectangle. The reversed argument handles shared Bob slots.

[near.py](near.py) creates a formula with 1,344 variables and 10,566 clauses.

1. $E_{ij}$ marks an allowed entry after enlargement, and $S_{ij}$ marks a match. Enforce a partial matching with each match allowed and the four other entries in its block row and column forbidden.
2. Two forbidden positions in a block row or column force a match on the remaining position. Two forbidden positions in different rows and columns force a match in at least one opposite corner. These implications hold for all three shapes above. In a permutation block the two row matches cannot both use the third column.
3. For every rectangle require at least one allowed entry.
4. For each of the 81 Alice words some Bob input must have a forbidden entry against that word at every answer. Include the identical requirement with the sides reversed.
5. Take the row-major lexicographically least $E$ under permuting inputs on each side and answers within each input. This justifies comparisons between adjacent answers and between adjacent input groups. For Bob groups the columns are interleaved in each row. The prefix guards enforce a comparison so long as the preceding entries agree and may be false thereafter.

The [archive](near.rup.xz) derives the empty clause. The [Round 51 RUP checker](../../round51/frames/rup.cpp) rechecks all 137,678 additions by unit propagation. Thus even the enlarged table admits a response.

## Replay

Run `python3 -B near.py` in this directory. It checks the rational inequalities and replays the Boolean proof using a C++17 compiler and Python 3.9 or later with the standard library.

Optional regeneration via `python3 -B generate.py /tmp/near-new.rup.xz` uses the [Round 44 PySAT dependency](../../round44/requirements.txt), CaDiCaL 1.9.5 and [Round 6 trimmer](../../round6/proj13/drup2lrat.c). The search and trimmer are outside the replay.
