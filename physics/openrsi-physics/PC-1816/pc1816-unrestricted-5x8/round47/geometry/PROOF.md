# One forbidden pair per block

**Theorem.** In any finite two-player game of question product below 45,
select three answers per input. If each pair of inputs has at most one
forbidden pair among these answers, there is a perfect deterministic
response. There is **no restriction on the total number of forbidden
partners of any answer**. This is a purely combinatorial result.

In particular, a two-qutrit strategy beating 45 would require **at least
two zeros in a single input block for every choice of three active
slots per input** in a full rank-one refinement. With singular marginal
a classical response already exists by the
[small-rank argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover).
With full marginal rank the slots at each input span, so any such triples
can be used here. Choosing a positive cell on the refinement gives a
positive cell on the original support.

A second consequence below handles more general blocks at maximal
entanglement. Both arguments use the [exact verifier](verify.py) and
[finite search](single.cpp). Run `python3 -B verify.py` here with a
C++17 compiler. The verifier uses no external data or numerical solver.

## Singleton blocks

Write $m\le n$ for the numbers of inputs. Fill missing forbidden cells
arbitrarily to give exactly one per input pair. A solution to this
harder problem suffices. Pick independent uniform labels at the $m$
Alice inputs. At a particular Bob input, let $d_0,d_1,d_2$ count the
Alice inputs whose forbidden cell names each Bob answer. The three
sets of Alice inputs are disjoint. The probability of killing every
answer there is therefore
$$
 \prod_{j=0}^2 (1-(2/3)^{d_j}),\qquad \sum d_j=m.
$$
We need avoid all such events. Maximizing each term and summing gives
the first column of bounds. The last column concerns the variant below.

| $m$ | Largest $n$ | Singleton blocks | With one short pair |
|---:|---:|---:|---:|
| 1, 2 | 44, 22 | 0 | 0 |
| 3 | 14 | $14/27$ | $2/9$ |
| 4 | 11 | $55/81$ | $16/27$ |
| 5 | 8 | $200/243$ | $59/81$ |
| 6 | 7 | $875/729$ | $227/243$ |

For the first column, only $m=6$ requires more work. Add an arbitrary
Bob input if necessary to reach seven.

### No Alice label can appear just once or never

Otherwise fix that label. At most one Bob input is touched and has
only two free answers. With five random Alice choices the maxima for
a two-answer and a three-answer target are $95/243$ and $25/243$.
If no target was touched the result follows at once. With one short
target the sum is at most $245/243$. The verifier checks that any split
other than $2+3$ for the short target and $1+2+2$ for each ordinary
target already gives a sum below one. Ignoring a controller cannot
improve these maxima. In particular a control hitting only an already
blocked answer can be assigned to either remaining answer to obtain
an upper bound. If a controller is ignored at the short target the
maximum there is $25/81$, which also gives a sum below one.

For the extremal splits take any one ordinary target together with
the short one. The five sets of controllers for their five answers
admit distinct representatives. Fix the first two and last three
controllers as the short target's split. The verifier tests every
permutation of $0,1,1,2,2$ for the ordinary split, exhibiting a
permutation of the five controllers that works. Asking each of the
five representatives for the appropriate answer kills both targets
with probability at least $1/243$. Count the short failure once,
then count each ordinary failure only outside the short failure.
The sum is at most $(245-6)/243<1$.

### The finite check at six by seven

Consequently every Alice input partitions the seven Bob inputs
according to the forbidden Alice answer into classes of sizes
$2,2,3$. There are $\binom72\binom52/2=105$ partitions up to
renaming answers. The search in [single.cpp](single.cpp) orders
the six rows by partition index, allowing equal rows. At each step
it also discards a candidate if a permutation of the seven Bob
inputs preserving each previous partition makes the candidate
smaller. This leaves at least one representative of every orbit.
Indeed choose the lexicographically least sorted array in any orbit.
Such a reduction would produce a smaller sorted array, since the
earlier entries remain available and one more entry becomes strictly
smaller than the current one.

Of the **6,077,465** arrays visited, all but **58,208** have an Alice
word touching each Bob input at most twice. A touch means the selected
Alice answer participates in the forbidden cell at that Bob input.
Two touches leave an answer free.

For each residual array, a Bob input partitions the six Alice inputs
into three parts by the forbidden Bob answer. If a part is empty
that input never kills a word. Replacing its partition by any three nonempty parts can only
add killed words. It therefore suffices to consider the 90 partitions
into three nonempty parts, labelled in increasing order of bit mask.

A Bob input kills a word precisely when the touched positions meet
all three parts. If only one Bob input has at least three touches,
delete every partition there which does not kill the word. If the
list empties, no counterexample uses that array. Just **nine** arrays
remain. For these, examine the words again. At each word retain as
possible killers only those inputs with at least one remaining
partition meeting all three parts on the touched set. A unique
possible killer must use a killing partition. If no possible killer remains for a word,
this rules out the array. This check rules out all nine.

## One short pair

The second bound in the table concerns a variant with one binary
input on each side. Their mutual block is free. Each of their four
answers participates in at most one other forbidden pair, and every
other block has at most one forbidden pair. All other answers have
unrestricted degrees. Again a perfect response exists.

Pick Alice's answers independently and uniformly. The short Bob
input has failure probability at most $1/9$, since hitting both
answers requires two distinct ternary Alice choices. At most two
ordinary Bob inputs can be hit by the short Alice input. The verifier
maximizes the failure probability of such an input using one binary
and $m-1$ ternary controllers. All other ordinary inputs have at
most $m-1$ ternary controllers. The same product formula applies
with miss probability $1/2$ for the binary control. For example at
six by seven the sum is at most $(81+2\cdot150+4\cdot75)/729$.
For $m\le2$ too few controls are present to block any input.

## Maximally entangled ternary measurements

Assume all active measurements are rank-one triples on a maximally
entangled two-qutrit state. The rays on each side are distinct
across all its inputs. In the full zero graph let at most one
vertex have degree greater than two. **No game of question product
below 45 can satisfy these assumptions and have a perfect quantum
advantage.**

Conjugate one party's bases in Schmidt coordinates. Each input
block has the zero pattern of a $3\times3$ unitary matrix. Two rows
or two columns cannot have exactly one common nonzero position.
The verifier enumerates the resulting patterns. There are zero,
one, four or six zeros. Six means identical bases up to relabelling
and phase. Four means one shared axis. Each shared answer has two
forbidden partners in that block. The four other answers in a
four-zero block have one each.

The four- and six-zero blocks form a matching of input pairs.
An identical basis cannot share an axis again without a same-side
repetition. If two four-zero blocks involve the same input, their
common axes at that input must differ. Each such axis is incompatible
with the other block's common axis as well as its own two forbidden
partners, yielding two vertices of degree at least three.

For identical bases choose any common axis avoiding the exceptional
vertex. For a four-zero block with both common-axis vertices of
degree two choose that axis on both sides. The chosen pair has no
external forbidden partners, so remove the two inputs. There is
at most one remaining four-zero block. If there is none, the
singleton theorem applies. Otherwise discard the two common-axis
answers there. The remaining binary inputs have a free mutual block,
and each of their other answers already spent one forbidden edge in
that block before deletion. All four are nonexceptional and have at
most one external neighbour. The short-pair result finishes the
proof. If a whole side has disappeared, the unused opposite inputs
can choose arbitrarily.

Only this last reduction assumes maximal entanglement and ternary
measurements. The two block theorems themselves require neither
quantum realizability nor a dimension bound.
