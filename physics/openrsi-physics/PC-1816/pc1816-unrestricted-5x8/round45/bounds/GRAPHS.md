# A word-count exclusion with at most two targets per slot

At $5\times8$ and $6\times7$, **five Alice rays per input with every
three of the selected rays independent suffice to rule out a game**.
Bob's measurements are arbitrary. Four such rays per Alice input suffice
at $6\times7$ if each Bob input has four distinct conditional directions
that span. At $5\times8$ the four-ray conclusion holds if each such Bob
selection has every three independent. The argument works for all
two-qutrit states. It also gives mixed-size tests below.

## The theorem

Use the positive rank-one refinements and full-rank reduction in the
[spanning-list proof](PROOF.md). Alice settings sum to $I$, conditional
Bob settings to $G>0$. A zero is perpendicularity. Either party may
serve as the word side, since both sums are fixed positive definite
matrices. In the proof below Alice is the word side.

Choose a spanning list on each Alice input. The selected rays must be
distinct both within and across inputs. Write $s\le t\le u$ for the
three smallest list lengths. For each Bob input choose $q=3,4$ or $5$
distinct conditional rays spanning three dimensions. Suppose **each
selected Bob ray annihilates at most two of the selected Alice rays**.
In particular this holds when every three selected Alice rays are
independent. Let $d$ bound the number of the $q$ rays annihilating any
one selected Alice ray. Spanning always gives $d\le q-1$. Independence
of every three in this Bob selection gives $d\le2$.

| $q$ | Degree bound $d$ | Allowance for one Bob input |
|---:|---:|---:|
| 3 | 2 | $3$ |
| 4 | 3 | $2+1/u$ |
| 4 | 2 | $2$ |
| 5 | 4 | $2+1/u^2$ |
| 5 | 3 | $1+2/u$ |
| 5 | 2 | $\max(4/u,5/u-5/u^2+1/u^3)$ |

**If the sum of the allowances is less than $st$, there is a classical
response.** Equality also suffices when every input uses either the
three-ray rule or the four-ray degree-two rule, with $u>3$ required
whenever the latter is used. The selected rays can be subsets of the
refinements. No independence is required of the discarded slots.
For instance five Alice rays as in the opening statement give $st=25$.
Eight arbitrary Bob measurements cost at most $8\cdot3=24$.

## Why these constants suffice

Sample one label uniformly and independently per Alice list. If a
selected Bob ray has no target, its input excludes no words. Otherwise
represent its one or two targets by an edge. Pad a singleton with a new
dummy vertex that can never be selected. Distinct selected Bob rays
cannot have the same two targets, since two distinct Alice rays determine
a unique common perpendicular. Thus there are $q$ distinct edges in a
simple graph. No vertex belongs to all edges. The degree bound is $d$.

To be excluded by the input, the word must hit every edge, hence contain
an inclusion-minimal vertex cover. A cover of size $k$ occurs with
probability at most $1/(st\,u^{k-2})$. The probability is zero if it
uses a dummy or two labels on one input. If $c_k$ counts minimal covers
of size $k$, then the exclusion probability times $st$ is at most
$$
 \sum_{k=2}^q c_k u^{2-k}.
$$
The table bounds this polynomial for $u\ge3$.

[graphs.py](graphs.py) builds all simple graphs with three to five
edges, allowing repetitions up to isomorphism. An edge can have two
old endpoints, one new endpoint, or two new endpoints. Numbering vertices
on first appearance exhausts all cases. Choosing one endpoint per edge
and minimizing by inclusion gives exactly the minimal covers. To verify
each bound, multiply the difference by $u^{q-2}$ and substitute
$u=3+w$. The checker verifies that all coefficients are nonnegative.
The strict result follows by a union bound over Bob inputs.

### The sharper five-edge bound

For $q=5,d=2$ only two cover spectra can exceed $4/u$ in the
initial sum. The verifier checks the following descriptions for
every presentation with either spectrum.

**Six-vertex path.** Number it from 0 to 5 in order. There are four
minimal triples and one quadruple. Consider the triples $134,124$ and
the quadruple $0235$. If any of these is impossible, the bound $4/u$
already follows. Otherwise 2 and 3 use distinct inputs of lengths $r_2$
and $r_3$. Both 1 and 4 use different inputs outside those two, and so
do 0 and 5. Let $d,e$ be the smallest two list lengths outside inputs
2 and 3. The probability of the union of these three events is at most
$$
 \frac1{de}\left(\frac1{r_2}+\frac1{r_3}-\frac1{r_2r_3}
              +\frac1{r_2r_3}\right)\le \frac2{stu}.
$$
The subtraction accounts for the overlap of $134,124$ given $1,4$.
The last term covers $0235$. Each remaining triple contributes at most
$1/(stu)$, proving the bound.

**Five-cycle.** There are five minimal covers, all triples, and every
vertex pair occurs in one. If two vertices are labels of one setting
or there is a dummy, at least one triple cannot occur, leaving at most $4/u$.

Otherwise the five events of selecting the vertices are independent.
The event of covering all five edges is increasing. Increase their
probabilities to $1/u$ except at up to two smaller inputs, whose
probabilities can be bounded by $1/s,1/t$. Compared with the independent
model with all probabilities $1/u$, the likelihood of each configuration
increases by a factor at most $u^2/(st)$. At the uniform probability
the covering event has probability $(5(u-1)^2+5(u-1)+1)/u^5$ by counting
sets of sizes three through five. Multiplying this by $u^2$ gives the
second term in the maximum. It exceeds $4/u$ exactly for integer $u\ge5$. The checker enumerates
the exceptional graphs and their covering subsets directly.

## Equality for the constant allowances

If all words were excluded at equality, every inequality would be tight.
The same polynomial check shows that, for the indicated rows and values
of $u$, every minimal cover would be a pair. Each pair would occur with
positive probability. The cylinders (sets of words containing a fixed
pair) would partition the words, with each entire cylinder excluded by
its Bob input. In particular every slot of that input, even an unselected
slot, annihilates at least one label of the pair. Otherwise pick a
nonperpendicular ray on each other Alice list by spanning to complete
the pair to a word. Consequently every pair $a,b$ satisfies
$a^\dagger G b=0$ by expansion of the sum of all conditional effects.

The unordered pairs of input indices supporting these cylinders are
pairwise intersecting, since disjoint input pairs give intersecting
cylinders. They have a common input or are the three edges of a triangle.
Indeed two different edges sharing an input force any edge missing that
input to connect their other ends.

* In the common-input case fix one label there. All cylinders using it
  must use the same second input, or two would intersect. To cover
  every completion they must use the entire second list. This makes
  the $G$-image of the fixed ray perpendicular to a spanning list.
* On a triangle $X,Y,Z$, no label at $X$ can occur in both an $XY$
  pair and an $XZ$ pair, and likewise at $Y,Z$. Choose an $X$ label
  used on $XY$, a $Y$ label used on $YZ$, and a $Z$ label used on $ZX$.
  Any completion avoids all the cylinders.

Both cases contradict the partition, proving the equality claim.

## Exact count for three to five slots

In the following table **global** on a side means every three selected
rays across that side are independent. **Local** means every three
within each selected measurement are independent. For the unrestricted
opposite side in the first two columns we use only distinct spanning
lists at its stated sizes. When the word side is Bob, the pair form
in the proof uses $I$ in place of $G$. The last column takes the union
of both orientations under the two global hypotheses.

| Shape | All profiles | Alice global | Bob global | Alice global, Bob local | Bob global, Alice local | Both global |
|---|---:|---:|---:|---:|---:|---:|
| 4×11 | 1,170 | 26 | 521 | 141 | 851 | 851 |
| 5×8 | 945 | 74 | 281 | 226 | 473 | 484 |
| 6×7 | 1,008 | 135 | 206 | 282 | 368 | 425 |
| Total | 3,123 | 235 | 1,008 | 649 | 1,692 | 1,760 |

Each entry counts profiles for which the listed geometric hypotheses
imply exclusion for **all** supports. A profile here is a sorted list of
selected sizes on each side. These are sufficient tests. Repeated rays
and collinearities can invalidate the hypotheses. The unrestricted
profiles remain open. Run `python3 -B graphs.py` in this directory.
