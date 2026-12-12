# Repeated Alice rays with arbitrary Bob POVMs

**Round 46 theorem.** Take any shared two-qutrit state and finite POVMs.
Choose rays of rank-one refinements on Alice's side. Within each chosen
list the rays are distinct. Suppose **every three distinct chosen rays
across the entire family are linearly independent**. A repeated ray
counts once for this test. Each of the following conditions guarantees
a perfect classical response on the quantum support.

* At $5\times8$ or $6\times7$, choose **five rays per Alice input**, with
  each input containing at most one ray that occurs elsewhere. The same
  ray may occur on arbitrarily many inputs.
* At either shape, choose **one list of four and all others of five**.
  Allow any intersection between the four and one designated five.
  All other lists must be disjoint from both and from one another.
* At $6\times7$, one disjoint list of **three** and five disjoint lists
  of five suffice. The three can also be shared in full with one of
  the fives, with all other intersections empty.

Bob's counts are upper bounds. Bob can use arbitrary effects and outcome
counts on every input. The independence hypothesis applies to the
chosen rays only. It can fail, for example, for two distinct projective
bases sharing a ray, whose other rays lie in one plane. These are
conditional exclusions, leaving general support patterns open.

The first part gives 7 and 11 repetition patterns up to permuting the
inputs, including the two disjoint controls from
[Round 45](../../round45/bounds/GRAPHS.md). The second part also handles
two fives with arbitrary overlap and other lists private, by dropping a
label. In particular **all patterns with at most two extra occurrences**
among five rays per input are covered. Indeed, one triply used ray or
two disjoint repeated pairs satisfy the first part. If two repeated
pairs share one input, drop one of the two shared labels there and use
the second part. If they share both inputs, use the two-fives observation.

## A bound using the common marginal

Use rank-one Alice summands $aa^\dagger$ and rank-one summands
$zz^\dagger$ of the positive conditional Bob matrices on Alice.
Each Bob input has the same sum $G$, Alice's marginal. The refined
probabilities are $|a^\dagger z|^2$. A positive entry survives merging
back to the original outcomes. We may assume $G$ is invertible by the
[small-support argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover).
For completeness, after compression, rank one is trivial. At rank two
write nonzero matrices as positive multiples of $I+v\cdot\sigma$ in the
Pauli basis. Pick a unit direction nonperpendicular to every nonzero
Alice Bloch vector, with nonnegative dot product against the marginal
vector. Alice's sum $I$ allows a strictly positive projection at every
input with a nonscalar effect, or a nonzero scalar otherwise. Bob's
sum $G$ allows a nonnegative projection at every input. Each selected
pair has positive trace product, since the only obstruction would be
antipodal unit vectors.

A word chooses an answer at every Alice input. Treat its selected rays
as a set of labels. A Bob input excludes this word precisely when each
slot $z$ there is perpendicular to some selected label. Each slot has
at most two targets, by the global independence assumption. Discard a
Bob input if any slot lacks targets.

Select three spanning slots at each remaining Bob input. Represent each
slot by an edge on its targets, giving a singleton a fresh dummy target
that never occurs. Edges are distinct since two distinct rays determine
one common perpendicular. No vertex meets all three edges by spanning.
An excluded word contains an inclusion-minimal vertex cover, necessarily
of size two or three. Call a pair **genuine** if both labels are real
and together hit **all** slots of the input. Replace any other real
pair cover by up to two triples, adjoining one of the targets of a
slot missed by both labels. Dummies can be dropped along with any
cover containing one.

Every excluded word therefore contains a genuine pair or one of the
remaining triples. With $g$ genuine pairs at a Bob input the following
numbers of triples suffice.

| $g$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Triple bound $f(g)$ | 8 | 4 | 2 | 0 |

The verifier enumerates all three distinct edges on six vertices with
empty common intersection. For $r$ pair and $t$ triple covers it takes
$t+2(r-g)$ for each $0\le g\le r$. For $n$ Bob inputs it computes
$F_n(p)=\max_{\sum g_i=p}\sum_i f(g_i)$ and checks that this decreases
weakly with $p$. Consequently the bound $F_n(p)$ still holds if $p$
counts **distinct** genuine pairs, dropping duplications across inputs.
Unused inputs can be given $g=0$ in this upper bound.

Form the simple graph of these $p$ pairs. Every edge $a,b$ obeys
$$
 a^\dagger G b=\sum_z(a^\dagger z)(z^\dagger b)=0
$$
using all slots at its Bob input. In particular this graph has
**degree at most two across all inputs combined**. Three neighbours
of $a$ would span, forcing $Ga=0$. We may also drop any pair whose
word probability is zero, which only increases the triple budget.
If each triple has probability at most $T$, it remains to bound the
union of the pair events plus $T F_n(p)$ strictly below one.

## At most one repeated ray per list

Repeated labels have disjoint supports. Their multiplicities are block
sizes $k_i\ge2$ with sum at most $m$, the number of Alice inputs. A ray
at all but at most one input gives a direct solution. Choose it everywhere
possible and on the one remaining input choose a label not perpendicular
to its $G$-image, possible by spanning. If Bob excludes this word the
pair identity above gives a contradiction. With no input remaining use
$a^\dagger G a>0$.

In other cases sample independently between blocks and choose uniformly
on untouched inputs. Within a block choose its shared ray everywhere
with probability $1/5$. Otherwise choose uniformly and independently
from the four private labels of each list in the block. At $5\times8$
only, for a block of three inputs use shared probability $1/4$ instead.
Call this the special block. At most one is possible.

Every triple has probability at most $T=1/80$. Three private labels in
one block cost at most $(4/5)/4^3$. Two labels in a block cost at most
$1/20$ and any other single label at most $1/4$. Three different blocks
or untouched inputs cost at most $(1/4)(1/5)^2$.

Let $h_i$ count edges internal to block $i$. They join private labels
from distinct inputs since no private label is selected alongside the
shared label. Their event probabilities are $1/20$ each, or $3/64$ in
the special block. Let $U_i$ be their sum. Degree two gives $h_i\le4k_i$
and here $k_i\le4$, so $U_i\le1$. The $\ell=p-\sum_i h_i$ other
edges cost at most $1/25$ each, except edges at the special shared label,
of which there are at most two, costing at most $1/20$ each. Put
$$
 B=\ell/25+F_n(p)/80
   +\mathbf{1}_{\rm special}\min(2,\ell)/100 .
$$

Independent block choices give the upper bound
$B+1-\prod_i(1-U_i)$. Another bound uses the number of edges avoiding
the entire block $i$. The block has $4k_i+1$ labels. At most
$8k_i+2-h_i$ edges can touch it since internal edges consume two ends.
Thus at least $v_i=\max(0,p-8k_i-2+h_i)$ events are independent of
the internal union. All of their assigned upper prices are at least
$1/25$. This gives a second upper bound for each $i$,
$$
 B+\sum_j U_j-U_i v_i/25.
$$
Indeed if the internal union has probability $r$, price each outside
event only on its complement, multiplying by $1-r$. For total outside
price at most one the resulting bound increases with $r$, allowing
$r\le U_i$. If outside price exceeds one the displayed bound is already
at least one.

The checker takes the minimum of these bounds at every integer $p,h_i$
with $p$ at most the number of labels and at most $3n$. In the table
the block sizes give the complete pattern. Direct cases are omitted.

| Block sizes | $5\times8$ upper bound | $6\times7$ upper bound |
|---|---:|---:|
| none | 24/25 | 21/25 |
| 2 | 24/25 | 421/500 |
| 2,2 | 241/250 | 108/125 |
| 2,2,2 | | 6989/8000 |
| 3 | 1593/1600 | 91/100 |
| 3,2 | 3191/3200 | 91/100 |
| 3,3 | | 91/100 |
| 4 | | 49/50 |
| 4,2 | | 49/50 |

## One shorter list and arbitrary overlap with a second

Let $X,Y$ have lengths four and five with $c=1,2,3$ common labels.
Write $x=4-c$ and $y=5-c$ for the private counts. All $L=m-2$ other
lists are disjoint fives. Choose one uniform common label on both
inputs with probability $w$, otherwise independently choose private
labels on $X,Y$. Other lists use independent uniform choices.

| $c$ | 1 | 2 | 3 |
|---|---:|---:|---:|
| $w$ | 30/100 | 63/100 | 89/100 |

Write $h,b,g,d,z$ for the counts of the five possible classes of genuine
edges, in the order below. The edge prices follow from sampling.

| Endpoints | Count | Price |
|---|---:|---:|
| Private $X$ and private $Y$ | $h$ | $A=(1-w)/(xy)$ |
| Private $X$ and outside | $b$ | $B=(1-w)/(5x)$ |
| Private $Y$ and outside | $g$ | $C=(1-w)/(5y)$ |
| Common and outside | $d$ | $D=w/(5c)$ |
| Both outside | $z$ | $1/25$ |

At least one label of any feasible triple is outside, so
$T=\max(A,B,C,D,1/25)/5$ suffices. Start with
$$
 Ah+Bb+Cg+Dd+z/25+TF_n(h+b+g+d+z).
$$

Two overlap deductions are valid simultaneously.

1. The $h$ events are disjoint and independent of each outside edge,
   saving $Ahz/25$ by counting the outside edges only off their union.
2. The $d$ events occur only on the common branch, disjoint from those
   $h$ events. Let $d_j$ count their outside endpoints on outside list
   $j$. At most $10-d_j$ outside edges touch this list by degree two.
   Each of the $d_j$ events is independent of all other outside edges,
   hence yields at least $(z-10+d_j)D/25$ summed intersection mass with
   outside edges. At most two of the $d$ events can occur at once, by
   the degree of the selected common label. Dividing by two therefore
   gives a valid overlap deduction. By $\sum_j d_j^2\ge d^2/L$, save
   at least
   $$
     \frac{D}{50}\max(0,d(z-10)+d^2/L).
   $$

The checker uses $h\le\min(2x,2y,xy)$, $h+b\le2x$, $h+g\le2y$,
$d\le2c$, $2z+b+g+d\le10L$ and $p\le3n$. With zero overlap, use
one isolated list of size four and $L=m-1$ outside fives. With four
common labels always select a common label, giving the same test with
$L=m-2$. Both cases reduce to $x=y=0$, $w=1$, $A=B=C=0$ and $D=1/20$.
For the ternary extension use $D=1/15$ and $d\le6$.

| Intersection of four and five | $5\times8$ upper bound | $6\times7$ upper bound |
|---|---:|---:|
| 0 | 122/125 | 552/625 |
| 1 | 249/250 | 2279/2500 |
| 2 | 3109/3125 | 2812/3125 |
| 3 | 4991/5000 | 22743/25000 |
| 4 | 352/375 | 22/25 |

The ternary upper bounds at $6\times7$ are $1822/1875$ for a disjoint
triple and $727/750$ for full inclusion. Every bound is strictly below
one, so there is a word avoiding every exclusion. Choose a surviving
Bob slot at each input to obtain a classical response.

## Replay

Run `python3 -B verify.py` in this directory with standard-library
Python 3.9 or later. The checker regenerates the graphs, triple budgets,
block partitions, and integer edge counts using exact rational arithmetic.
It reads no search artifacts and requires no external solver.

