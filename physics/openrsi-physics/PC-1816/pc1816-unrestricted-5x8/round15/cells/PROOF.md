# A 20-word obstruction at every viable marginal

At the specified positive-sheet point of the second order-five family, every viable trace-one marginal has at least 20 pairwise incompatible words. Thus any cover requires at least 20 Bob settings. A nonviable marginal already fails to cover at least one word individually. [Certificate tree and multipliers](certificate.json.gz)

## Covering the state region

Write the eight independent coordinates as $x=(G_{00},G_{11},\operatorname{Re}G_{01},\operatorname{Im}G_{01},\operatorname{Re}G_{02},\operatorname{Im}G_{02},\operatorname{Re}G_{12},\operatorname{Im}G_{12})$. The root box rounds the eight proven coordinate ranges outwards to multiples of $1/300000$. Each internal node divides one closed interval $[l,h]$ at a rational $t$ into $[l,t]$ and $[t,h]$. Both children include the common face. The 239 splits use all eight coordinates and yield 240 cells, with depths from 3 to 13. The first splits pass through the corresponding coordinate of $I/3$. Deeper splits bisect the remaining interval to the grid precision. [Marginal bounds](../marginals/PROOF.md)

Each leaf specifies a different clique. The sizes below are certified lower bounds on that cell's clique number.

| Words in the clique | Cells |
|---:|---:|
| 20 | 116 |
| 21 | 69 |
| 22 | 32 |
| 23 | 7 |
| 24 | 5 |
| 25 | 8 |
| 26 | 2 |
| 27 | 1 |

## Checking an edge on a whole cell

For two words $a,b$, a pair form $H$ has nonnegative compression on every common plane and nonnegative expectation on every line where two distinct selected planes intersect. Any Bob setting covering both words would therefore give $\operatorname{tr}(HG)\ge 0$. For every viable marginal, the certified single-word forms $C_i$ also satisfy $\operatorname{tr}(C_iG)\ge 0$. [Pair geometry](../pairs/README.md) · [Single-word proof](../marginals/PROOF.md)

For an edge on a particular cell $B$, the certificate supplies nonnegative integer multipliers $n_i$. With $D=10^8$, the verifier requires

$$
\max_{x\in B}\operatorname{tr}\!\left[\left(DH+\sum_i n_i C_i\right)G(x)\right]<0.
$$

Substitution of $G_{22}=1-G_{00}-G_{11}$ makes the objective affine. The verifier computes its maximum by taking the upper endpoint for each positive coefficient and the lower endpoint for each negative coefficient. All terms are integers after clearing the grid denominator. The strict bound proves $\operatorname{tr}(HG)<0$ for every viable state in the closed cell, so the two words require distinct settings. This also covers a cell that happens to contain no viable marginal.

The replay checks 50,474 edge occurrences using 2,006 distinct pair forms and 11,962 distinct choices of pair and multipliers. Of those choices, 1,863 need only the coordinate bounds. The others use single-word inequalities. Every conic form is rechecked against the exact configuration at the requested point. [Standalone verifier](verify_cells.py)

The discovery program uses a linear program on a subset of the word cuts to propose multipliers. Trial extreme points and a greedy graph search propose cliques. A cell is subdivided if that search fails to produce the target size. Only the rational inequalities on the frozen tree enter the proof. Replay with `python3 -B verify_cells.py` from this directory. [Discovery code](discover.py)

An independent audit reconstructed the pair supports with the round-fourteen geometry, checking 3,861 common-plane restrictions and 36,593 mixed-line restrictions. It refined the split tree to 3,456 Cartesian tiles and evaluated all 256 corners for each of the 50,474 edge occurrences. All 12,921,344 evaluations were strictly negative. [Alternative geometry implementation](../../round14/obstructions/verify.py)
