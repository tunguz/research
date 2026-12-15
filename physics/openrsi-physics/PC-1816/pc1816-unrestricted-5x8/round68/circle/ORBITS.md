# Removing restrictions on off-axis entries

Use the circular conic and notation of [the two angular tests](PROOF.md). Let $g=H_{11}$ be the population on the symmetry axis (the first coordinate). There are two ways to handle fully general marginals.

**Symmetric lists.** Suppose the rotation by $120^\circ$ permutes the input supports, allowing a permutation of the inputs themselves. Then for five or six inputs there is a deterministic response at **every shared state** and for any number of opposing inputs. In particular this covers all projective bases on the circular conic. Two different rays $v(t),v(s)$ on it are orthogonal exactly when their angles differ by $\pm120^\circ$, so each such basis is invariant individually.

**Arbitrary lists.** With any finite rank-one refinement on this circle there is a response in each of the following ranges. No restrictions are placed on the other marginal entries beyond positivity and normalization.

| Inputs | Low $g$ | High $g$ | Ordinary width $A$ |
|---:|---:|---:|---:|
| 5 | $\le0.0466$ | $\ge0.1628$ | 100 |
| 6 | $\le0.0329$ | $\ge0.2025$ | 103 |
| 7 | $\le0.0244$ | $\ge0.2270$ | 105 |
| 8 | $\le0.0188$ | $\ge0.2501$ | 107 |

All results allow arbitrary finite opposite measurements. We may assume full rank by [Round 67](../../round67/state/PROOF.md).

## Averaging several words

If there is no deterministic response, each word is blocked. In particular each word has a positive decomposition of $H$ where each summand annihilates at least one selected ray, by the real-part argument in [the first proof](PROOF.md#a-necessary-condition-for-blocking-a-word).

Take a shape and all its rotations by multiples of $360/k$ with $k=3$ or $4$. If **every** copy meets every input, select a word inside each copy. Rotate each decomposition back to the original shape, then average, keeping all the summands separately. Their sum is $D=\operatorname{diag}(g,(1-g)/2,(1-g)/2)$ since the first and second angular harmonics average to zero. Each summand annihilates at least one ray in the finite union of the rotated-back selections. The same purity test with $\epsilon=0$ therefore applies to that union. The words need not be rotations of one another, and their blocking measurements need not be the same.

For symmetric lists, every word has all its rotations for $k=3$, allowing relabeling. Thus every word has such a decomposition of $D$. The two angular tests in the first proof now give the all-state assertion. For arbitrary lists we show directly that all the required copies of some shape meet every input.

## Low population

Use the paired arcs of width $B=90-90/m$ with $k=4$. Work modulo $180$ and project all missed centers further modulo $90$. One input misses a set of projected centers of length at most $90-B$. Indeed at most two gaps exceed $B\ge60$. The bound holds for one gap since its length is at most $90$. For two gaps of lengths $h_1,h_2$, put $s=(h_1+h_2)/2$. Their centers on the circle of length $180$ have distance at least $s$, so after projection modulo $90$ their distance is at most $90-s$. The missed intervals have lengths $h_i-B$. Their union fits in length $90-B$, since if neither contains the other its span is at most $90-s+s-B$.

The sum of the bounds over all inputs is $90$. The missed sets are open as the arcs are closed. Covering this circle with total length at most $90$ is impossible, since a cover would be disjoint by the length bound and no single set covers the circle. Connectedness rules out such a partition. Thus all four copies meet all inputs for some center. The paired-arc purity bound is strictly greater than $1/2$ in the low range.

## High population

Use the ordinary arc in the table with $k=3$. We prove that the union of one input's missed centers projected modulo $120$ has length at most $120/m$. The argument for a common center is then identical, and the ordinary-arc purity bound is strictly greater than $1/2$ in the high range.

Put $W=120-A$ and $D_0=120/m-W>0$. At most three gaps have length strictly above $A$. For each such gap of length $l_i$ and center $c_i$, its missed interval has length $l_i-A\le W$ and the same center. For any two of them take $s=(l_i+l_j)/2$ and let $\delta$ be the smaller center distance on the ordinary circle. Disjoint gap interiors give $\delta\ge s$. Also
$$
 \cos\delta \ \ge\ -2\cos(l_i/2)\cos(l_j/2)\ \ge\ -1-\cos s.
$$
Indeed each factor $\cos(l_i/2)-\cos(t-c_i)$ is nonnegative on the support. Average the product of the two factors with the original POVM weights divided by three, using the two vanishing moments. The second inequality follows by the product-to-sum identity.

Since $100\le s\le120$, this gives $100\le\delta<150$, by $\cos80+\cos30>1$. Modulo $120$ all centers are pairwise within $30$ and can be placed together on a line in an interval of length at most $30$. To see this, place one at zero and all others within $30$ on either side. Their span is at most $60$, hence equals the circular distance of the extreme centers. Include the missed intervals in this lift to the line.

Suppose their union has length greater than $W+D_0$. Its outer endpoints must come from different intervals. Let $s,\delta$ refer to that pair. Their span is $|\delta-120|+s-A$. If $\delta\le120$ this is at most $W$, so necessarily $\delta>120$. Write the span as $W+e$, where
$$
 e=s+\delta-240>D_0 .
$$
The gap between the original two large gaps along the shorter center path has length $\delta-s<50$, too small for a third large gap. The rest of the circle available for a third gap has length $360-\delta-s=120-e$. Thus the total missed length is at most
$$
 2(s-A)+\max(0,W-e).
$$
In every row $W\ge D_0$ and a union of length greater than $W+D_0$ forces $s>A+D_0$.

Finally, $f(s)=s+\arccos(-1-\cos s)-240$ decreases on $[100,120]$. Its derivative is $1-\sin s/\sqrt{1-(1+\cos s)^2}\le0$. The exact trigonometric comparison
$$
 \cos(180-A-D_0)+\cos(A-60)>1
$$
gives $f(A+D_0)<D_0$. Thus $e\le f(s)<D_0$, contradicting the required span.

## Checks

Run `python3 -B orbits.py` here. The [rational checker](orbits.py) uses the first proof's cosine bounds and cubic positivity test for the table, and checks the center-distance and span comparisons. The rotation and interval arguments are analytic.
