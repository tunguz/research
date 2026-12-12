# Four inputs force a direction with three opposite slots

**Theorem.** Let Alice have four inputs, and Bob any finite number.
Allow arbitrary finite POVMs, pure or mixed two-qutrit states and
arbitrary numbers of repetitions on both sides. Suppose the Alice
marginal satisfies
$$
   \|G-I/3\|_{\rm op}\le 1/74 .
$$
Use any full rank-one refinement in the
[common-marginal formulation](../../round43/COARSE.md), merging
parallel summands within each input. Alice's columns at each input
resolve $I$, and Bob's conditional columns at each input resolve $G$.
A slot is one such Bob column. A direction **hits** a slot when
perpendicular to its column. Count slots on different inputs
separately, even for the same direction.

If the support has no classical response, some Alice input contains
a direction hitting at least three Bob slots. A stronger conclusion
holds. Some Alice input has **no linearly independent triple**
of unit directions with both properties

* each direction hits at most two Bob slots,
* every absolute inner product inside the triple is at most
  $\sqrt{2/3}$.

There is no cap on the degrees of the Bob slots. The conclusion
applies to either side with four inputs using its own marginal.
A single neighbour appearing at three Bob inputs contributes
three slots and satisfies the first conclusion.

To deduce the first statement from the stronger one, maximize the
absolute determinant of a triple of normalized directions at the
input. Each vector $l$ of its dual basis has $|l^*u|\le1$ for every
unit direction $u$ at this input, by single-column replacement.
Writing $I=\sum w_u uu^*$ gives $\|l\|^2\le\sum w_u=3$. Each
selected ray therefore has squared distance at least $1/3$ from
the span of the other two, proving the inner product bound.

## A general test on fixed partial responses

This part is valid at every full-rank $G$, in every dimension,
and for any numbers $m\ge2$ and $n\ge1$ of inputs. Fix one Alice
answer at each of $m-2$ inputs, leaving two free. At Bob input $y$
write $D_y$ for the sum of $bb^*$ over all the slots hit by at
least one fixed answer. Put
$$
    C=\sum_y D_y,\qquad g=\operatorname{tr}(G^2),\qquad
    h=\operatorname{tr}(GC)/g .
$$
In counting the $N$ matrices $D_y$ we may keep just one zero matrix
if several occur. Assume the partial response has no classical
completion. Then, in Hilbert–Schmidt norm,
$$
 \boxed{\ \|C-G\|^2 \le (N-1)\left(\sum_y\|D_y\|^2-g\right)
                  \le (N-1)\operatorname{tr}\big(G(C-G)\big).\ } \tag{1}
$$
Also $h\ge1$.

Indeed for any columns $t,s$ on the free inputs some Bob input is
blocked. Each surviving column $b$ on that input is perpendicular
to $t$ or to $s$, so $t^*(G-D_y)s=0$. At least one summand in
$\sum_y t^*D_y s$ equals $t^*G s$. Remove one such summand and apply
Cauchy–Schwarz to those left. The identity
$\sum_{t,s}|t^*X s|^2=\|X\|^2$ gives the first inequality and
$\sum_y\|D_y\|^2\ge g$. The second follows from
$0\le D_y\le G$ by taking the trace of $(G-D_y)D_y$.

For a scale-free version, let $H$ be the real span of all hit
$bb^*$ and $c=\operatorname{dist}(G,H)/\sqrt g$. Since
$\operatorname{tr}(GC)>0$, we have $c<1$. Projecting $G$ onto $H$
and applying Cauchy–Schwarz gives $\|C\|^2\ge gh^2/(1-c^2)$.
Thus (1) implies
$$
 h^2-(N+1)(1-c^2)h+N(1-c^2)\le0,
 \qquad c\le \frac{N-1}{N+1}. \tag{2}
$$
The latter is the discriminant test. In particular at $4\times4$
the hit rays for **every** fixed pair have to span projectors
capturing at least $16/25$ of the squared norm of $G$. No
spectral proximity is used in (1) or (2).

## Three hit slots near maximal entanglement

Return to $m=4$. Let $p,q$ be the selected Alice unit directions
on two different inputs. Suppose their union of hit slots has
size at most three. Each conditional column has $b^*G^{-1}b\le1$
because $bb^*\le G$. Thus $\operatorname{tr}(G^{-1}(C-G))\le0$.
There are at most three nonzero $D_y$ and $N\le4$. Applying (1)
and Cauchy–Schwarz gives
$$
   \|C-G\|\le3\|G-G^{-1}/9\|. \tag{3}
$$
Write $s=1/74$. For eigenvalues $\lambda=1/3+e$ of $G$,
$|e|\le s$, $\sum e=0$ and $\sum e^2\le2s^2$. The last bound
follows by grouping the positive and negative deviations, each
group having total absolute value at most $s$. Since
$\lambda-1/(9\lambda)=e(1+1/(3\lambda))$,
$$
 \|C-G\|^2\le18s^2(1+1/(1-3s))^2 .
$$
Every hit slot has $p^*bb^*q=0$. Set $r=|p^*q|$, choosing phases
so $p^*q=r$. Pair $G-C$ with $(pq^*+qp^*)/2$, of squared norm
$(1+r^2)/2$. If $r\ge3/10$, this gives
$$
 \|C-G\|^2\ge \frac{2(r/3-s)^2}{1+r^2}
   \ge \frac{2(1/10-s)^2}{1+9/100}
   >18s^2(1+1/(1-3s))^2 .
$$
The middle function is increasing in this range. This proves that
**two answers at different inputs hitting at most three slots
together must have $r<3/10$**.

## Planar hits and repetitions

A second necessary condition concerns the measured rays
$v=G^{-1/2}b$ of the hit slots. If all lie in a plane $u^\perp$,
with $u$ unit, then
$$
       2u^*(G+G^2)u + \operatorname{tr}(G^2)\le1. \tag{4}
$$
In fact choose the two free answers independently, drawing each
normalized vector $a=G^{1/2}t/\|G^{1/2}t\|$ with probability
$t^*Gt$, and similarly $d$ from $s$. Both projector means are
$G$. Whenever a Bob input is blocked, its measured columns are
each perpendicular to at least one of $u,a,d$. This also applies
when $u$ does not occur at any actual input.

For clarity, a necessary inequality for three such excludable
unit vectors $z_1,z_2,z_3$ is
$$
 \sum_{i<j}|z_i^*z_j|^2+
 2|(z_1^*z_2)(z_2^*z_3)(z_3^*z_1)|\le1 .
$$
To see it, assign each excluding column to one vector it misses.
Write $F_i$ for the sum of its assigned effects. Then
$F_i z_i=0$ and $\sum F_i=I$. The overlap of vectors $i,j$
comes entirely from the third effect $F_k$. Its square is at most
$(z_i^*F_k z_i)(z_j^*F_k z_j)$. Write the three rows of these
probabilities as $(0,x,1-x),(1-y,0,y),(z,1-z,0)$. The three
bounds sum to $1-xyz-(1-x)(1-y)(1-z)$ and their product is
$xyz(1-x)(1-y)(1-z)$. Apply arithmetic–geometric mean.
Replacing the absolute cyclic product by its real part and
averaging gives (4). In our spectral region its left side is at
least $2(1/3-s+(1/3-s)^2)+1/3>1$.

Consequently every two chosen Alice answers on different inputs
must hit at least three independent directions in total. Alice
cannot repeat a ray on different inputs. Also two selected
answers on different inputs cannot each hit just one distinct
Bob direction, even if it repeats.

## From the geometry to an independent transversal

Suppose the triples in the theorem can be selected at every input.
Form the bipartite graph on the twelve selected Alice answers
and **all** Bob slots, with edges for perpendicularity. By
hypothesis the Alice degrees are at most two. A Bob slot cannot
have three selected neighbours. Indeed they would lie in a
plane, so cannot all come from one triple. Any two of them from
different inputs have at most three hit slots between them,
including the common slot, hence absolute overlap below $3/10$.
If two are in one triple their absolute overlap is at most
$\sqrt{2/3}$. In every case their Gram determinant is at least
$$
  1-2/3-2(3/10)^2-2\sqrt{2/3}(3/10)^2>0 ,
$$
a contradiction. Thus every vertex has degree at most two.

Any four-cycle requires two copies of a Bob direction, since
distinct Alice directions have only one common perpendicular
ray. Its two Alice vertices have no other neighbours and must
be in the same triple by (4). Two such components are impossible.
They would require two different Alice inputs, again violating (4).

Use the [Round 46 chain argument](../../round46/sparse/PROOF.md#chain-argument).
For groups of size at least three in a degree-two graph, absence
of an independent transversal requires an induced subgraph on
whole groups with at least $3+e$ cycles of length one modulo three,
where $e$ is the excess of group sizes over three. Each such
cycle is a whole component. A four-cycle uses two Alice vertices,
and all other qualifying cycles use at least five. The only way
to fit the required cycles into twelve Alice vertices is exactly
one four-cycle and two ten-cycles, with $e=0$ and all Alice
vertices used. No isolated vertices occur in this witnessing
subgraph. All selected Alice vertices are saturated, so every
outside Bob input can be answered arbitrarily. The core is four
Alice triples against four **complete** Bob triples.

At both Bob inputs containing the repeated direction choose it,
and at the implicated Alice input choose its third answer. The
other two slots of each of those Bob triples are four companions
in a common plane, since whitening by $G^{-1/2}$ makes each
complete triple orthonormal. They are distinct since any other
repetition in this core would give another four-cycle. An Alice
vertex adjacent to two companions would hit all four, impossible.
Hence at most two of the five Bob positions on either ten-cycle
can be companions, by non-adjacency around the five positions.
Each ten-cycle therefore loses two positions when we delete
the two Bob inputs and the two Alice answers blocked by the
chosen copies. The remaining graph consists of paths. The
remaining groups are triples except for one singleton Alice
group, so any $k$ whole groups have at least $3k-2$ vertices.
Paths can contribute homology only at weight at least a third of
their size, strictly above $k-1$. The same chain argument gives
an independent transversal. It extends to the two chosen copies
and all outside inputs, a contradiction.

## Replay

Run `python3 -B verify.py` from this folder. It checks the rational
bounds, the finite component count, the last companion placement
argument and the scalar identities in the proof. The inequalities
and chain argument above are analytic. No search over states or
POVMs is assumed.
