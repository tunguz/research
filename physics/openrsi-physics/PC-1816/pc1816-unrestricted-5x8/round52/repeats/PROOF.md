# Repetitions and the number of private answers

**Theorem.** Suppose one party has four inputs, the other any finite number, and the two-qutrit support has no classical response. In the four-input party's complete rank-one lists, merge parallel terms within each input. Call a direction private if it occurs at just one input. Every input has a private direction. **At least three of the four inputs have at least two private directions each.** More precisely, on at least three inputs there are two different directions that fail the necessary condition for repetition below. The theorem allows arbitrary states and arbitrary finite POVMs.

**Consequence at 4×4.** In a reduction to linearly independent ray projectors within each input, every counterexample has an input with **at most seven** positions. The reduction is on the real vector space of Hermitian matrices and preserves each measurement sum. The bound applies to all states even if directions repeat on both sides. If the least marginal eigenvalue exceeds $1/(1+2\sqrt{2})$, the corresponding bound is **four**. These are statements about at least one input. They impose no such upper bound on every input.

## Low and high directions

Use the [common-marginal formulation](../../round45/bounds/PROOF.md). At full rank the four-input party has physical effects $w_i u_i u_i^*$ summing to $I$ at each input, with $\|u_i\|=1$ and $0<w_i\le1$. The opposite lists sum to $G$ of trace one. The steered directions $p_i=G^{1/2}u_i/\|G^{1/2}u_i\|$ have mean projector $G$ under Born sampling. For the other party at 4×4 interchange the two lists and apply opposite congruences by $G^{-1/2}$ and $G^{1/2}$. This preserves zeros, distinctness and dependence of projectors, and gives the same $G$. Singular $G$ already gives a response.

Set $c=(1-\operatorname{tr}G^2)/2$ and $D=G(G+G^2-cI)$. If a direction repeats, fix its two occurrences and sample the other answers independently. All resulting triples must be excludable. The [averaged triple inequality](../../round51/lower/PROOF.md#planar-hits-and-repetitions) gives
$$
 p_i^*(G+G^2)p_i\le c,
 \qquad\text{or equivalently}\qquad u_i^*D u_i\le0.
$$
Call a direction high when $u_i^*Du_i>0$. Every high direction is private. Since
$$
 \sum_i w_i u_i^*Du_i=\operatorname{tr}D
 =\tfrac32\operatorname{tr}G^2+\operatorname{tr}G^3-\tfrac12>0
$$
at every input, at least one such direction occurs there.

## An input with only one high direction

Write $x\ge y\ge z>0$ for the eigenvalues of $G$ and $D_1,D_2,D_3$ for the corresponding values of $d(t)=t(t+t^2-c)$. The largest is $D_1$, because $d$ is convex and $d(0)=0<D_1$ by the trace bound. If there is only one high direction $u$ at an input, then
$$
 0<\operatorname{tr}D\le u^*Du\le D_1.
$$
Thus $D_2+D_3\le0$. With $x$ fixed, $c$ is largest for $y=z=(1-x)/2$. Both $D_1$ and $D_2+D_3$ are minimized there, the latter by convexity of $t^2+t^3$. Consequently
$$
 D_1\ge x(7x^2+2x-1)/4,\qquad
 D_2+D_3\ge -(1-x)^2(2x-1)/2 .
$$
This requires $x\ge1/2$. On $[1/2,1]$ the two bounds imply
$$
 D_1\ge7/32,\quad c\le5/16,\quad D_2+D_3>-D_1/24.
$$
For the last inequality the polynomial $-89x^3+242x^2-193x+48$ is positive there. [verify.py](verify.py) checks its Bernstein coefficients on eight rational subintervals.

Each $D_i\ge-c^2/4$ by completing the square in $t^2-ct$. Since $D_2+D_3\le0$, their maximum is at most $25/1024<D_1/8$. Thus the top eigenray $v$ is unique. For $t=|v^*u|^2$ we obtain
$$
 (23/24)D_1<\operatorname{tr}D\le u^*Du\le D_1(t+(1-t)/8).
$$
Therefore $t>20/21$. Steering toward the top eigenray can only increase this squared overlap, so $|v^*p|^2>20/21$.

## Two such inputs force a classical response

Two inputs with just one high direction each would give a fixed pair of steered answers in the same cap about $v$. Apply the [two-free-input cap proof](../../round51/pair/PROOF.md#two-free-inputs) with $a=2/5$, $b=5/4$. Here $k=a(b-1)/(b-a)=2/17$, so the required squared overlap $2/(2+k)=17/18$ is exceeded. The marginal expectation along $v$ is $x\ge1/2$. In detail, if no completion exists, the proof gives
$$
 4(1-a)r^2-2abr+(2-b)^2/2-b^2\le0,
 \qquad r=x/(1-x)\ge1.
$$
The left hand side is $19/160$ at one and strictly increasing for $r\ge1$. This contradiction proves the theorem.

## Selecting five disjoint answers

No direction can occur on three of the four inputs. Choosing it at all three, the fourth has a steered answer nonorthogonal to it by spanning. No POVM can block two nonorthogonal directions, by inserting the measurement sum in their inner product.

Now suppose each input of this party has at least eight distinct directions. For a subset of $s$ inputs, there are at least $8s$ positions and at least $2s-1$ private ones. Every other direction occurs at most twice, so the number of distinct directions in the union is at least
$$
 \left\lceil(8s+2s-1)/2\right\rceil=5s .
$$
These are Hall's conditions for five disjoint representatives per input, by using five copies of each input with the same neighbor set. In a reduction to independent projectors, at most four directions lie in any plane, so every such selection spans. More generally the argument works whenever this plane condition holds on the original lists.

At 4×4 apply the reasoning to both parties and invoke the [five-answer count](../count/PROOF.md). Thus some reduced input has at most seven positions. If $\lambda_{\min}>1/(1+2\sqrt2)$, the [coincidence bound](../../round51/pair/PROOF.md#two-free-inputs) forbids any repeated direction. In this case one can choose a spanning triple plus two other answers from lists of size at least five, with no reduction or plane condition. This proves the stronger conclusion.
