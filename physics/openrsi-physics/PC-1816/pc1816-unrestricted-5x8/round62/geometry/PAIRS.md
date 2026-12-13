# A nonreal trace on two inputs

At 4×4 with four distinct directions per input, assume there is no deterministic response. Work on either player separately. Write $Q_a=aa^*$ for the projector of a unit physical ray, with its effect trace divided out.

**At least one pair of inputs on that player has three projectors, two from one input and one from the other, with**
$$
 \operatorname{Im}\operatorname{tr}(Q_r Q_s Q_b)\ne 0.
$$
This is basis independent. Thus a deterministic response exists if, on even one player, every two inputs can be made real together, allowing the basis to change for every pair. The [moment bound](MOMENT.md) by itself concerns one basis for all four.

The table counts unordered input pairs. A witnessed pair has a nonreal trace as above. For a pair let $N$ count opposite answers hitting at least three of its eight slots, counting each such answer once. The last column bounds the sum over all six pairs. A unit effect means a rank-one effect of trace one.

| Inputs with no unit effect | Minimum witnessed pairs | Upper bound on sum of $N$ |
|---:|---:|---:|
| 0 | 1 | 36 |
| 1 | 1 | 38 |
| 2 | 2 | 39 |
| 3 | 2 | 39 |
| 4 | 3 | 36 |

## Inputs with no unit effect

Each measurement individually admits a real orthonormal basis by the [four-column relation](PROOF.md#geometric-proof). In that basis take real unit representatives. With no unit effect, all pairs of its rays have nonzero inner product. Indeed the weighted Gram matrix is $I-dd^*$ with every $|d_i|^2=1-t_i>0$ for effect traces $t_i$.

If every trace formed by two such rays and an outside ray $b$ is real, all nonzero inner products of $b$ with the frame have a common phase modulo sign. This follows from
$$
 \operatorname{tr}(Q_r Q_s Q_b)=(r^*s)(s^*b)\overline{(r^*b)} .
$$
Completeness expresses $b$ as the weighted sum of the frame vectors with these inner products as coefficients. Thus $b$ is real up to phase in this very basis. If one input with no unit effect belongs to no witnessed pair, all four inputs would be real in its basis, contradicting the moment bound.

For counting, represent a real orthonormal basis by the antiunitary conjugation that fixes it. Conjugations differing by a unit scalar give the same real rays. An input with no unit effect determines its conjugation up to that scalar. The product of any two such conjugations is unitary and fixes the four rays projectively. Since nonorthogonal eigenvectors of a unitary have the same eigenvalue and the four rays span, the product is scalar. Consequently two inputs without unit effects are either in the same class of conjugations or are a witnessed pair.

## Inputs with a unit effect

If $e$ is a unit effect direction, the three other directions are in $e^\perp$ by positive completeness. They are distinct, span that plane and are pairwise nonorthogonal. Indeed an orthogonal pair would require the third effect to be diagonal in that pair's basis, repeating a direction. This also proves uniqueness of $e$.

If two different classes of conjugations both make this input real, their product has a double eigenvalue on the plane and a different eigenvalue on the axis $e$. Thus there cannot be a second input with a unit effect real under those same two conjugations. Its axis would have to coincide with $e$, forbidden by [Round 60](../../round60/four/PROOF.md).

Suppose now **all four inputs have unit effects**. Designate their unit effects in the [phase test](PROOF.md). Some blocker has an opposite steered answer $p$ hitting the designated axis $e$, with
$$
 2\left|\operatorname{Im}(\bar p_1 p_2)\right|>1/340
$$
in real orthonormal coordinates on $e^\perp$. This answer cannot hit any of the three real plane directions there, as its perpendicular line in the plane would then be real. By the [two-hit theorem](../../round61/slots/FILTER.md) it hits a direction $b$ from a different input. The projection $z$ of $b$ into $e^\perp$ is nonzero by distinctness. Since $z$ is perpendicular to $p$, it is proportional to $(-\bar p_2,\bar p_1)$, so $\operatorname{Im}(\bar z_1 z_2)\ne0$. For any two of the original three plane rays $r,s$,
$$
 \operatorname{Im}\operatorname{tr}(Q_r Q_s Q_b)
 =(r^Ts)\det[r,s]\operatorname{Im}(\bar z_1 z_2)\ne0 .
$$
This proves the assertion even with the independent phase choices on all four axes.

## Counting the pairs

By the [eight-slot argument](../gram/PROOF.md#exactly-one-unit-effect-and-one-forced-reply-at-equality), $N\le7$ and equality requires one input with a unit effect and one without, real together. With all inputs of the same kind, $\sum N\le36$ follows immediately.

For $k=1,2,3,4$ inputs without unit effects, [pairs.py](pairs.py) lists their partitions by conjugation class. It assigns to each remaining input the subset of these classes that make it real. If there is just one class, at least one input must be outside it. Two subsets cannot intersect in two classes by the axis argument. Each mixed pair with membership can raise the bound of 36 by one. Each mixed pair without membership and every pair from different classes contributes a witnessed pair. The four finite counts give the table, without needing to decide which of these assignments can be realized by rays.
