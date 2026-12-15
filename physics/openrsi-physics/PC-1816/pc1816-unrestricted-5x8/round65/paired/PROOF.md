# Some input requires disjoint double hits or a triangle

**Theorem.** Consider a two-qutrit strategy with four inputs per party and four distinct answer directions on each input after dropping zero effects and merging parallel effects. Suppose the positive joint support contains no deterministic response. A hit means zero joint probability. For an input, collect the unordered pairs of its answers hit together by a single opposite answer **hitting exactly two slots on that input**, allowing all four opposing inputs. On at least one of the eight inputs this collection contains

* two disjoint pairs, or
* the three edges of a triangle.

All four physical effect traces on that input are strictly below one. Thus **the case with a unit effect on every input is excluded**. We allow arbitrary states and positive weights. As in [Round 61](../../round61/slots/FILTER.md) and [Round 62](../../round62/geometry/MOMENT.md), any counterexample at 4×4 already has rank-one effects, no repeated directions on one side, and a pure state with invertible Schmidt matrix.

## Choosing a distinguished slot

Suppose instead that on each input all pairs in its collection have a common slot. This includes the empty collection. The assumption is equivalent to avoiding the two alternatives above. Indeed two distinct intersecting edges are of the form $ab,ac$. If some edge avoids $a$ and meets both, it must be $bc$.

Distinguish one common slot on each input. If a unit-trace effect is present, always distinguish that effect. This is possible since all other directions then lie in its orthogonal plane, so a perpendicular to two of them hits all three. A second unit effect would leave the remaining directions parallel. An **arrow** means only one compatible reply on an opposite input. By the [arrow matching theorem](../../round61/slots/PROOF.md), an arrow target always has unit trace. Consequently

1. An answer hitting two of the three ordinary slots must hit all three and send an arrow to the distinguished slot. It cannot hit all four by invertibility and completeness.
2. An ordinary slot never receives an arrow. If it sends one, the target sends and receives no other arrows. Each source sends at most one arrow.
3. At inputs receiving an arrow the ordinary slots are genuine plane directions. We do not assume coplanarity anywhere else.

Thus the reasoning extends to inputs with no unit effect at all. An input exhibiting the required disjoint pairs or triangle cannot have a unit effect by the same argument.

## Why the preceding searches apply

Count only arrows sent by ordinary slots. Call an input **receiving** here if it receives such an arrow. This convention permits additional arrows between distinguished slots of the other inputs. Keep the ordinary slots and only the receiving distinguished slots. Any deterministic response found on these lists is also a deterministic response in the full support.

* [Round 63](../../round63/phase/PROOF.md) used only the reduced lists, points 1 and 2 above, the absence of a rectangle of four hits, and blocking all words. A rectangle is impossible because two distinct rays have just one common perpendicular and the same-side directions never repeat. Thus there must be at least four ordinary arrows, at least one in each direction.
* In [Round 64](../../round64/unit/PROOF.md) the same reduced lists give the same 514 profiles. Symmetric hits involve only receiving distinguished slots. The rank argument is only on a block whose inputs are both receiving, so point 3 suffices. Equivalently, its forbidden hit pattern already contains a rectangle of four hits. The cancellation rule uses two receiving inputs on one side and arbitrary answers on the other. The full-list case in that search only adds the two-hit lower bound per answer, allows arrows between free distinguished slots and requires full word blocking. All of these conditions are still necessary. Thus its 509 refutations apply.

Label inputs from zero, receiving ones first. Write $u_y$ for the Alice input supplying the ordinary source $p_y$ of the distinguished Bob answer $q_y$. Write $v_x$ for the Bob input supplying the ordinary source $r_x$ of the distinguished Alice answer $z_x$. Within each input assign source labels in order of their targets. The five remaining profiles are

| $u$ | $v$ | Paired inputs $(x,y)$ with $u_y=x,\ v_x=y$ | Variables | Clauses |
|---|---|---|---:|---:|
| 01 | 01 | (0,0), (1,1) | 2,590 | 30,480 |
| 012 | 01 | (0,0), (1,1) | 2,491 | 32,368 |
| 012 | 012 | (0,0), (1,1), (2,2) | 2,474 | 34,628 |
| 0012 | 023 | (0,0), (1,2), (2,3) | 2,457 | 37,266 |
| 0123 | 0123 | (0,0), (1,1), (2,2), (3,3) | 2,440 | 39,813 |

## Extending the common Gram rule

Take the [simultaneous amplitude table](../../round63/joint/PROOF.md)
$$
 K_{ij}=\sqrt{t_i s_j}\,a_i^* S b_j
$$
in Schmidt coordinates with Alice conjugated. All effects have positive physical traces $t_i,s_j$. Each weighted frame resolves the identity. For rows $p_y$ and $i$ where $i$ hits $q_y$, the inner product restricted to Bob input $y$ is zero. Indeed $p_y$ has support only on $q_y$ there. The inner product must be zero on every other Bob input since the resolution of identity gives the same row Gram.

Take another receiving Bob input $h$ and suppose each row hits an ordinary slot there, with $i\ne p_h$. Neither row can hit two ordinary slots there. The inner product restricted to its three ordinary slots is **nonzero** in either case.

* For different hit slots only one product remains.
* For the same hit slot both steered vectors have nonzero projections onto the physical plane. Both projections are perpendicular to the same plane direction, so lie on the same complex line. The ordinary weighted projectors sum to the plane projection. Their restricted inner product is therefore nonzero.

The distinguished product must cancel this sum. In particular neither row hits $q_h$. We apply the rule in both directions. The second case strengthens the earlier Gram test.

## Full support and the paired blocks

[verify.cpp](verify.cpp) now keeps all sixteen slots per party for each profile. A bit denotes a hit. The two orientations use the same bits. In addition to the preceding constraints, the formula imposes the following.

* Every answer has at least two hits, by the [filtered-triple theorem](../../round61/slots/FILTER.md). At a free distinguished slot facing an input without an ordinary arrow, all three ordinary hits are allowed, subject to point 1. No assumption is needed about whether any such arrows occur.
* Symmetric hits between sources and distinguished slots follow from $q_y\parallel Sp_y$ and $S^2=G$. For receiving inputs $x,y$ with $u_y\ne x$ and $v_x\ne y$, a hit between $p_y$ and $r_x$ forces all nine ordinary entries of $(x,y)$ compatible. Any extra hit there gives the forbidden rectangle with $p_y,r_x$.
* Every word of four answers must hit every slot at some opposite input, in both orientations. One blocking flag must hold, and each flag implies the four hit requirements. At a receiving input with the source absent from the word, at least three word positions must hit ordinary slots. The verifier thus requires every pair of positions to include one with an ordinary hit.
* In every paired block either choose $p_y,q_y$ together or choose $z_x,r_x$ together. Each such pair is compatible. For three or four paired blocks the verifier completes these choices by all possible choices on any remaining input pair and demands a hit outside the paired choices. These are direct consequences of having no deterministic response. With four paired blocks, choosing all $p_y,q_y$ gives a cross hit between a source and a different receiving distinguished slot. Simultaneously permuting input pairs puts a hit at $p_1,q_0$.
* Order unused ordinary slots within each input, and inputs with no incident ordinary arrows, by the lexicographically least row-major hit table as in [Round 63](../../round63/phase/PROOF.md#exact-boolean-check). This preserves the prescribed arrows and, for four paired blocks, the chosen cross hit. The formula only compares the first rows of interchangeable row groups. Column groups are compared as four-column strips in row-major order.

The argument does not assert that these are sufficient conditions for physical realization. Each of the five formulas is contradictory.

## Independent proof check and replay

[replay.py](replay.py) sends the generated clauses to CaDiCaL through PySAT to obtain a fresh proof. A separate C++ invocation regenerates the original clauses from the profile. [rup.hpp](rup.hpp) checks the proof by reverse unit propagation. It accepts a new clause only if it already holds, is a copy of an active clause, or negating all its literals gives a contradiction by unit propagation. Temporary assumptions are undone after each check. Permanent unit implications can be retained even if clauses are deleted, as they follow from the original formula. Deletions remove copies and cannot supply an extra constraint. Acceptance requires a contradiction without temporary assumptions. Empty proof input and an invalid first inference are negative controls. A search cutoff, satisfiable return or failed proof check fails the replay.

Use a C++17 compiler and Python with `python-sat==1.9.dev27` (tested with Python 3.12). For a new environment run these commands from the project directory.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-sat==1.9.dev27
PYTHON="$(pwd)/.venv/bin/python" sh round65/paired/verify.sh
```

With PySAT already available in the active environment, just run `sh round65/paired/verify.sh`. This checks the five new contradictions and takes several minutes. The earlier profile reductions have separate replays in [Round 63](../../round63/verify_all.sh) and [Round 64](../../round64/unit/verify.sh).
