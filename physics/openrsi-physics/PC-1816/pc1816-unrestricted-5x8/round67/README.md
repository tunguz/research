# Round 67 · Five and six inputs

**The unrestricted minimum is still between 25 and 45.** No smaller game or full exclusion was found. This round constrains both remaining input sizes without choosing particular measurements. Two additional results use more restrictive hypotheses.

## The shared state

Write $g=\operatorname{tr}(G^2)$ for reduced-state purity and $s_1\ge s_2\ge s_3$ for Schmidt amplitudes. The [new purity theorem](state/PROOF.md) gives these necessary conditions for arbitrary shared two-qutrit states and finite POVMs.

| Inputs | Purity | Least eigenvalue of $G$ | Largest eigenvalue | $s_3/s_1$ |
|---|---:|---:|---:|---:|
| 5×8 | $<0.4551$ | $>0.0484$ | $<0.6183$ | $>0.3156$ |
| 6×7 | $<0.4731$ | $>0.0280$ | $<0.6386$ | $>0.2388$ |

The previous general amplitude bounds were $2/19$ and $2/23$. The new bounds use just one player's input count and also apply when the opposite input count is larger. For example the full-rank spectrum $(0.6,0.3,0.1)$ has purity $0.46$, satisfies the earlier Schmidt triangle and amplitude tests, and is now excluded for any five-input party. The maximally entangled state has purity $1/3$ and survives both tests.

The proof maximizes a quadratic function of a word, the choice of one answer at each input. Replacing each answer in turn gives inequalities against a single matrix. Every blocked word must admit a convex mixture of its steered projectors having purity at most one half. Using that mixture, then comparing maxima of the quadratic function at different parameter values, bounds the purity of the common marginal. There is also a [test for each partial word](state/PROOF.md#a-bound-on-every-partial-word). Both forward and backward rational calculations give the same bounds.

## The measurements

The [simultaneous reduction](covers/PROOF.md) permits both players' measurement weights and the state to change while preserving the absence of a deterministic response. A 5×8 example would imply one with at most **37 and 64** rank-one slots on the respective sides. At 6×7 the caps are **46 and 55**. In each case one can require a one-dimensional intersection of the linear spans of each player's input projectors. A separate polygon argument shows that in **every** refinement a party with projector span dimension $r$ needs at least $r+3$ distinct directions.

The [conic theorem](conic/PROOF.md) excludes $r\le5$ at maximal entanglement and nearby for both remaining sizes. Thus in this range each player needs at least six linearly independent projectors and at least nine distinct directions. At arbitrary states $r\le4$ is impossible and $r=5$ forces real coordinates on a nonsingular conic. The proof uses a family of overlapping arcs. Any input can miss at most one arc, so some arc contains a choice from every input. The exact check proves that no opposite measurement can block these choices in the stated distance range.

## More restricted exclusions

* [Repeated eigenray and three Fourier bases](pin/PROOF.md). In this 5×8 family the other two measurements can have arbitrary planar companion POVMs and the opposite measurements are free. Five opposing inputs can block the 27 words selecting both repeated answers in a range of spectra. Including the other answers rules out the entire family for eight inputs.
* [Shared directions in projective 5×8 at maximal entanglement](proj/PROOF.md). The players must share at least three rays, including at least two nonorthogonal pairs. Cabello's 5×9 construction has three shared rays that are mutually orthogonal. The new enumeration excludes that pattern at 5×8 regardless of the coordinates.

## Replay and scope

Run from the directory containing the rounds, with assertions enabled in standard-library Python 3.9 or later. The projective search also needs a C++17 compiler.

~~~sh
(cd round67 && shasum -a 256 -c SHA256SUMS)
sh round67/verify_all.sh
~~~

The replay checks the new computations. The proofs above supply the analytic steps. The projective search uses the diagram and search routines from the [earlier archive](../review/progress60/unfinished/README.md) and the results of Rounds 56, 58 and 59. It reads no prior search logs or unfinished certificates. The geometric and dimension arguments use the earlier two-plane and four-input theorems. The state proof only needs the one-word purity criterion.

The remaining difficulty is controlling how often the same opposing input can block different words. The purity theorem allows each word its own measurement. The known Cabello example passes that necessary test and still needs nine opposing inputs. An argument deciding between eight and nine must constrain the measurements shared across words or supply an actual smaller construction.
