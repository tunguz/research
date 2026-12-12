# PC-1816 after Round 60

**Assessment on 12 December 2026, covering Rounds 51–60.** I use the [Round 50 review](../progress50/README.md) as the baseline. The test I set then was to settle unrestricted 4×4. I missed it. Both before and now, **16 to 45** is the interval supported here for the original problem. No smaller game, no higher general lower bound and no complete exclusion of any of the three target sizes came out of these ten rounds.

There are three results worth retaining even if the project stops today. Four inputs fail against three answers per measurement at every state. At maximal entanglement, four inputs require exactly twelve opposite inputs even when arbitrary finite measurements are allowed. With projective measurements on both sides at maximal entanglement, at least 36 question pairs are necessary. These statements handle arbitrary complex directions in their stated models. None needs a bound on the number of incidences at a direction. That is a substantial improvement over the low-incidence case splits assessed last time.

## What changed for the minimum

The cost is the product of the two input counts. The [Cabello 5×9 construction](https://arxiv.org/abs/2508.07335) supplies 45 in every row. The [original fixed-basis assignment](../../../pc1816-research-prompt.txt) was already answered before this period. Nine Bob settings are necessary even optimizing over the state for those particular five Alice measurements. That fact earns no credit as new progress here.

| Allowed strategy | Current interval | Smallest open size | Reason for the lower endpoint |
|---|---:|---:|---|
| Any state, arbitrary finite POVMs | **16–45** | 4×4 | Earlier exclusion of at most three inputs on either side |
| Any state, projective measurements on both sides | **25–45** | 5×5 | [Round 53](../../round53/README.md) removes every four-input strategy in this class |
| Maximal entanglement, arbitrary finite POVMs | **25–45** | 5×5 | [Round 57](../../round57/README.md) makes the four-input cost at least 48 |
| Maximal entanglement, both sides projective | **36–45** | 6×6 | [Rounds 51](../../round51/README.md), [55](../../round55/README.md) and [56](../../round56/README.md) remove 5×5, 5×6 and 5×7, in addition to Round 53 |

The second and third rows impose different assumptions. A strategy can violate both by using a nonuniform marginal and a measurement with four or more outcomes. The lower bounds do not combine to give 25 in the first row.

By exchanging parties, take the smaller input count first. Fewer than four on either side was already impossible. Repeating inputs pads every smaller candidate below 45 to one of the following three sizes. For an optimality proof at 45, the missing work is precise.

| Target | What now holds | What remains |
|---|---|---|
| **4×11** | Excluded for every state if each Bob measurement has at most three nonzero answers. Also excluded for every finite POVM at maximal entanglement and in a small neighborhood. | Nonuniform full-rank states outside that neighborhood with a larger Bob measurement. Even 4×4 remains possible under the proved conditions. |
| **5×8** | At maximal entanglement with projective measurements, the five Alice bases must be disjoint in rays. At least one axis used by both parties must be perpendicular to an Alice ray in a different basis. | That projective case is unfinished. Free states and general POVMs extend much further. |
| **6×7** | Some necessary incidence conditions, including the [selected-triple test](../../round51/frames/PROOF.md). | No comparably strong exclusion here. Even maximally entangled projective 6×6 is open in this work. |

## What was valuable

**[Round 53](../../round53/triple/STATES.md) and [Round 57](../../round57/four/PROOF.md) are the strongest results.** An Alice word chooses one answer at every Alice input. A Bob measurement blocks it when each of its answers is forbidden by some chosen Alice answer. A single word no measurement blocks yields a deterministic classical response.

Round 53 forces a word for which no three of its four choices suffice to block it. Bob therefore needs a measurement with at least four nonzero answers even if he has arbitrarily many inputs. The state is free. This removes the entire projective branch on four inputs.

Round 57 proves rigidity for arbitrary finite measurements at maximal entanglement. If every word is blockable, the four Alice measurements reduce to the four mutually unbiased bases. Twelve specific opposite measurements are then required and twelve suffice. This solves the four-input problem in a natural model, including the equality case. It also explains the failure of an approach that tries to replace every four-choice obstruction by a three-choice one.

**[Rounds 52](../../round52/count/PROOF.md) and [60](../../round60/four/PROOF.md) work together on the unrestricted case.** For four inputs and any state, the opposite answers forbidden by any pair of rank-one answers from distinct inputs must span three dimensions. A repeated direction would confine them to a plane. In the original measurements the ranges of nonzero effects on different inputs must have trivial intersection. In 4×4 this applies on each side. The earlier two-sided count now forces at least one of the eight inputs to have at most four distinct directions after rank-one refinement and merging parallel terms. If all eight had five available, the selected lists could block at most 1,247 words with multiplicity against 1,250 required. Short lists still evade this count. Round 53 also forces a measurement with at least four answers on each side.

The [Round 60 addendum](../../round60/stronger/PROOF.md) gives an exact state restriction. For a reduced state $G$ of a four-input pure strategy, $3\operatorname{tr}G^2-1<0.017625$, so $\operatorname{tr}G^2<0.339209$. This is much stronger than the [older C2 purity cap](../../round6/rigidity_c2/REPORT.md) near 0.471696. However, the variable used by Round 57 is $r=\|3G-I\|_{\rm op}$. The new restriction gives $r<0.188$ by tracelessness, whereas the exclusion reaches $r\le1/8{,}000{,}000$. The two radii differ by a factor of about **1.5 million**. This comparison measures the mismatch of sufficient estimates. It says nothing about the fraction of possible strategies left. There is no proved iteration taking the upper estimate to zero.

**[Rounds 51](../../round51/five/PROOF.md), [55](../../round55/six/PROOF.md) and [56](../../round56/seven/PROOF.md) produced real lower bounds.** In the maximally entangled projective class the lower bound went through 30, 35 and 36. The final five-against-seven enumeration covers all 7,042 abstract Alice diagrams with a positive control for Cabello. Some expensive earlier four-input work was superseded by the more general theorems. The five-input exclusions remain consequential for this restricted problem. A hypothetical 5×8 exclusion alone would still leave 6×6 and 6×7.

## Where effort went sideways

* [Round 54](../../round54/README.md) proves a real-vector selection theorem, with a perturbation bound. Its hypotheses are particularly restrictive for general complex qutrits. It contributed little to the global minimum.
* The [correlated Hesse example](../../round52/barrier/HESSE.md) identified a real limitation of one averaging method. The older near-uniform projective 4×4 estimate was later subsumed. Counting both as independent steps toward a global lower bound would overstate progress.
* [Rounds 58](../../round58/README.md) and [59](../../round59/README.md) help a projective 5×8 proof. The former eliminates the 4,038 diagrams with repeated rays. The latter resolves the case without the required cross incidence, including 38 distinct lists left by the order tests. The reduction to diagrams uses orthonormal bases in one common space. It has no established extension to arbitrary POVMs and nonuniform states.
* [The unfinished follow-up](unfinished/README.md) has complete computer records on 2,215 of the other 3,003 diagrams. The overlap tests reject all 41 distinct diagram-list pairs returned there. The remaining 788 include particularly expensive diagrams. There is no complete theorem or independent completeness audit for this extension. Diagram counts, search nodes and runtime are poor measures of distance to a proof.
* Searches for stronger spectral estimates were stopped at the last finished integer certificates. The latest bounds are useful as inputs to another proof. Continuing to narrow a scalar interval without a mechanism that closes it risks repeating the earlier spectrum-by-spectrum detour. Abstract candidate supports alone also supply no quantum construction.

## Decision

For the original problem, prioritize one measurable result. An unrestricted 4×4 exclusion raises the lower bound from 16 to 20 by integrality and the earlier three-input theorem. A valid 4×4 game settles it at 16. The strongest route presently available is to use **both** parties' four-input constraints on the same pattern, beginning with a three- or four-direction input forced by the count. Require positive measurement weights and a single compatible state. One-sided blockability tests allow a different hypothetical opposite measurement for every word. That relaxation loses exactly the four-measurement budget.

A proof that four-input blockability forces $G=I/3$ would be stronger and would settle 4×11 via Round 57. I have no argument that the existing hierarchy must yield it. I would budget further effort on that approach only for a new argument controlling all remaining marginals together. I would pursue the large 5×8 enumeration separately if a projective result is itself valuable. It does not address 6×7 or transfer automatically to the full problem.

## Verification and status

Each round has a local proof, a SHA-256 manifest and a replay script. [Round 60](../../round60/verify_all.sh) includes the polynomial identities, the shorter 198-square certificate, the two-sided enumeration and the stronger chain of 250, 223 and 227 squares. The chain also replays C2. The analytic reductions still require mathematical review. Successful integer checks are evidence for the stated theorems under those reductions, with no independent peer review or official acceptance implied.

The [search archive](unfinished/README.md) contains the partial logs, source and restart list. All research searches launched for this work were stopped or completed at the reporting cutoff. No incomplete run contributes to a stated lower bound.
