# PC-3461 · Independent check of the connectivity proofs, with an assessment of significance and novelty, 16 December 2026

This is the fifth review pass. It covers the 444 files added or changed after [the fourth pass](../independent-2026-12-15-exteriors/README.md). The executing agent was still writing files when the snapshot was taken at 08:06 on 16 December, and none of this material was committed.

**The new work goes at the open part of the problem. It settles the first four orders and leaves order four and above open.** Every replay that finished passed, and none of the new exclusion claims is contradicted by a known solution.

## What is new

| Item | Claim | Status of the proof |
|---|---|---|
| [Order zero](../../ORDER_ZERO_CONNECTIVITY.md) | One circle of solutions at every level 0 < K < K₀, hence no family detached from Kerr | Written argument and interval arithmetic. Lean checks the variation bounds and the panel cover. |
| [Order one](../../research/detached/positive_orders/README.md) | Complete diagram at every positive level, no detached family | Written argument and interval arithmetic, outside Lean |
| [Order two](../../research/detached/order_two/README.md) | One arc per sign at every 0 < K < K₂, none at or above K₂ | Same |
| [Order three](../../research/detached/order_three/README.md) | Complete diagram at every positive level, no detached family | Same |
| [Orders four and above](../../research/detached/general/README.md) | Open. The uniform sign rule that would have covered all orders is false, by a certified example at order eight. | — |
| [Positive Λ](../../lean/POSITIVE_GLOBAL.md) | Classification from the intrinsic horizon equation, the lens-space model and local isometries | Lean |
| [Corrected target](../../lean/SignCriterion.lean) | At fixed Λ ≠ 0, every regular solution has affine warp exactly when Λ > 0 | Lean. Not submitted. |
| [Kerr paper](../../output/pdf/PC-3461-Kerr-instability.pdf) | The growing mode as a separate five-page note, with a [literature review](../../research/exterior/kerr_evans/literature.md) | — |
| [Main paper](../../output/pdf/PC-3461-biaxial-horizons.pdf) | Abstract corrected on the area comparison | — |

## What was checked

| Claim | Check | Result | Record |
|---|---|---|---|
| The five new Lean packages that need no access-controlled files | Kernel replay on a scratch copy: `verify_kerr_throat.py`, `verify_zero_direct.py`, `verify_zero_strip.py`, `verify_zero_cone.py`, `verify_zero_face.py` | All pass, 122 axiom reports, standard axioms only | [Replays](replays.txt) |
| `affineness_iff_positive` and the positive-Λ global classification | `verify_negative.py --sign` and `verify_positive_global.py` from the project folder | Both pass in Lean and Nanoda, with 71 and 59 axiom reports and standard axioms only. | Same |
| The interval certificates for orders zero to three | Fresh integration with the project's own drivers on a scratch copy | All four orders re-integrated in full and match the saved records: order zero (16 minutes), order one with its four supplements (64 minutes), order two (2 h 34 min) and order three (about 4 h 30 min). The order-three driver ran into the three-hour limit I had set during its last stage, so that stage and the driver's closing scripts were run on their own. Every part passed, but not in a single run. No command returned a failure. | Same |
| No solution lies in a region the proofs exclude | [claims_vs_census.py](claims_vs_census.py): seventeen statements read off the proofs, tested on the 33,912 solutions of the earlier census. One has no census solution in its range. For the others, the five rows nearest each bound were re-integrated from both axes with my own integrator. | No violation. 78 of the 80 re-integrations confirmed the row, two were too sensitive for double precision. | [Output](claims_vs_census_replay.txt) |
| The reduction "one passing end per profile suffices" | Read and re-derived | Sound, given compactness at fixed order and the earlier results near each resonance. Those two inputs were not re-checked. | — |

The census test has some force. At order three and K ≤ 1/128, the proof asserts four bounds at a selected end. Among 2,002 census profiles in that range every one satisfies them at some end, and only 14 satisfy them at both. The bounds are therefore selective and still never fail.

## Novelty

Three statements were checked against the primary sources.

1. **The positive-Λ result is a two-line consequence of a published equation.** Equation (4) of [Lucietti, arXiv:1808.02727](https://arxiv.org/abs/1808.02727) is (Q³Γ‴/Γ)′ = 10ΛQ²Γ″. Multiplying by Γ″ and integrating gives −∫Q³Γ‴²/Γ = 10Λ∫Q²Γ″², which forces Γ″ = 0 when Λ > 0. That paper states the conjecture for both signs together and contains no such remark. I read the paper's HTML version to confirm both points.
2. **Nobody appears to have resolved the conjecture.** INSPIRE lists four papers citing Lucietti's letter. None concerns the locally spherical classification. Three web searches found no vacuum result with Λ ≠ 0 beyond the Kerr–(A)dS family. The nearest precedent is the static charged case in four dimensions ([Horowitz, Kolanowski and Santos, arXiv:2211.01385](https://arxiv.org/abs/2211.01385)), where new throats also appear at discrete critical sizes.
3. **The Kerr growing mode was anticipated, not computed.** [Durkee and Reall, arXiv:1012.4805](https://arxiv.org/abs/1012.4805), page 18, say their criterion is only sufficient and that the full extremal black hole might be unstable to m = 0 perturbations for any size above a lower bound. Of the 81 papers INSPIRE lists as citing them, none has a title claiming that computation. The literature review in the project reports this accurately and does not overclaim.

These searches cannot rule out unpublished work, a paper that cites neither source, or a result under different terminology.

## What was not checked

- The written arguments in the order-one, order-two and order-three notes, line by line. There are about a hundred of them.
- The rounding model of the C++ interval programs.
- The compactness theorem and the earlier upper-band results that every connectivity proof takes as input.
- `verify_global.py`, `verify_ads.py`, `verify_nonkerr.py`.
- The exploratory search in `research/detached/search.py` and the general-order notes.

## Reproduce

The run used Python 3.13 with NumPy 2.5.5 and SciPy 1.18.1.

~~~sh
python3 -B claims_vs_census.py
~~~

Run it from this folder. It takes about two minutes and imports the integrator of the second pass.
