# PC-3461 · Independent check of the Kerr instability proof and the exterior studies, 15 December 2026

This is the fourth review pass. It covers everything added after [the third pass](../independent-2026-12-14-perturbations/README.md): the 354 Lean modules behind [`kerr_mode_instability`](../../lean/EvansKerrInstability.lean), seventeen new folders under [research/exterior](../../research/exterior/README.md), and the [sign map](../../research/spectrum/zero_sign/README.md) for the small eigenvalue.

**Every number tested was reproduced, and the Lean proof replays from a clean build.** None of the new material bears on the classification that PC-3461 asks for. The last section says where that question stands.

## Results

| Claim | Check | Result | Record |
|---|---|---|---|
| Lean proves a growing, non-gauge, biaxial mode of extremal equal-spin Kerr–AdS₅ at r₊² = 7/5 with rate between 0.00282020163615369383 and 0.00282020163615369385 | `python3 -B lean/verify_evans.py` on a scratch copy: fresh temporary build, every module compiled with warnings as errors and replayed by `leanchecker` | All 354 modules replayed in 22 minutes. The 877 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Every source hash and axiom report matches [the recorded transcript](../../lean/results/evans.txt). | [Summary](evans_kernel_replay.txt) |
| The theorem says what the prose says | Read the definitions the final statement rests on | The background is the standard equal-spin metric with the double root proved at y = 0. The field equation is Ric + 4g built from ordinary coordinate derivatives of the metric, with the first variation required to vanish. The horizon condition is a smooth extension to y = 0 in an advanced chart. The boundary condition is ρ²(g + εh) = ḡ + ερ⁴C with ḡ independent of ε. The gauge exclusion covers every C¹ periodic vector field on every collar of the horizon. I did not read the 354 modules line by line. | — |
| The interval calculation outside Lean gives determinants of opposite sign at the two rates | Replay of `kerr_evans/evans.py` | 9.9102998887863612·10⁻⁸ and −1.39454474217375997·10⁻⁷, as recorded | [Replays](astra_replays.txt) |
| A second reduction with ten physical variables gives the same rate | Replay of `kerr_master/shoot.py` and `taylor.py` | 0.0028202016361538 from six shooting configurations, 0.00282020163615369383830852185 from the Taylor transfer | Same |
| Compact initial data of negative canonical energy exist at the same seed | Replay of `kerr_variation/certify.py` | Total −0.00950887922 | Same |
| The Python comparisons with the Lean tables pass | Replay | Five pass. `lean_boxes.py` and `check_lean_trials.py` stop on a guard under python-flint 0.9.0 and pass under 0.6.0, with output identical to the record. | Same |
| The small eigenvalue λ₂ changes sign on three curves near the first seed, and the horizon with λ₂ > 0 has the least area of the three at equal spins | [zero_sign_check.py](zero_sign_check.py): my own background solver and my own Durkee–Reall operator, at seven of the quoted points | All quoted values reproduced to the digits given. The partner horizon has the same two spins to 3·10⁻¹⁰. | [Output](zero_sign_check_replay.txt) |
| On the curve λ₂(N) = 0 the lowest eigenvalue reaches −1/4 at (τ, a) = (2.420347416, 0.02913037217) | Same script | λ₁ = −0.249999998, λ₂ = +1·10⁻⁹ | Same |
| Exact and interval checks of the deformed-boundary series | Replays of `source_shape`, `driven`, `deformed` | All pass | [Replays](astra_replays.txt) |
| Residuals of the stored finite-amplitude exteriors | Replay of `finite/validate_finite.py` | Reproduces the table in [finite/README.md](../../research/exterior/finite/README.md) | Same |
| Stored quasinormal-mode data are self-consistent | Replays of the `verify` scripts in `qnm`, `qnm_axis`, `qnm_invariant`, `qnm_kerr`, `qnm_energy`, `qnm_throat` | All pass | Same |
| Earlier classification proofs still replay | `lean/verify_positive.py`, `verify_negative.py`, `verify_lens.py`, `verify_projection.py` | All pass in Lean and Nanoda | Same |

## Reading of the results

1. **The Kerr result is about Kerr.** It is a property of the known black hole at one size. The notes say this, and the numerical continuation to three non-Kerr exteriors finds the same mode there with rates within 13%. It is not evidence for or against the new horizons.
2. **The growing mode is not the near-horizon instability of Durkee and Reall.** Their matrix (B.58) at X = 7/5 with κ = 2 and zero fibre charge has lowest eigenvalue −0.1778, well above −1/4. The window where κ = 2 violates the bound is 0.429 < X < 0.555. The throat is therefore stable in this sector and the mode needs the whole exterior. If the result is new it deserves its own literature check and its own note. Two web searches did not turn up a prior report of it. I did not open the candidate papers, so whether it is new is unconfirmed.
3. **The sign map answers the question raised in the third pass.** The local theorem is an argument I read but did not check line by line. The numbers behind it are right.
4. **The exteriors are numerical candidates.** Three symmetric order-one solutions and two tilted order-zero ones match a smooth horizon collar to a deformed conformal boundary with small residuals. The formal series in amplitude exists at three seeds to all orders and convergence is open. This is the natural setting, and it supports existence, but there is no existence proof and each horizon needs its own boundary metric.
5. **The public draft has not caught up.** The abstract of the [13-page draft](../../output/pdf/PC-3461-biaxial-horizons.pdf) still says the first new family has larger area than Kerr–AdS at fixed angular momenta. The corrected sentence is only in the [revision](../../output/pdf/PC-3461-biaxial-horizons-revision.pdf), which is still marked as an anonymous review copy.

## Where the original problem stands

The problem asks two things: whether every such horizon is a Kerr–(A)dS throat, and for a classification up to isometry including lens-space quotients.

| Part | Status | Basis |
|---|---|---|
| Is every solution Kerr–(A)dS? | Answered. Yes for Λ > 0. No for Λ < 0. | Lean, replayed here and in the first pass |
| Classification for Λ > 0 | Explicit | Lean for the orbit data. The global isometry arguments are written proofs. |
| Classification for Λ < 0 | Implicit only. Solutions correspond to the zeros of an analytic matching condition in three parameters, with lens labels. | Lean for the correspondence. I replayed the orbit-data part, not the global geometric part. |
| Structure of that zero set | Open. Whether any component is detached from Kerr is not known. Full diagrams at intermediate angular constant and the numerical cutoffs are missing. | [The project's own status report](../../NEGATIVE_PROGRESS.md) |
| Registered Lean target | Cannot be met. It asserts affine Γ for both signs, which is false for Λ < 0. The checker accepts only a proof of that statement. | [FORMAL_SCOPE.md](../../FORMAL_SCOPE.md) |
| Submission and outside review | None | Same |

Nothing added since the third pass changes any row of this table.

## What was not checked

- An independent derivation of the Kerr perturbation equations. The assurance rests on the Lean kernel and on my reading of the top-level definitions.
- Whether the Kerr instability is new. Two searches are not a literature review.
- The written proofs in `zero_sign`, `driven/formal.md`, `kerr_admissibility` and `global.md`.
- Any fresh solve of the nonlinear exteriors or the quasinormal-mode searches. Only the stored data were tested.
- `lean/verify_global.py`, `verify_ads.py` and `verify_nonkerr.py`.

## Reproduce

The runs used Python 3.13 with SymPy 1.14.0, NumPy 2.5.5, SciPy 1.18.1 and mpmath 1.3.0. The Lean replay needs the pinned toolchain and Mathlib cache described in [lean/EVANS.md](../../lean/EVANS.md).

~~~sh
python3 -B zero_sign_check.py
~~~

Run it from this folder. It takes about four minutes and imports the scripts of the third pass.
