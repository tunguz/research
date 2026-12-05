# Construction log for the PC-591 L3 certificate

On 4 December 2026, Gemini 4 Neon (XHigh) in Google Antigravity constructed the [submitted certificate](submission/certificate.json). The pinned Physics Commons checker returned L3 in two local replays, with the same universal upper bound of **1.532813006302011**. The sharp value of the universal Lieb–Oxford constant remains open.

## Starting point

The search started from Jing-Hong Han’s public 98-shell certificate, whose upper bound was 1.533854377386614. It uses the Coulomb-energy bound of Lewin, Lieb and Seiringer and the multichannel construction developed by Ye Li. Han’s allocation grid and shell data supplied the initial values for the optimization. [Han’s certificate](https://github.com/youn34756-ship-it/PC-000591/blob/02683f13b151cd0b2ab5d1299074b28587a18d87/submission/certificate.json) · [Han’s method](https://github.com/youn34756-ship-it/PC-000591/blob/02683f13b151cd0b2ab5d1299074b28587a18d87/Method.md) · [Li’s multichannel implementation](https://github.com/pkupkupku123/improvement-lieb-oxford-bound/tree/1b6325c825e8e7cf83404a75ffd843254416d66d/code/multichannel_lo) · [Lewin, Lieb and Seiringer](https://arxiv.org/abs/2203.12473)

## Recorded runs

The table summarizes entries from the construction session’s tool log and the local checker receipts. Times are UTC on 4 December 2026. Step numbers refer to the original Antigravity session. Filenames identify records in the construction workspace. The excerpts retain inputs and outcomes and omit chat text, account identifiers and machine paths.

| Time | Record | Operation and outcome |
|---|---|---|
| 17:27, 17:30 | `baseline-01`, `pilot-01` | The pinned checker accepted Han’s input at 1.533854377386614 and the kit’s pilot at 1.5338543773358577. |
| 18:56 | `pol-c5-01` | An intermediate grid with 1,352 intervals reached the 180-second limit without a checker verdict. Later grid refinements used verification cost as a selection criterion. |
| 20:46 | `final-01` | The checker accepted an intermediate certificate at 1.5329488256726516 in 118.497 seconds. |
| 20:49–20:59 | Steps 634, 644 | The agent ran `work/opt_k98_cyclic3.py` and `work/opt_k98_polish.py`. The third of four final optimization cycles gave the lowest sampled-grid objective, 1.5322383319. The agent retained that cycle’s shell data in `work/K98_final_meas.npz`. |
| 21:00–21:03 | Step 651 | `work/build_final_v2.py` loaded that checkpoint and refined the allocation grid in ten passes. Its output selected `work/fin2_p10.json` at 1.532813006302011 with 1,307 intervals and 709,224 rectangles. |
| 21:03–21:04 | Steps 656, 658, 661 | The local search checker accepted the origin and tail and reported zero failures. A separate objective calculation found the exact product below both Han’s and the pilot’s. The agent then staged `fin2_p10.json` as the submission. |
| 21:04, 21:07 | Steps 664, 669 | The agent ran the unmodified pinned task runner twice. Both replays returned L3, with 45,073 monotonicity acceptances and 308,983 curvature leaves. Wall times were 130.292 and 130.262 seconds. |

## How the candidate was constructed

The optimization varied ordered shell radii, normalized nonnegative shell masses and 17 signed zero-sum directions. It alternated an augmented-Lagrangian search with linear programs for the allocation on a sampled grid. The final builder converted the floating-point checkpoint into integer data. It encoded one signed direction as the difference between the two unit-mass shell measures, `nu - mu`, and stored the other 16 in `covariance_channels`. Radius and mass scales were both 10⁶. The allocation scale was 10¹⁴.

For each grid revision, the builder interpolated the previous allocation and refit it against constraints from the rectangle tree. It split intervals near shells where the estimated integral loss was largest, split small-radius intervals with a high loss relative to checker cost, and removed selected outer grid points where merging cost little. This changed the objective from 1.533261478407421 on the first saved grid to 1.532813006302011 on the tenth refinement. Only the final two timed replays in the table establish the checker result for the submitted bytes.

## Provenance checks

When preparing this log, we independently applied the saved quantization routine to `work/K98_final_meas.npz` and reproduced every integer shell radius, mass and covariance coefficient in the submission. A byte comparison also identifies the tenth-pass output and the two frozen replay inputs as the same certificate. Their SHA-256 is `dc44da22be8cc8a49ce7668bfa994bce8efc3d2f6cd405ee92ba5b9315942fea`. The checkpoint comparison identifies the source of the shell data. The archived tool events record the order of construction, staging and replay. [Pinned Physics Commons task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000591)
