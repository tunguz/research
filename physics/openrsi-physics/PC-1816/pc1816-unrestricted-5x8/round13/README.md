# Round 13 · The second order-five six-setting family

**Seven Bob settings are excluded for every shared state in neighbourhoods of all 111 viable scan rows. The global complex-family exclusion remains partial.** The box partition proves that 51.71% of the four-parameter chart has no viable state. At the maximally entangled marginal the exclusion reaches 83.39%. All bounds allow arbitrary finite complex Bob POVMs.

Alice’s six bases are the coordinate basis and $U,DU,D^2U,D^3U,D^4U$, where $D=\operatorname{diag}(1,\zeta_5,\zeta_5^2)$. A deterministic Alice word selects one outcome from each basis. A marginal is viable if each of the 729 words can individually be excluded by some Bob measurement. To obtain a perfect game, Bob must cover every word with the same collection of seven settings.

## Exact clique numbers at the viable points

At a fixed marginal, join two words if no single Bob measurement can exclude both. A clique of size $k$ forces at least $k$ settings. Across the 111 primary inputs the exact maximum clique size has **minimum 15, median 41 and maximum 63**. The minimum occurs at the two equivalent Fourier labels at $I/3$. The maximum occurs at real-grid row 543 at its regenerated nonmaximal marginal. For the Fourier point, the round-eleven report gave a heuristic 14 and its deep-scan file recorded 8. The exact result is 15. [All 111 clique numbers and 53 diagonal comparisons](order5_h51/POINT_RESULTS.md) · [Distribution by scan stratum](order5_h51/points/README.md)

The 829-row numerical rescreen reproduced the earlier counts of 58 viable at $I/3$, 53 additional viable at a nonmaximal marginal and 718 screened out. The original scan retained no full nonmaximal matrices. A seeded rerun recovered explicit witnesses, including all five archived nonmaximal diagnostics at their reported precision. The 53 primary results certify those *specified regenerated matrices*, normalized exactly to trace one. There are also 53 independently certified diagonal comparisons. The clique number changes in 33 of those comparisons. The largest change occurs at row 43, with 42 at the full marginal and 32 at its rounded diagonal. All 164 state/parameter pairs have exact single-word viability and matching lower and upper bounds on the clique number. The 718 numerical rejections are outside that exact pointwise count. [Input specifications](order5_h51/points/inputs.json) · [Historical scan](../round11/order5_m6/results/phaseA_order5_scan_r11.json)

The exact lower bound checks every pair in an explicit clique against the continuous cone of Bob effects. The upper bound permits every pair whose compatibility has yet to be established and exhausts the resulting graph. The two bounds coincide even where some individual edges were left undecided. The two additional viable optimizer endpoints gave 31 at `near_F3_I` and 51 at `real_sym_1` (50 for its diagonal comparison), using their published rounded parameter coordinates. [Grid proof](order5_h51/grid/PROOF.md) · [Fourier and rational seed proofs](order5_h51/geometry/PROOF.md) · [Icosahedral and Peres proofs](order5_h51/points/algebraic/PROOF.md)

## Box exclusion for 6 × 7

| Round-eleven chart | Excluded at every shared state | Excluded at $I/3$, including the all-state cells |
|---|---:|---:|
| Real three-parameter slice | 295905/524288 (56.44%) | 473755/524288 (90.36%) |
| Full four-parameter complex chart | 1084377/2097152 (51.71%) | 1748751/2097152 (83.39%) |

The global test uses the nine constant-column words. Writing $q_i=\sqrt{G_{ii}}$, viability implies $|U_{ij}|q_i\le\sum_{k\ne i}|U_{kj}|q_k$ for every row and column. On each box the verifier encloses the moduli and tests whether a nonzero nonnegative $q$ can satisfy these necessary inequalities. Failure proves the absence of a viable marginal for any number of Bob settings. The fractions measure chart volume over both sheets of the specified CKM half-angle rectangle. [Box proof and chart definition](order5_h51/boxes/PROOF.md) · [Partition receipt](order5_h51/boxes/partition.json)

The local proofs address cases where viable states do exist. In 83 neighbourhoods eight pairwise incompatible words suffice. The other 28 use a weighted obstruction on 25 words. Together they cover all 111 scan labels, including both Fourier labels, for every shared state. The coordinate half-width is $1/50000$. The eight named seeds use the corresponding bound on aligned unit-column distance. In addition, 52 regular-grid centres admit wider parameter boxes at least $1/2000$ in half-width for marginals within Frobenius distance $1/10000$ of their specified diagonal state. [Local certificates and replay](order5_h51/boxes/PROOF.md#local-all-state-certificates)

At the Fourier point the previous all-state half-width grows from $1/100000$ to **$1/1100$** around the same rational chart centre, on both phase sheets. This uses the round-eleven integer forms, interval bounds on the line and plane tests, and an exhaustive seven-setting cover search on the surviving word subsets. [Fourier neighbourhood proof](order5_h51/fourier/PROOF.md)

The complex partition leaves $1012775/2097152$ of chart volume unresolved for arbitrary states before accounting for overlap with local boxes. The remaining cells can be emitted as JSONL with `verify_boxes.py --enumerate-leaves PREFIX`. The next global calculation can target those cells with new word constraints and local clique or capacity certificates. Finer subdivision of the same nine inequalities alone cannot eliminate a point with a feasible inner cone. [Partition verifier](order5_h51/boxes/verify_boxes.py)

## Replay

From the project directory, run the following with Python 3.9 or later and a C++17 compiler with 128-bit integer support (Clang or GCC). The complete replay checks file hashes, reconstructs the pointwise certificates, tests all local boxes, and rebuilds the global subdivision. It uses the standard library and the archived round-eleven inputs. Floating-point conic solvers are needed only to regenerate discovery proposals.

```sh
bash round13/verify_all.sh
```
