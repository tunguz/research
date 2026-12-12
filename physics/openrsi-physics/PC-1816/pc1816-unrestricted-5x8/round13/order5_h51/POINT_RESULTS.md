# Exact clique numbers at the viable H₅,₁ scan points

Across the 111 primary marginals, the full 729-word incompatibility graph has minimum **15**, median **41** and maximum **63**. The two minima occur at the Fourier-equivalent scan IDs 0 and 17. The maximum occurs at real-grid ID 543. Every primary marginal therefore needs at least 15 opposing POVMs. This pointwise calculation covers the listed marginals. [Uniform box bounds](../README.md)

The scan ID is the zero-based position in round eleven’s 829-row parameter grid. The primary marginal is $I/3$ at 58 points. At the other 53 points it is a reconstructed full Hermitian witness, stored exactly by its binary entries and normalized to trace one. Round eleven retained only summary diagnostics for those witnesses. The last column gives the separate maximum at the rounded diagonal marginal, using rational weights with denominator $10^8$. A dash means the primary marginal is already $I/3$. [Exact inputs](points/inputs.json) · [Round-eleven scan](../../round11/order5_m6/results/phaseA_order5_scan_r11.json) · [Clique word IDs and graph hashes](points/graph_maxima.json)

## Algebraic seeds

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 0 | `F3` | $I/3$ | 15 | — |
| 1 | `H0` | Reconstructed | 34 | 34 |
| 2 | `U_ico_p0` | $I/3$ | 44 | — |
| 3 | `U_peres_p0` | $I/3$ | 41 | — |
| 4 | `U_ico_p1` | $I/3$ | 44 | — |
| 5 | `U_peres_p1` | $I/3$ | 32 | — |
| 6 | `U_ico_p2` | $I/3$ | 44 | — |
| 7 | `U_peres_p2` | $I/3$ | 41 | — |

## Fourier phase slice

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 11 | `F3_d30` | Reconstructed | 47 | 46 |
| 16 | `F3_d80` | $I/3$ | 36 | — |
| 17 | `F3_d90` | $I/3$ | 15 | — |
| 18 | `F3_d100` | $I/3$ | 36 | — |
| 23 | `F3_d150` | Reconstructed | 47 | 46 |

## Fourier neighbourhood

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 27 | `eps0.01_0` | $I/3$ | 30 | — |
| 28 | `eps0.01_1` | $I/3$ | 30 | — |
| 29 | `eps0.01_2` | $I/3$ | 30 | — |
| 30 | `eps0.01_3` | $I/3$ | 32 | — |
| 31 | `eps0.01_4` | $I/3$ | 30 | — |
| 32 | `eps0.01_5` | $I/3$ | 30 | — |
| 33 | `eps0.01_6` | $I/3$ | 30 | — |
| 34 | `eps0.01_7` | $I/3$ | 30 | — |
| 35 | `eps0.01_8` | $I/3$ | 30 | — |
| 36 | `eps0.01_9` | $I/3$ | 30 | — |
| 37 | `eps0.04_0` | Reconstructed | 41 | 37 |
| 38 | `eps0.04_1` | $I/3$ | 31 | — |
| 39 | `eps0.04_2` | Reconstructed | 40 | 33 |
| 40 | `eps0.04_3` | $I/3$ | 30 | — |
| 41 | `eps0.04_4` | Reconstructed | 42 | 34 |
| 42 | `eps0.04_5` | $I/3$ | 31 | — |
| 43 | `eps0.04_6` | Reconstructed | 42 | 32 |
| 44 | `eps0.04_7` | $I/3$ | 30 | — |
| 45 | `eps0.04_8` | Reconstructed | 41 | 39 |
| 46 | `eps0.04_9` | $I/3$ | 30 | — |
| 47 | `eps0.1_0` | $I/3$ | 30 | — |
| 49 | `eps0.1_2` | Reconstructed | 39 | 42 |
| 51 | `eps0.1_4` | $I/3$ | 38 | — |
| 52 | `eps0.1_5` | $I/3$ | 31 | — |
| 53 | `eps0.1_6` | Reconstructed | 38 | 36 |
| 56 | `eps0.1_9` | $I/3$ | 31 | — |
| 58 | `eps0.2_1` | Reconstructed | 42 | 34 |
| 60 | `eps0.2_3` | $I/3$ | 31 | — |

## Complex grid

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 109 | `g_0.12_0.3_0.26_0.25_1` | Reconstructed | 50 | 50 |
| 115 | `g_0.12_0.3_0.39_0.25_1` | Reconstructed | 48 | 48 |
| 116 | `g_0.12_0.3_0.39_0.25_-1` | Reconstructed | 51 | 49 |
| 117 | `g_0.12_0.3_0.39_0.65_1` | $I/3$ | 51 | — |
| 118 | `g_0.12_0.3_0.39_0.65_-1` | $I/3$ | 47 | — |
| 119 | `g_0.12_0.3_0.39_0.95_1` | $I/3$ | 46 | — |
| 120 | `g_0.12_0.3_0.39_0.95_-1` | $I/3$ | 42 | — |
| 147 | `g_0.26_0.2_0.26_0.65_1` | Reconstructed | 47 | 44 |
| 148 | `g_0.26_0.2_0.26_0.65_-1` | Reconstructed | 41 | 40 |
| 149 | `g_0.26_0.2_0.26_0.95_1` | $I/3$ | 40 | — |
| 150 | `g_0.26_0.2_0.26_0.95_-1` | $I/3$ | 45 | — |
| 153 | `g_0.26_0.2_0.39_0.65_1` | Reconstructed | 42 | 40 |
| 154 | `g_0.26_0.2_0.39_0.65_-1` | $I/3$ | 37 | — |
| 155 | `g_0.26_0.2_0.39_0.95_1` | Reconstructed | 42 | 42 |
| 156 | `g_0.26_0.2_0.39_0.95_-1` | Reconstructed | 38 | 38 |
| 163 | `g_0.26_0.3_0.26_0.25_1` | Reconstructed | 51 | 51 |
| 200 | `g_0.39_0.2_0.26_0.25_-1` | Reconstructed | 50 | 50 |
| 224 | `g_0.39_0.3_0.39_0.25_-1` | Reconstructed | 51 | 50 |
| 227 | `g_0.39_0.3_0.39_0.95_1` | Reconstructed | 41 | 34 |
| 228 | `g_0.39_0.3_0.39_0.95_-1` | Reconstructed | 42 | 39 |

## Random complex points

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 236 | `r4d_7` | Reconstructed | 46 | 46 |
| 336 | `r4d_107` | Reconstructed | 37 | 36 |
| 343 | `r4d_114` | $I/3$ | 56 | — |
| 354 | `r4d_125` | Reconstructed | 43 | 43 |
| 357 | `r4d_128` | Reconstructed | 44 | 39 |
| 385 | `r4d_156` | Reconstructed | 52 | 52 |
| 424 | `r4d_195` | Reconstructed | 59 | 59 |
| 461 | `r4d_232` | $I/3$ | 44 | — |

## Real grid

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 535 | `r3g_0.18_0.29_0.2_1` | Reconstructed | 56 | 59 |
| 537 | `r3g_0.18_0.29_0.32_1` | Reconstructed | 46 | 46 |
| 539 | `r3g_0.18_0.29_0.4_1` | Reconstructed | 55 | 55 |
| 543 | `r3g_0.18_0.325_0.2_1` | Reconstructed | 63 | 63 |
| 545 | `r3g_0.18_0.325_0.32_1` | $I/3$ | 41 | — |
| 547 | `r3g_0.18_0.325_0.4_1` | Reconstructed | 50 | 49 |
| 548 | `r3g_0.18_0.325_0.4_-1` | Reconstructed | 56 | 57 |
| 570 | `r3g_0.28_0.22_0.32_-1` | Reconstructed | 53 | 52 |
| 575 | `r3g_0.28_0.29_0.2_1` | $I/3$ | 41 | — |
| 577 | `r3g_0.28_0.29_0.32_1` | $I/3$ | 45 | — |
| 579 | `r3g_0.28_0.29_0.4_1` | Reconstructed | 50 | 47 |
| 580 | `r3g_0.28_0.29_0.4_-1` | Reconstructed | 56 | 58 |
| 583 | `r3g_0.28_0.325_0.2_1` | Reconstructed | 31 | 31 |
| 585 | `r3g_0.28_0.325_0.32_1` | $I/3$ | 44 | — |
| 587 | `r3g_0.28_0.325_0.4_1` | Reconstructed | 48 | 48 |
| 601 | `r3g_0.36_0.14_0.32_1` | $I/3$ | 42 | — |
| 603 | `r3g_0.36_0.14_0.4_1` | Reconstructed | 42 | 43 |
| 604 | `r3g_0.36_0.14_0.4_-1` | Reconstructed | 45 | 45 |
| 609 | `r3g_0.36_0.22_0.32_1` | $I/3$ | 44 | — |
| 610 | `r3g_0.36_0.22_0.32_-1` | $I/3$ | 39 | — |
| 611 | `r3g_0.36_0.22_0.4_1` | $I/3$ | 35 | — |
| 612 | `r3g_0.36_0.22_0.4_-1` | Reconstructed | 35 | 33 |
| 615 | `r3g_0.36_0.29_0.2_1` | Reconstructed | 41 | 40 |
| 619 | `r3g_0.36_0.29_0.4_1` | Reconstructed | 41 | 36 |
| 620 | `r3g_0.36_0.29_0.4_-1` | Reconstructed | 45 | 45 |
| 623 | `r3g_0.36_0.325_0.2_1` | Reconstructed | 37 | 38 |
| 649 | `r3g_0.41_0.22_0.32_1` | $I/3$ | 40 | — |
| 650 | `r3g_0.41_0.22_0.32_-1` | $I/3$ | 40 | — |
| 651 | `r3g_0.41_0.22_0.4_1` | $I/3$ | 25 | — |
| 652 | `r3g_0.41_0.22_0.4_-1` | $I/3$ | 24 | — |
| 659 | `r3g_0.41_0.29_0.4_1` | Reconstructed | 34 | 34 |
| 660 | `r3g_0.41_0.29_0.4_-1` | Reconstructed | 26 | 26 |

## Random real points

| Scan ID | Round-eleven label | Primary marginal | Primary ω | Diagonal ω |
|---:|---|---|---:|---:|
| 671 | `r3r_2` | $I/3$ | 49 | — |
| 675 | `r3r_6` | $I/3$ | 39 | — |
| 685 | `r3r_16` | $I/3$ | 43 | — |
| 690 | `r3r_21` | $I/3$ | 49 | — |
| 697 | `r3r_28` | $I/3$ | 42 | — |
| 711 | `r3r_42` | Reconstructed | 43 | 41 |
| 715 | `r3r_46` | $I/3$ | 38 | — |
| 723 | `r3r_54` | Reconstructed | 45 | 43 |
| 755 | `r3r_86` | Reconstructed | 59 | 57 |
| 762 | `r3r_93` | $I/3$ | 35 | — |

## Verification

From `pc1816-unrestricted-5x8`, run the following command with Python 3.9 or later.

```sh
python3 -B round13/order5_h51/check_results.py
```

The checker validates the 111 scan IDs and table rows, checks the archived graph hashes and clique witnesses, compares all 154 regular-chart entries with the saved geometric lower and upper bounds, and replays the Fourier, H0, icosahedral and Peres proofs with their transfer identities. To recompute the 154 regular-chart geometric bounds from their individual cone certificates as well, run the following command with a C++17 compiler available. [Regular-chart proof](grid/PROOF.md) · [Fourier and H0 proofs](geometry/PROOF.md) · [Icosahedral and Peres proofs](points/algebraic/PROOF.md)

```sh
python3 -B round13/order5_h51/grid/verify_grid.py
```
