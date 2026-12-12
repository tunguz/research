# Pointwise clique numbers in the second order-five family

The numerical rescreen reproduced the round-eleven counts over its 829 parameter rows. At 58 rows the marginal is $I/3$. At 53 further rows the original code searched for a nonmaximal marginal. For all 111 configurations the geometric certificates give the exact maximum on the full 729-word incompatibility graph at the specified marginal. The values range from 15 to 63, with median 41. A clique gives a lower bound on the number of opposing POVMs. These word-graph calculations concern a fixed marginal at a time. The [round report](../../README.md) gives the separate uniform box results.

| Scan stratum | Rows | Minimum | Median | Maximum |
|---|---:|---:|---:|---:|
| Algebraic seeds | 8 | 15 | 41 | 44 |
| Fourier phase slice | 5 | 15 | 36 | 47 |
| Fourier neighbourhood | 28 | 30 | 31 | 42 |
| Complex grid | 20 | 37 | 45.5 | 51 |
| Random complex | 8 | 37 | 45 | 59 |
| Real grid | 32 | 24 | 42 | 63 |
| Random real | 10 | 35 | 43 | 59 |

![Clique maxima by stratum and marginal](clique_numbers.png)

Marker area increases with the number of observations at the same value. The global sample minimum occurs at the two Fourier-equivalent rows 0 and 17. The maximum occurs at real-grid row 543 with its regenerated full marginal. [Scores, clique word IDs and graph fingerprints](graph_maxima.json)

## Inputs and reconstruction

The only retained round-eleven point list was the 15 lowest-scoring rows. The other rows can be regenerated from the deterministic seed and `make_test_grid("H_5_1")`. The screen retained no full nonmaximal marginal, even among the lowest 15. Repeating `solve_W_active` followed by the original all-word feasibility check recovered the same counts in every stratum. All five retained nonmaximal rows match the round-eleven diagonal entries and Frobenius distances at the published rounding precision. The full matrices used here are explicit new witnesses. [Inputs](inputs.json) · [Round-eleven output](../../../round11/order5_m6/results/phaseA_order5_scan_r11.json)

Each numerical pair graph uses the original order of Alice’s six bases. Word IDs are the integers 0 through 728 whose base-three digits give the six outcomes, most significant first. For every distinct pair the discovery code solves the cone-membership problem with Clarabel. It enumerates every unordered pair at a full regenerated state. When the state is diagonal, rotating the five orbit bases preserves the marginal and reduces the enumeration to simultaneous cyclic orbits. Each bit in the saved adjacency matrix records an incompatibility proposal.

In the exact specifications, fixed CKM grid points use the decimal rational half angles from the source. Pseudorandom half angles use the corresponding exact binary rationals. Named algebraic seeds and Fourier slices retain their algebraic coordinates. For each nonmaximal row, `recomputed_marginal_hex` supplies the binary real and imaginary entries. Normalize the resulting Hermitian matrix to trace one. The mode `fresh` uses this matrix. The additional mode `diagonal` averages over the five phase shifts, then rounds the diagonal to rational weights of denominator $10^8$ summing to one. The 53 diagonal comparisons do not enter the table above.

The binary archive concatenates the records in the order of `graph_maxima.json`. Each graph has 729 rows, each a 92-byte little-endian bitset. The SHA-256 for each graph is recorded in the JSON.

## Verification

From the `pc1816-unrestricted-5x8` directory, these commands replay the graph optimization for all 111 selected rows and 53 additional diagonal comparisons, and the algebraic certificates for the icosahedral and Peres seeds. They use Python 3.9+ and a C++17 compiler.

```sh
python3 -B round13/order5_h51/points/verify_graphs.py
python3 -B round13/order5_h51/points/algebraic/verify.py
```

The first command checks each stored clique and independently exhausts the maximum via a proper-coloring bound at every branch of the full graph. It checks the counts, retained parameter labels and published marginal diagnostics. The second command checks the underlying geometry over exact intervals and $\mathbb Z[\zeta_{40}]$. The three icosahedral rows have maximum 44. Peres rows 3 and 7 have maximum 41, while row 5 has maximum 32. All 729 words are viable in each case. The Fourier, H0 and CKM geometric certificates have their own replays in the round. Their bounds agree at every primary point in the table, including all 53 regenerated full marginals. [Algebraic proof and transfer identities](algebraic/PROOF.md) · [Full round](../../README.md)

The two rounded optimization checkpoints are additional to the 111 grid rows. At `near_F3_I` the full word-graph maximum is 31. At `real_sym_1` it is 51 for the full regenerated marginal and 50 for the rounded diagonal. All three marginal choices have 729 certified viable words. The published round-eleven half-angle decimals define these points exactly. The optimizer’s other two H51 starts returned no viable point. Replay these additional certificates with the following command.

```sh
python3 -B round13/order5_h51/points/optimizer/verify.py
```

To repeat numerical graph discovery for a particular point, use `rebuild.py`. Its optional scientific dependencies in this run were NumPy 2.5.5, SciPy 1.18.1, CVXPY 1.9.4, Clarabel 0.11.1 and HiGHS 1.16.1. `--rescan` reruns all 829 points and writes the recovered states. The frozen graph optimization and the algebraic proofs do not invoke this discovery script.

```sh
python3 -B round13/order5_h51/points/rebuild.py --index 28 --marginal I/3 --output /tmp/h51-28.bin
```
