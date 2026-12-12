# A uniform projector neighbourhood of every pentagon

Suppose the fifteen labeled rank-one projectors of five complex qutrit bases are each within **closed operator-norm distance $1/30{,}000$** of the corresponding projectors in any realization of type 19. A common unitary and permutations of the bases and their outcomes may be used for alignment. At every shared state and for any finite collection of Bob POVMs, some word survives. The perturbed bases may split any or all of the repeated rays. This neighbourhood is in Alice's measurements. The shared state is unrestricted. [Exact pentagon chart and word decompositions](PROOF.md)

## Compression margins

For a unit ray with projector $P$ and a Hermitian witness $H$, the trace and determinant of the compression to its perpendicular plane are $\operatorname{tr}(PF)$ and $\operatorname{tr}(PJ)$, respectively, with
$$
 F=(\operatorname{tr}H)I-H,\qquad J=\operatorname{adj}H.
$$
Let $P'$ be a second rank-one projector. The positive and negative parts of $P'-P$ each have trace $\|P'-P\|_{\rm op}$, since the difference is traceless and has rank at most two. For either Hermitian matrix $M$ this gives
$$
 |\operatorname{tr}((P'-P)M)|\le \|P'-P\|_{\rm op}
       (\lambda_{\max}(M)-\lambda_{\min}(M)).
$$
The verifier uses the upper bound $D(M)$ on the spectral diameter from the largest upper and smallest lower Gershgorin endpoints. For a raw chart ray $v$ it certifies strict positivity of both polynomials
$$
 v^*\big(30{,}000M-D(M)I\big)v,\qquad M=F,J.
$$
Division by $30{,}000\,\|v\|^2$ gives strict margins in the normalized compression trace and determinant at every perturbed projector in the closed ball. This comparison shifts the quadratic form before applying the integer tensor Bernstein test, incorporating the variation of the ray's norm over the cell.

## Lifting the ray sets to five labeled choices

For each of the 21 inclusion-minimal ray sets used in the pentagon certificate, the verifier builds an actual five-slot word by enumerating one outcome from each of the five labeled bases and matching its set of rays. In each perturbed configuration use the same five setting and outcome indices. If two choices originally referred to the same ray, both perturbed occurrences obey their own distance bound to it. Both therefore have positive definite compression for the word's witness. Applying this argument separately to all five slots justifies reusing the witness with split rays.

If every selected word could be excluded, the resulting positive decompositions of the same Alice marginal $G$ would give $\operatorname{tr}(H_wG)\ge0$ for each of the 21 witnesses. Their sum is negative definite, so its pairing with every trace-one positive marginal is strictly negative. This contradiction also covers singular marginals.

## Exact replay

The verifier starts from the archived 1,870-cell partition. It tests the assigned integer witness family against the shifted forms. When necessary it tests other frozen families associated with nearby cells, then splits a cell into four children if required. The proof uses only the negative-definite sum and the polynomial signs verified on the actual cell. It also checks the input archive digest, five-slot lifts and partition completeness. The resulting partition has 2,023 closed cells with the following depths.

| Depth | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| Cells | 728 | 1,168 | 52 | 42 | 21 | 12 |

Run `python3 -B stability.py` in this directory. It uses the standard-library integer chart routines and the original frozen dual archive. [Tube verifier](stability.py) · [Chart arithmetic](chart.py) · [Certificate archive](duals.json.gz)
