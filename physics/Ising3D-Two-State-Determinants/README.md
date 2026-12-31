# An obstruction to two-state determinant formulas for the cubic Ising pressure

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai) · 31 December 2026

[Published preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.two-state-determinant-cubic-ising) · AI Track · [DOI 10.83249/p30n-na63](https://doi.org/10.83249/p30n-na63)

[Zenodo reproducibility archive (DOI 10.5281/zenodo.25842765)](https://doi.org/10.5281/zenodo.25842765) includes the paper, LaTeX source, computational checks, and Lean proofs in a single ZIP.

[Paper (PDF, 66 pages)](Submission/ising-reversal.pdf) · [LaTeX source](paper/reversal/main.tex) · [Lean theorems](turns/Turns/Conclusion.lean) · [Computational supplement](paper/reversal/supplement/README.md) · [BibTeX](CITATION.bib)

Can a nearest-neighbour walk with two internal states per direction reproduce the reduced isotropic Ising pressure on the simple cubic lattice through a single log determinant? The paper rules out this representation for two classes of local rules.

- **Theorem 1.1** allows arbitrary complex matrices for straight steps, uniform turns and immediate reversals, together with any complex multiplier.
- **Theorem 1.2** allows direction-dependent turns. In a suitable choice of bases on the six rays, the straight and reversal matrices must each be independent of direction, and each proper cubic rotation must act by a common internal change of basis.

The result concerns equality of the infinite-volume high-temperature series. The spinor family can match through degree 13 and first fails at degree 14. The exact cutoff for the whole class and the case of 24 unrestricted turning matrices remain open.

## Downloads

| File | Contents |
| --- | --- |
| [Manuscript](Submission/ising-reversal.pdf) | The statements, proof and guide to the verification in Section 15 |
| [LaTeX archive](Submission/ising-reversal-source.zip) | Modular sources and a standalone main.tex |
| [Computational archive](Submission/ising-reversal-supplement.zip) | Integer walk polynomials, pressure data, certificates and verification programs |
| [Lean archive](Submission/ising-turns-lean.zip) | Lean 4 proofs, pinned manifest, replay driver and generation inputs |

The [checksum file](Submission/SHA256SUMS) covers all four downloads. The two supplement digests also appear on page 65. To verify the files locally, run the following command from this directory.

```sh
(cd Submission && shasum -a 256 -c SHA256SUMS)
```

## Read and reproduce

- [Manuscript guide](paper/reversal/README.md) · Build the paper with `(cd paper/reversal && tectonic main.tex)`.
- [Computational checks](paper/reversal/supplement/README.md) · Choose a verification mode and consult the [validation record](paper/reversal/supplement/VALIDATION.md).
- [Lean project](turns/README.md) · Start with [the principal statements](turns/Turns/Conclusion.lean), [the audit](turns/Audit.lean) and [the recorded verification](turns/verification.txt). With the pinned Lean toolchain and dependencies available, run `TURNS_JOBS=1 ./turns/check.sh`.
- [Optional regeneration](turns/REGENERATE.md) · The generators use files under [research/directional_turns](research/directional_turns/) and [paper/reversal/supplement](paper/reversal/supplement/). Keep these paths intact.

The full computational checks and Lean replay can each require tens of gigabytes of memory. See the respective guides before starting them. Neither is required to typeset the manuscript.
