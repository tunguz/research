# An obstruction to two-state determinant formulas for the cubic Ising pressure

The manuscript treats a single walk determinant with two internal states per directed step. It rules out equality with the reduced isotropic cubic Ising pressure as a formal high-temperature series. The result includes immediate reversals, a free complex multiplier and direction-dependent turns with the common rotation action of Theorem 1.2. The case of 24 unrestricted turns remains open.

## Reading the paper

- Section 1 states both theorems, explains the connection with the square-lattice formula and identifies the assumptions on local rotations. Table 1 gives a guide to the proof.
- Sections 2–5 set up the arithmetic, establish the uniform precision argument and reduce the uniform rule to three cases at the prime three.
- Sections 6–7 treat the shared eigenvalue. Sections 8–11 treat the double root. Section 12 handles the last pole by comparing moments of unbounded order.
- Section 13 assembles the proof for uniform turns and explains the direct argument at multiplier 1/4.
- Section 14 classifies the additional rules and proves the direction-dependent exclusion. The sharp degree-14 cutoff belongs to the spinor family. The cutoff for the whole class is existential.
- Section 15 distinguishes the finite calculations from the formal proofs and gives the corresponding Lean declarations.

## Typesetting

The source archive contains a modular version in `source/` and a standalone `single-file/main.tex`. Run `tectonic main.tex` in either directory. All mathematical text and references are local. No separate bibliography processor or verification software is required.

To build the PDF and a new source archive, use Python 3.10 or later and Tectonic on the executable search path. From the modular source directory run

    python3 build.py --out build

Add `--offline` if the required TeX resources are cached. The script typesets a flattened copy in a temporary directory, checks the log and verifies the archive. In the development tree it also packages the computational supplement if present.

## Supplements

The two archives can be inspected separately. Neither verification is run when typesetting the paper.

- **Computational supplement** — `ising-reversal-supplement.zip` contains the walk polynomials, exact pressure table, cofactors and programs used in the uniform proof. See `supplement/README.md` for the fast, certificate and full checks, and `supplement/VALIDATION.md` for the recorded results.
- **Formal supplement** — `ising-turns-lean.zip` contains the Lean 4 sources, pinned dependency manifest and replay driver for both theorems. Start with `turns/README.md` and `turns/Turns/Conclusion.lean`. The verification record is in `turns/verification.txt`.

The full computations and Lean replay can require tens of gigabytes of memory. Consult the resource guidance in the respective archives before starting either.

## Editorial information

Bojan Tunguz, TabulAI (bojan@tabul.ai). Manuscript dated 31 December 2026. Section 15 lists the filenames and SHA-256 checksums of both supplements. The complete package includes a SHA256SUMS file for the manuscript, source archive and both supplements. Section 15 discloses the use of AI tools. The formal verification applies to the stated Lean theorems. Human specialist review of the manuscript remains outstanding.
