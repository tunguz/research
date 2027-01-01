# A uniform magnetization deficit on critical cubic Ising tori

**Bojan Tunguz** · TabulAI · 1 January 2027

[PDF](../../Submission/ising-uniform-deficit.pdf) · [Standalone source](../../Submission/ising-uniform-deficit-source.zip) · [Lean guide](../../LEAN.md) · [Project overview](../../README.md)

## Reading the paper

[Section 1](intro.tex) states the finite-volume estimate and both corollaries. [Section 2](comparison.tex) compares a finite graph with a two-sheeted cover. [Section 3](inputs.tex) derives the pressure and magnetic field estimates on the critical cubic lattice. [Section 4](deficit.tex) proves the uniform bound. [Section 5](scaling.tex) passes it to subsequential limits. [Section 6](discussion.tex) gives an alternative conditional argument and identifies the scope of the formal verification.

## Typesetting

Run `tectonic main.tex` in this directory to typeset the modular source. Alternatively, extract the source ZIP and run the same command in the directory containing its standalone `main.tex`. Both versions include the bibliography.

## Packaging

From this directory, run `python3 build.py` with Tectonic on the search path. Add `--offline` to use cached TeX packages. The script writes the PDF, flattened LaTeX, ZIP archives and checksums to `build/`. Use `--out PATH` to select another directory.

The script checks citation keys, the compilation log, archive contents and the hashes in both Lean verification records. The source and Lean archives can be compared byte for byte with the copies in `Submission/`. PDF metadata can change between runs. Instructions for replaying the proofs are in the [Lean guide](../../LEAN.md).
