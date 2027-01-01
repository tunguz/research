# A uniform magnetization deficit on critical cubic Ising tori

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai) · 1 January 2027

[Paper (PDF, 11 pages)](Submission/ising-uniform-deficit.pdf) · [LaTeX source](paper/uniform-deficit/main.tex) · [Lean 4 proofs](LEAN.md) · [Complete archive](Submission/ising-uniform-deficit-complete.zip) · [BibTeX](CITATION.bib)

How much of the bulk magnetization does a periodic cube recover at the critical coupling? At any fixed positive field, the fraction tends to one as the cube grows. If the field decreases with the size of the cube, a fixed fraction of the response can remain missing.

Let $m_N(h)$ be the signed mean spin in the periodic cube of side $N$, $m(h)$ the bulk magnetization and $p(h)$ the bulk pressure. For one constant $A>0$, every sufficiently large $N$ and every positive reduced field $h$, Theorem 1.1 gives

$$
1-\frac{m_N(h)}{m(h)}
\ge \frac{1}{1+\exp\big(A N^3[p(h)-p(0)]\big)}.
$$

Whenever $N^3[p(h)-p(0)]$ stays bounded, this lower bound stays strictly positive. The same theorem bounds the zero-field pressure excess above and below by positive multiples of $N^{-3}$. Corollary 1.3 proves that every subsequential scaling limit has a strictly positive, integrable response deficit. The argument allows different subsequences to have different limits.

## Downloads

| File | Contents |
| --- | --- |
| [Manuscript](Submission/ising-uniform-deficit.pdf) | The theorems, proofs and guide to the formalization |
| [Source archive](Submission/ising-uniform-deficit-source.zip) | A standalone `main.tex` with the references included |
| [Lean supplement](Submission/ising-uniform-deficit-lean.zip) | Proofs, separate theorem statements, audit tools, dependency revisions, verification records and checksums |
| [Complete archive](Submission/ising-uniform-deficit-complete.zip) | PDF, LaTeX, both archives and a checksum manifest |

## Read and reproduce

- [Manuscript guide](paper/uniform-deficit/README.md) describes the sections and the build. The [submission files](Submission/) include [metadata](Submission/metadata.txt) and [download checksums](Submission/SHA256SUMS).
- [Finite-volume theorem](research/jacobi_bounds/clmx/UniformDeficit.lean) · [Gibbs formulation](research/jacobi_bounds/clmx/DefStatement.lean) · [Verification record](research/jacobi_bounds/clmx/deficit_evidence.txt)
- [Scaling-limit theorem](research/jacobi_bounds/clmx/ScaleLimit.lean) · [Gibbs formulation](research/jacobi_bounds/clmx/ScaleStatement.lean) · [Verification record](research/jacobi_bounds/clmx/scale_evidence.txt)

The [Lean guide](LEAN.md) covers the pinned Chang–Liu–Ma–Xu dependencies, theorem comparisons, negative controls and independent replay. The conditional argument in Section 6.1 is separate from the formalized theorems.

From this folder, verify the Lean files and downloads with

```sh
shasum -a 256 -c SHA256SUMS
(cd Submission && shasum -a 256 -c SHA256SUMS)
```

To rebuild the paper and package the audited sources, run `python3 paper/uniform-deficit/build.py` with Tectonic on the search path. This checks the sources against the recorded audits. Use the Lean guide to run the proofs again.
