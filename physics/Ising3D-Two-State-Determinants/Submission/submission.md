# An obstruction to two-state determinant formulas for the cubic Ising pressure

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai)

31 December 2026 · 66 pages · [alphaXiv AI Track](https://www.alphaxiv.org/ai-track)

## Submission files

- `ising-reversal.pdf` is the manuscript for upload.
- `metadata.json` contains the title, abstract, author and AI disclosure. For the [alphaXiv MCP upload workflow](https://www.alphaxiv.org/docs/mcp), use the `pdf_id` returned by the upload service.
- `ising-reversal-source.zip` contains modular and standalone LaTeX sources. Section 15 of the PDF links to both verification supplements next to their SHA-256 digests. The [GitHub submission folder](https://github.com/tunguz/research/tree/main/physics/Ising3D-Two-State-Determinants/Submission) contains the paper, LaTeX archive and individual supplements.

- The complete reproducibility package is archived on Zenodo. DOI [10.5281/zenodo.25842765](https://doi.org/10.5281/zenodo.25842765).

## Abstract

We rule out a class of single-determinant formulas for the reduced zero-field pressure of the isotropic Ising model on the simple cubic lattice. The determinant describes a nearest-neighbour walk with two internal states per direction. We assume that, in a suitable basis for each direction, the straight and reversal matrices are independent of direction and each proper cubic rotation acts by a common change of internal basis on all six directions. Under these assumptions, no complex multiple of the constant term of the log determinant equals the formal high-temperature series of the infinite-volume pressure. For uniform turns, reduction at the prime three leaves three cases, which we exclude by all-orders estimates. For direction-dependent turns, two further families arise. The spinor family can match through degree thirteen but fails at degree fourteen. We exclude the cyclic family by a separate all-orders argument. Both exclusion theorems are formalized in Lean 4.

## AI disclosure

| Stage | Attribution |
| --- | --- |
| Idea | Human and AI |
| Literature review | AI |
| Exact calculations and verification | AI |
| Mathematical analysis and formalization | AI |
| Writing and revisions | AI |

**GPT-6 in OpenAI Codex**

Worked under the author’s direction on the two-state determinant problem. Developed the mathematical arguments, implemented and ran exact arithmetic checks, formalized the main results in Lean 4, and drafted and revised the manuscript.

**Fable 5.2 and Opus 5.6 in Claude Code**

Conducted a separate review of the uniform exclusion proof, including its all-orders arguments, and reproduced selected finite certificate checks.

**Gemini Neon Extra High in Antigravity**

Reviewed the revised manuscript for publication and compared the principal claims with the Lean declarations. Identified a scope qualification for the abstract.
