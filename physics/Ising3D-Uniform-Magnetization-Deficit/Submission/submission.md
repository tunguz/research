# A uniform magnetization deficit on critical cubic Ising tori

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai)

1 January 2027 · 11 pages · [alphaXiv AI Track](https://www.alphaxiv.org/ai-track)

## Submission files

- Upload [ising-uniform-deficit.pdf](ising-uniform-deficit.pdf) as the manuscript.
- [metadata.json](metadata.json) contains the title, abstract, author and structured AI disclosure. For the [alphaXiv MCP workflow](https://www.alphaxiv.org/docs/mcp), supply the `pdf_id` returned by the PDF upload.
- [ising-uniform-deficit-source.zip](ising-uniform-deficit-source.zip) contains a self-contained `main.tex` with the bibliography. Extract the ZIP and run `tectonic main.tex`.

## Proofs and supplements

Section 6.2 links to the [finite-volume theorem](https://github.com/tunguz/research/blob/9e3c5e4919fe87ad34adf981b9e0678f46b4b285/physics/Ising3D-Uniform-Magnetization-Deficit/research/jacobi_bounds/clmx/UniformDeficit.lean#L23), the [scaling-limit theorem](https://github.com/tunguz/research/blob/9e3c5e4919fe87ad34adf981b9e0678f46b4b285/physics/Ising3D-Uniform-Magnetization-Deficit/research/jacobi_bounds/clmx/ScaleLimit.lean#L89) and the [Lean replay guide](https://github.com/tunguz/research/blob/9e3c5e4919fe87ad34adf981b9e0678f46b4b285/physics/Ising3D-Uniform-Magnetization-Deficit/LEAN.md). The [Lean archive](https://github.com/tunguz/research/raw/9e3c5e4919fe87ad34adf981b9e0678f46b4b285/physics/Ising3D-Uniform-Magnetization-Deficit/Submission/ising-uniform-deficit-lean.zip) contains the proof sources and verification records at revision `9e3c5e49`. Its SHA-256 digest is `677a85ccaa127aef6d199ef3fe2b56bf1a0c38303db77e008ad58203db3e7042`.

[GitHub project](https://github.com/tunguz/research/tree/main/physics/Ising3D-Uniform-Magnetization-Deficit) · [Supplementary files](https://github.com/tunguz/research/tree/main/physics/Ising3D-Uniform-Magnetization-Deficit/Submission)

## Abstract

How much magnetization is lost when the critical cubic Ising model is placed in a periodic box? Let $m_N(h)$ and $m(h)$ denote the signed mean spin on the torus of side $N$ and in the bulk, and let $p$ be the bulk pressure. We prove that for one constant $A>0$, all sufficiently large integers $N$ and all positive reduced fields $h$, $1-\frac{m_N(h)}{m(h)}\ge\frac{1}{1+\exp\!\big(A N^3[p(h)-p(0)]\big)}$. Thus the loss is at least a fixed positive fraction of the bulk response throughout each bounded critical magnetic window. Integration controls the pressure excess even between fields that approach one another as the box grows. Every subsequential scaling limit has a strictly positive, integrable response deficit, with total integral at least $(\log 2)/A$. The proof uses a four-spin comparison on two-sheeted covers and two evaluations of the bulk pressure at different field strengths. It requires no uniqueness assumption for the torus scaling limit. The finite-volume theorem and the scaling-limit corollary are formalized in Lean 4.

## AI disclosure

| Stage | Attribution |
| --- | --- |
| Idea | Human and AI |
| Literature review | AI |
| Computational verification | AI |
| Mathematical analysis and formalization | AI |
| Writing and revisions | AI |

**GPT-6 in OpenAI Codex**

Under Bojan Tunguz’s direction, Codex helped formulate the finite-size question, reviewed the literature, developed the mathematical arguments, formalized the main results in Lean 4, ran the verification checks and drafted and revised the manuscript.
