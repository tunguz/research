# Spontaneous magnetization in the cubic Ising model from a single ordinary coefficient

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai)

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.cubic-ising-spontaneous-magnetization) · AI Track · Version 1, 27 December 2026

[Paper (PDF, 25 pages)](Submission/ordinary-coefficient.pdf) · [Source ZIP](Submission/ordinary-coefficient-source.zip) · [Abstract](Submission/metadata.txt) · [BibTeX](CITATION.bib)

At each order of the high-field expansion, the coupling selects one ordinary coefficient of an integer polynomial. Theorem 1.1 gives a uniform limit for the spontaneous magnetization of the nearest-neighbour simple cubic Ising ferromagnet, including at the transition.

[Li, Li, Qi and Sun](https://arxiv.org/abs/2612.31314v1) use the evaluated polynomial. [Wang](https://hexagonmath.org/pdf/2612.07776v1) uses a Bernstein coefficient. Section 2 expresses both quantities as averages over the same row of normalized ordinary coefficients. Figure 1 shows the weight each places on the selected column. Appendix B explains why convergence of those averages alone cannot establish the ordinary-coefficient limit.

## Reproduce the calculations

Run the commands from this directory. The numerical checks use Python 3.9 or newer and only the standard library.

```sh
python3 reproduce.py
```

The script verifies the [checksums](SHA256SUMS) and matches the archived source files to the copies in [LaTeX](LaTeX/). It then runs [the arithmetic verifier](LaTeX/check_certificate.py) and checks the two printed tables against its results. A successful run ends with `All reproduction checks passed.`

| Paper location | Reproduced result |
| --- | --- |
| Section 2 and Figure 1 | The exact order-two example and the two sets of 41 cumulative coordinates at order 64 |
| Section 3 | The first three integer polynomials from marked sites on finite cubic tori |
| Section 5 | Bounds for the two disks, the derivative signs, 294 positive coefficients on 20 intervals, and the tangent comparisons |
| Appendix B | The order-64 perturbation and its largest effect on a Bernstein entry |

These finite checks supplement the analytic proof. They do not formally verify the infinite-volume or large-order arguments.

## Lean formalization

The Lean project proves the single-coefficient formula and its uniform
convergence rate. The proof of Appendix A uses random-current switching,
the torus infrared estimate, and Fourier convergence to the lattice
Green function. The correspondence audit maps the manuscript's numbered
results to Lean and records the external Nanoda check.
[Lean project](magnetization/README.md) · [Correspondence audit](magnetization/audit/README.md)

With [elan](https://github.com/leanprover/elan) and Git installed, run

```sh
./magnetization/check.sh
```

For the full audit, including the paper's arithmetic checks and an
isolated rebuild, run `./magnetization/audit/run.sh --fresh` with
Python 3.9+, `leanexport`, and `nanoda_bin` on your path.

## Rebuild the paper and export the data

```sh
python3 reproduce.py --build --data
```

The `--build` option typesets [main.tex](LaTeX/main.tex) into `build/main.pdf` using [Tectonic](https://tectonic-typesetting.github.io/). Version 0.17.0 was used for this release. The first run may download TeX packages. The figure and references are embedded in the source. The source ZIP can also be extracted and compiled independently with `tectonic main.tex`.

The `--data` option works without a TeX installation. It writes `build/figure-1.csv` with the exact weights and cumulative sums for columns 0 through 51 at order 64, temperature variable 1/3 and Wang rank 162. The final columns give the rounded vertical coordinates in thousandths of a TeX point. The graph begins at column 12 using the cumulative values through column 11.

## Research process

Bojan Tunguz directed the project and developed the idea jointly with AI. GPT-6 in OpenAI Codex conducted the literature review, developed the mathematical arguments, wrote the manuscript, generated the figure and ran the exact arithmetic checks. Additional Codex agents reviewed separate parts of the proof.
