# A spherical threshold for scalar collapse and the final Bondi mass

**Bojan Tunguz · TabulAI · bojan@tabul.ai · 26 December 2026**

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.scalar-collapse-bondi-mass-threshold) · [DOI 10.83249/cmmy-xs58](https://doi.org/10.83249/cmmy-xs58) · [Zenodo dataset v1.0.0](https://doi.org/10.5281/zenodo.25686155) · [BibTeX for both records](CITATION.bib)

[Read the full paper](Submission/choptuik-spherical-threshold.pdf) · [Download the LaTeX source](Submission/choptuik-latex.zip) · [Abstract and metadata](Submission/metadata.txt)

This paper studies the threshold of black hole formation for a spherically symmetric massless scalar field. For one specified family of smooth Cauchy data, it relates the unstable mode of the critical solution to two-sided bounds on the final Bondi mass after accretion. Theorem 1.1 and hypotheses H1–H4 state the scope of the results.

The article occupies pages 1–92. All six proof supplements are included in the same 236-page PDF.

## Supplements

The linked PDFs are reading copies of the current pages. Each retains the original page numbers, bookmarks, web links and links within that supplement. For navigation between parts of the paper, use the complete manuscript.

| Part | Pages | Reading copy | LaTeX |
|---|---:|---|---|
| S1 | 93–119 | [Local dynamics and the converse for retained profiles](Supplements/S1-graph.pdf) | [graph.tex](LaTeX/supplements/graph.tex) |
| S2 | 120–144 | [From polynomial bounds to a uniform nonlinear induction](Supplements/S2-transfer.pdf) | [transfer.tex](LaTeX/supplements/transfer.tex) |
| S3 | 145–153 | [Enclosing the first marginal sphere](Supplements/S3-trapping.pdf) | [trapping.tex](LaTeX/supplements/trapping.tex) |
| S4 | 154–187 | [Exterior flux, completeness and the final mass](Supplements/S4-mass.pdf) | [mass.tex](LaTeX/supplements/mass.tex) |
| S5 | 188–207 | [Dispersion, decay and geodesic completeness](Supplements/S5-dispersion.pdf) | [dispersion.tex](LaTeX/supplements/dispersion.tex) |
| S6 | 208–236 | [Spacelike data and both Cauchy inclusions](Supplements/S6-cauchy.pdf) | [cauchy.tex](LaTeX/supplements/cauchy.tex) |

## Build and verify

The [main source](LaTeX/paper.tex) uses inline bibliographies. The source tree and ZIP both include all six supplements, 13 PDF illustrations and their TeX labels. Run the following commands from the directory containing this README.

~~~sh
shasum -a 256 -c SHA256SUMS
mkdir -p build
tectonic --keep-logs -o build LaTeX/paper.tex
~~~

Tectonic 0.17.0 produced the reference build. The output is `build/paper.pdf`. When using the source ZIP, extract it and run `tectonic paper.tex` at its root.

### Optional PDF checks

With Python 3.11 or newer, pypdf 6.7.5, Poppler and Tectonic installed, the first command builds the ZIP in a temporary directory. It compares the text, rendered pages, bookmarks and links with the supplied PDF. The second recreates the six reading copies in a new directory.

~~~sh
python3 -B tools/check-typesetting.py
python3 -B tools/extract-supplements.py build/reading-copies
~~~

TeX resources and font versions can affect the rendered comparison. These checks cover typesetting and file integrity. The numerical audit and its assumptions are described in the manuscript. Compiling the paper requires no numerical inputs.

## Numerical evidence and code

The [replay guide](Replay/README.md) explains how to check the saved evidence, rebuild the supplements, redraw the figures and run the numerical programs. The [article check](Replay/prepare.py) requires only the source tree and two reference tables from [Reiterer and Trubowitz](https://arxiv.org/abs/1203.3766v1). The [Zenodo archive](https://zenodo.org/records/25686155) contains all 95,698 numerical inputs. The compact ZIP (217 MB) suffices for the short replay. Full input verification also requires the 6.59 GB proposals ZIP. Download both to a directory outside this checkout. Use the [archived checksums](ZENODO.sha256) to verify the three ZIPs and the data README.

The [archived replay code](https://github.com/tunguz/research/tree/3fb5ac357f1b0dfe7c3980ef5133a6661d0ff2c9/physics/Choptuik-Spherical-Collapse/Replay) matches the code in the data deposit. Cite the [paper](https://doi.org/10.83249/cmmy-xs58) for the arguments and the [dataset](https://doi.org/10.5281/zenodo.25686155) for the versioned evidence.

See the [verification record](Replay/README.md#what-was-checked-for-this-release) for the checks run on this distribution and the limits of those checks. The [license notice](Replay/NOTICE.md) covers the data, documentation and software. The Python tools in `tools/` also use [Apache License 2.0](Replay/LICENSE-APACHE-2.0.txt).
