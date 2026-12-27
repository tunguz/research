# Spontaneous magnetization in the cubic Ising model from a single ordinary coefficient

**Bojan Tunguz** · TabulAI · [bojan@tabul.ai](mailto:bojan@tabul.ai)

This directory contains the standalone manuscript dated 26 December 2026 and the exact arithmetic checks for its examples and estimates.

## Compile

Upload `main.tex` alone to a LaTeX editor or run the following command here.

```sh
tectonic main.tex
```

The figure, finite arithmetic and bibliography are in the TeX file. No Python execution, external figure or BibTeX run is required to typeset the paper. Use repeated LaTeX passes if your editor does not resolve cross-references automatically.

## Verify the arithmetic

With Python 3.9 or later, run

```sh
python3 check_certificate.py
```

The script uses only the standard library. It expands both test polynomials exactly, checks every coefficient on the 20 intervals of Section 5, bounds the elementary functions by rational intervals and reproduces both numerical tables. It also reconstructs the first three polynomials on finite tori and checks the two worked examples and the coordinates of Figure 1 in the adjacent TeX file. A successful run ends with `All exact checks passed.` These computations verify finite inequalities and examples. The analytic arguments are in the manuscript.

## Reading guide

- Section 1 states the formula and the uniform theorem. Its numerator uses the signed ordinary coefficient denoted by \(a_{n,k}\) in Li, Li, Qi and Sun.
- Section 2 compares this coefficient with the two averages. Appendix B shows why the inverse implication needs more information.
- Sections 3 and 4 derive the moment formula and invert the average. Section 5 proves the zero-free disk used for the inversion.
- Appendix A supplies the field estimate for the explicit convergence rate. The qualitative limit also follows using the continuity theorem cited in Section 3.

