# Figures for the illustrated review edition

The manuscript loads one TeX file and one PDF for each illustration.
The TeX layer supplies the labels in the manuscript fonts. Open the
compiled paper to see both layers. For typesetting, run `tectonic paper.tex`
from the directory containing the manuscript. The artwork is already included.

## Redrawing the figures

Use a working copy of the compact review packet or the project checkout.
The small typesetting archive omits the numerical inputs. From the root of
the unpacked compact packet, in an environment with NumPy, python-flint,
Pillow and ReportLab, run the following commands.

~~~sh
mkdir -p build
art=paper/four_stage_review/figures
python3 -B "$art/sample.py" build/samples.npz
python3 -B "$art/draw.py" build/samples.npz
python3 -B -S paper/four_stage_review/check_claims.py
tectonic -o build paper/four_stage_review/paper.tex
~~~

The first script needs NumPy and python-flint. The second uses NumPy,
Pillow and ReportLab. They can run in separate Python environments.
The second script replaces the 12 pairs of TeX and PDF files here. A
regeneration may change hashes, so check the archived manifest before
redrawing. Edit the plots and labels in `draw.py` and the captions in the
corresponding manuscript sections.

## Reading the figures

| Figures | Source and interpretation |
|---|---|
| 1, 3 | The finite Reiterer–Trubowitz table, read through the phase and axis routines. The physical radial coordinate and gradient follow Section 2.2. The plot uses trapezoidal quadrature in the optical label, interpolation in radius and log time, and sign reversal for the second half echo. The center trace uses a separate Fourier integral. The clock plot shows one optical period from the rising turn. |
| 2, 6, 10 | Qualitative sketches of the three outcomes, a local section of profile space and a compact regular past. The spacings and curvatures are illustrative. The graph sketch gives no quantitative neighborhood size. |
| 4 | The degree-192 Chebyshev trial from the refined mode file and its differentiated profile. |
| 5 | The circle from Proposition 3.1 and the identification of the three exterior directions in Section 4.1. The gap before the growing multiplier breaks the scale. |
| 7 | The reference index rule for the positive branch, with the projection coefficient rounded to one. Both axes for the phase plot use logarithmic spacing. |
| 8 | One point per closed interval from the trapping atlas and leaves. The script uses the lower stopping square in column 11 (zero based) and the rational attenuation in `review/chain-audit/leaves.py`. The ordinate is calculated before rounding the result for display. |
| 9 | The first terminal edge bound in each of the 112 negative records in `flow/paths.json`, placed on the corresponding equal subdivisions of each negative launch interval. This covers the core only. |
| 11 | The two inequalities in Theorem 1.1 on logarithmic axes and after division by log parameter. The plot uses the weaker printed upper constant 542130. |
| 12 | The nine cardinal polynomials and monomial defects in Appendix A.2, sampled at 2,001 points for display. |

All plots are explanatory. The mathematical comparisons use the enclosures
and the exact inequalities in the manuscript. Neither rendering nor
floating-point sampling supplies a bound used in the proof.
