# Stage 4 positive branch

[Read the 33-page proof supplement](../../output/pdf/stage4_mass/stage4-mass.pdf) · [LaTeX source](stage4-mass.tex) · [Previous transfer supplement](../stage4_transfer/README.md) · [Review paper](../four_stage_review/paper.tex)

This supplement develops the positive branch of Theorem 1.1 in the illustrated review manuscript at commit `4018f4be1425d0a515e81c9872af8cadaa803331`. The result is **conditional on the stated analytical and numerical inputs**. The published paper, its certificates and the original review packet remain unchanged.

For the same family and positive window the supplement gives

$$
0.02550\,p^\gamma < M_f/R_0 < 534000\,p^\gamma,
\qquad 0<p\le3.11\cdot10^{-90},\qquad \gamma=T/\log\mu .
$$

The lower estimate uses the paired phase and radius bounds with $\gamma>43/115$. The upper estimate uses $r_A/R_n>.0034$ in the wedge calculation. The original upper coefficients 542130 and 542124 are both tested separately using printed intermediate bounds that round outwards. The proof gives no universal leading coefficient of the power law.

## Reading guide

| Section | Question answered |
| --- | --- |
| [1. Inputs and scales](stage4-mass.tex) | Which family, clock, signed path errors and initial data are used? |
| [2. Trapping](trapping.tex) | How do the terminal interpolants give regular, matched null data through the first marginal sphere and on to a strictly trapped sphere? Why is the scalar sign in the mixed Einstein equation fixed? |
| [3. Exterior launch](exterior.tex) | How does the edge control the whole exterior, including contact on the edge itself and the range outside the periodic comparison? |
| [4. Escaping cuts](escape.tex) | Why do the finite truncations continue, and why is the mass of the first marginal sphere a lower bound on every escaping cut? |
| [5. Exterior barriers](barriers.tex) | Which comparisons work on finite label truncations under the cylinder bound? |
| [6. Cylinder](cylinder.tex) | How do the moving boundary terms, two fluxes, projection, quadratic estimate and incident harmonic close the bootstrap on all escaping cuts? |
| [7. Null infinity and mass](infinity.tex) | Why is the conformal extension smooth on each compact interval? Why do Bondi time, generator affine length and normalized transverse lengths diverge? How do the two mass limits agree? |
| [8. Arithmetic](arithmetic.tex) | How are the [contact signs](contact.tex), [periodic calculation](periodic.tex), terminal density integrals and rounded mass constants verified? |

Section 7 first fixes the family member. Finite variation on every cylinder and an integrable difference of masses give convergence to a common limit. A uniform radial tail for that member identifies the limit with the final Bondi mass. The proof extends to every fixed exterior radius $r_*>2M_f$ and is uniform over $r\ge r_*$. Only after identifying that limit does the proof take $p\downarrow0$.

## Run the checks

Use Python 3.10 or later from the repository root. The periodic verifier uses `python-flint` for exact integer polynomial and matrix products. All other checks use the standard library. The runs here used Python 3.12.16 and python-flint 0.9.0. The programs read no file from the saved exterior calculation. The leaf and scalar programs pin the relevant inputs through the [evidence manifest](../../review/chain-audit/evidence.sha256).

```sh
s=paper/stage4_mass
python3 -B -S "$s/check_leaves.py"
python3 -B -S "$s/check_contact.py"
python3 -B "$s/check_periodic.py"
python3 -B -S "$s/check_mass.py"
python3 -B -S "$s/test_controls.py" -v
```

The default leaf check uses the supplied signed path and trapping records. To verify the density integrals independently, restore the [raw proposals](../../review/escape-independent/README.md) or use an existing rebuild. The lighter command needs only the terminal files from the clock tree. The full command also checks the signed node and phase extension streams. It locates the clock tree under the grandparent of the supplied working directory. Paths may be absolute.

```sh
python3 -B -S "$s/check_leaves.py" --clock tmp/stage4-clock
python3 -B -S "$s/check_leaves.py" --stage4 tmp/new-review/stage4
```

Both options were run, the latter on a separate fresh review tree. No raw proposals or build trees are copied into this directory.

| Program | Observed results |
| --- | --- |
| [check_leaves.py](check_leaves.py) | 400 signed paths including 288 positive paths, 47 positive groups, 66 patches, 575 terminal packets and 994 closed leaves. The raw density lower bound divided by the recorded bound is at least 1.000223338351. The minimum certified marginal radius in units of $R_n$ exceeds .00340118. |
| [check_contact.py](check_contact.py) | All 3,391,488 shifted polynomial coefficients are strictly negative over 512 boxes, by exact interpolation and a homogeneous change of variables. |
| [check_periodic.py](check_periodic.py) | From the four raw trial arrays and the period interval, the radial residuals are below 1.02e-11 and the transport residual is below 5.1e-12. The 1536 by 256 angular comparison and 6144 radial steps give an endpoint wave error below .000298. |
| [check_mass.py](check_mass.py) | The three upward bounds are 542129.567633867, 542123.986069068 and 533813.398565597. The last uses the stronger marginal radius with the original quadratic coefficient .722. |
| [test_controls.py](test_controls.py) | Eight tests cover missing leaves, a lost trapping sign, equality at a terminal threshold, a weakened mass estimate, polynomial moments and restrictions, insufficient printed precision and an excessively low upper target. |

## Remaining obligations

The analytical argument in Section 2 states precisely which **interior interval inclusions** are required from the [crossing calculation](../../review/escape-independent/trapping/README.md). The archived leaf records alone cannot certify that every interior box encloses the correct equation. The density check replaces the solver's density integral as an input to the scale calculation. The annular stopping radius, the center and seam bounds, and the interval evolution still depend on that solver. The signed transport, RT optical and face estimates, spectral and overlap inputs, and smooth collar are also conditional. The Cauchy identification, critical solution and negative branch have separate proofs and review obligations.

## Build the PDF

```sh
mkdir -p output/pdf/stage4_mass
tectonic -X compile -o output/pdf/stage4_mass paper/stage4_mass/stage4-mass.tex
```

The reviewed build used the cached Tectonic bundle with `--only-cached`. The PDF has no unresolved references or TeX layout warnings.
