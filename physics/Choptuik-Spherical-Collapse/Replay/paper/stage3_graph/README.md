# Stage 3 proof supplement

[Read the 27-page supplement](../../output/pdf/stage3_graph/stage3-graph.pdf) · [Main LaTeX file](stage3-graph.tex) · [Input check](check_inputs.py)

This companion to [Proposition 4.1](../four_stage_review/graph.tex) in the illustrated paper at `4018f4be1425d0a515e81c9872af8cadaa803331` addresses [Fable's Stage 3 findings](../../review/four-stage-independent-2026-12-17/referees/stage3-retention/FINDINGS.md), especially F1 and G1–G6 in F2. The released manuscript and certificates are unchanged.

**Theorem 1.1 of the supplement** gives both directions of the local retention criterion. Fix a collar width $0<d\le 10^{-50}$. Choose the retention tolerance first, then a sufficiently small initial neighborhood. Within that neighborhood, the normalized profiles whose returns exist and stay within tolerance for all time form a codimension-one $C^1$ graph in the $C^2$ section. Its tangent space is $E_d\cap\ker\ell_s$, the direction $Z$ is transverse, and normalized returns on the graph converge to $f$ in $C^2$ at rate $O(0.95^n)$.

For the [main theorem](../four_stage_review/paper.tex), the key qualification is **for each fixed $d$, in a neighborhood whose size may depend on $d$**. The construction reserves margins proportional to $d$. It gives no numerical lower bound on the neighborhood size. Lemma 4.2 of the illustrated paper concerns a single return. Its comparison tables are unnecessary here. The Stage 4 parameter window is a separate argument.

## Where to check each implication

| Question | Location in the supplement | Point to verify |
| --- | --- | --- |
| G1. Can the optical flow be iterated? | [Proposition 3.1](flow.tex), p. 3 | Affine coordinates fix the expanding interval. The characteristic integral equation preserves the core normalization and gives analytic dependence through a full turn and a time buffer. |
| G2. Does the flow represent the physical equation? | [Proposition 3.2 through Corollary 3.4](flow.tex), pp. 5–9 | Transport of the initial label reconstructs the clock and gives uniqueness already at $C^1$. The event map loses one derivative. |
| G3. Does the spectral count transfer? | [Lemmas 4.1–4.2 and Proposition 4.3](spectral.tex), pp. 10–13, and [Proposition 5.2](split.tex), pp. 14–15 | The same Stage 2 anchored operator has a remainder gaining one derivative. Restrict the resolvent, identify the two gauges, then separate the optical label freedom. The end of Section 4 also gives the event differential raised as G7. |
| G4. Can the exterior create an extra expanding mode? | [Proposition 6.1](collars.tex), pp. 16–19 | Nested integrals give a uniform kernel bound. The successive width factors have bounded product, giving exterior spectral radius at most $\rho^2$. |
| How do the two regularity levels meet? | [Section 7](graph.tex), pp. 19–21 | The decaying sequence equation, capture near the entire phase curve and restriction of the expanding plane give compatible graphs. The launch equation is differentiated into the weaker space. |
| G5. Are graph readings genuine returns? | [Lemma 5.1](split.tex), p. 14, and [Proposition 8.1](restart.tex), pp. 21–23 | A transported change of labels and a reserved quarter of the collar cover a full physical restart whether its event precedes or follows a fixed-time restriction. |
| G6. Does every retained profile belong to the graph? | [Proposition 9.1 and conclusion](converse.tex), pp. 24–26, with [Lemma 7.1](graph.tex) | Backward feet give one generator for all turns. A separate contraction controls the transported labels. Uniform continuous-time control on each interval suffices even if the timing errors accumulate. |

## Dependencies and verification

[Sections 1–2](stage3-graph.tex) state the hypotheses. [Section 10](references.tex) maps them to the source files. The argument assumes the regular Reiterer–Trubowitz echo, its optical and physical identities, the [true rising turn, jets and collar estimates](../../review/retention-independent/axis.md), and the [anchored Stage 2 theorem](../../review/spectral-independent/continuum.md) including the [trial comparison](../../review/trial-independent/). The strong-space count and nonlinear graph are derived in the supplement.

Run from the repository root with Python 3 and Tectonic. The Python check needs only the standard library. Omit `--only-cached` if the TeX bundle is being installed for the first time.

```sh
python3 -B -S paper/stage3_graph/check_inputs.py
python3 -B -S paper/stage3_graph/test_controls.py -v
mkdir -p tmp/pdfs/stage3_graph
tectonic -X compile --only-cached --keep-logs --keep-intermediates \
  -o tmp/pdfs/stage3_graph paper/stage3_graph/stage3-graph.tex
```

The expected check result begins with `PASS_GIVEN_INPUTS`. It pins four JSON files by SHA-256 and compares the phase, scale, jets, spectral data and scalar margins by exact rational arithmetic. For the Taylor remainder divided by $d$, the maximum occurs at $10^{-50}$. The [negative controls](test_controls.py) alter six input values and three margin assumptions in memory to test the arithmetic checks independently of the file hashes. These programs do not rebuild the upstream enclosures or mechanically verify the analysis.
