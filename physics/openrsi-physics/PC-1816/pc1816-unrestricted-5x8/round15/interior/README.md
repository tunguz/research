# Interior of the viable state region

Fix the positive-sheet half-angles `(9/25, 11/50, 8/25, 1/32)`. A marginal is viable when all 729 individual word cones contain it. Use the eight real coordinates

```
x = (G00 − 1/3, G11 − 1/3, Re G01, Im G01, Re G02, Im G02, Re G12, Im G12).
```

The third diagonal entry is $1-G_{00}-G_{11}$. These two centered sets have rigorously bounded maximal radii.

| Set | Fully contained radius | Radius with a certified nonviable vertex |
| --- | ---: | ---: |
| Coordinate cube, maximum absolute coordinate ≤ r | 0.0017561 | 0.0017562 |
| Coordinate cross-polytope, sum of absolute coordinates ≤ r | 0.0071410 | 0.0071411 |

The intersection of the 729 word cones is convex. For the inner bounds, all 729 cones contain each of the 256 sign vertices of the cube and each of the 16 signed axial vertices of the cross-polytope. This proves containment of their convex hull as well.

For the upper cube radius, the corner with signs `(−,−,−,+,−,−,−,+)` violates the integer separating form for word 638. At the upper cross-polytope radius, the endpoint in the positive $\operatorname{Re}G_{02}$ direction violates the form for word 700. Both separating inequalities are strict, giving a strict upper bound on the corresponding maximal radius.

## Replay

Run `python3 verify.py` from this directory, with stock Python and a C++17 compiler. The checker builds the rational interval geometry directly from the four half-angles. For each vertex it checks all 729 labeled words independently. Round thirteen's LP code proposes compatible decompositions on a finite mesh of the six support planes and validates them using integer residuals and an invertibility bound. For 446 remaining vertex-word pairs, the replay checks the stored conic decompositions in `supplement.json.gz` on the full planes. It also verifies both integer separating forms in `outer.json` against the full word cones at their respective outer vertices.

With NumPy, SciPy, and Clarabel installed, `python3 verify.py --discover` can regenerate the supplemental inner witnesses.
