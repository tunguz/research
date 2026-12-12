# Round 37 — Uniform spectral radius 1/562 for perpendicular type 3

**The low and middle ranges are closed at the larger radius.** Write $\lambda_1\le\lambda_2\le\lambda_3$ for the eigenvalues of Alice's trace-one qutrit marginal. For every marginal eigenbasis and all complex companion bases, perpendicular type 3 excludes $5\times8$ pseudo-telepathy whenever
$$
 \boxed{\displaystyle
 \max_{1\le i\le3}|\lambda_i-c_i/21|\le 1/562,\qquad c=(5,6,10).}
$$
The eigenvalues may vary together, including on the boundary. The previous uniform radius was [1/1402](../round36/README.md).

Here $u,v$ are perpendicular rays, each repeated in two of Alice's first four projective bases. Alice's fifth measurement may be any finite POVM. For pure or mixed shared states satisfying the spectral condition and **any finite family of finite Bob POVMs**, a perfect quantum strategy implies a perfect classical strategy. In particular this holds for eight Bob settings.

## The full excluded region

For a positive marginal, scale to determinant 300 and write
$$
 G=\left(\frac{300}{\det\rho_A}\right)^{1/3}\rho_A,\qquad
 \mu_i=\left(\frac{300}{\prod_j\lambda_j}\right)^{1/3}\lambda_i.
$$
The proof covers **all** spectra with $\max_i|\mu_i-c_i|\le1/20$. Round 36 had this bound for $k\ge3/5$ and a bound of $1/50$ for all eigenbases. Round 37 removes the condition on $k$.

![Uniform excluded spectra in the trace-one plane. The dashed hexagon is the requested radius.](region.svg)

The dashed hexagon represents the three simultaneous trace-one bounds. The blue outline encloses the full normalized region and the inner teal outline shows the previous uniform result. For example $(119,145,240)/504$ lies in the new region even though its maximum shift is $1/504>1/562$.

The [exact spectrum test](region.py) accepts three positive proportional weights in any order, as integers, decimals or fractions. From the project directory run

```sh
python3 -B round37/region.py 119 145 240
```

Membership uses rational comparisons of $(c_i\pm1/20)^3\prod_j\lambda_j$ with $300\lambda_i^3$. The plot is only an illustration. Regenerate it with `python3 -B round37/region.py --svg > round37/region.svg`.

### Converting to trace-one radius

For $x_i=21\lambda_i$ and $r=1/562$, the constraints are $|x_i-c_i|\le21r$ and $\sum_i x_i=21$. For distinct indices $i,j,l$,
$$
 \mu_i^3=\frac{300x_i^2}{x_j x_l}.
$$
Transferring weight into $x_i$ strictly increases this ratio. Its maximum and minimum therefore have $x_i=c_i+21r$ and $x_i=c_i-21r$, respectively. At either endpoint the sum of the remaining coordinates is fixed. Their allowed intervals are disjoint, so their product increases with the smaller coordinate. For the maximum ratio decrease the smaller coordinate by $21r$ and keep the larger one fixed. For the minimum ratio increase the smaller by $21r$.

[The spectral verifier](spectra.py) checks all six extrema by rational arithmetic. It also checks that the shift $(-1,0,1)/561$ from $c/21$ already takes the largest normalized eigenvalue above $10+1/20$. This limits the conversion to reciprocal radii. It leaves open whether the exclusion extends further.

The result also covers every trace-one marginal within operator norm $1/562$ of **any** marginal of spectrum $c/21$. The min-max characterization of ordered eigenvalues bounds each shift by this operator norm, and the proof allows the eigenvectors to change freely.

## Why the four covers suffice

Let $w$ complete the orthonormal frame $u,v,w$, and let $a,b$ be the unit top and middle eigenvectors of $G$. Set
$$
 s=1-|a_w|^2,\qquad k=5s-|b_w|^2 .
$$
Here $k$ uses the reference gaps 5 and 4 even when the spectrum changes. Orthonormality implies $0\le|b_w|^2\le s$, so $4s\le k\le5s$. For $s\le1/4$ the first three rows exhaust the possible $k$. For $s\ge1/4$ the last row suffices. All four proofs use the same closed normalized error $1/20$.

| Range | Cells | Proof and exact replay |
|---|---:|---|
| $0\le k\le1/4$ | 116 | [Low range](low/PROOF.md) · [Verifier](low/verify.py) |
| $1/4\le k\le3/5$ | 252 | [Middle range and shared bounds](main/PROOF.md) · [Verifier](main/verify.py) |
| $s\le1/4,\ 3/5\le k\le5/4$ | 111 | [Round 36 upper range](../round36/qubit/PROOF.md) · [Verifier](../round36/qubit/verify.py) |
| $s\ge1/4$ | 6 | [Round 36 top eigenray](../round36/structure/PROOF.md) · [Verifier](../round36/structure/verify.py) |

### What changed in the lower ranges

The [new chart](chart.py) uses the actual coupling magnitudes $|G_{uw}|,|G_{vw}|$ and the half-difference of the actual repeated-ray diagonals. The variance at $w$ and compression to each plane restrict these three entries. The fixed determinant then relates the diagonal sums and second moments, even if one coupling vanishes. This keeps the enclosures tight as the spectrum varies.

For the cells requiring both planes, each refined fifth outcome $f$ must satisfy both sets of constraints at once. Rephase the coordinates so $G_{vw}=g\ge0$ and write $Gf=(p,q,r)^T$. Every equatorial direction in the opposite plane gives an ordinary test for every pair of companion axes. Maximizing over its phase yields
$$
 300|f_u|^2\ge2g\big(\Re(\bar q r)+|q||r|\big).
$$
The [two-plane proof](strong/PROOF.md) combines this with a joint form, keeping the trace multiplier common to all adjugate terms. At least one endpoint of the multiplier interval works for each $f$. [Exact leading-minor tests](strong/supports.py) establish a shared inequality at both endpoints. The [sphere cover](cover.cpp) uses these inequalities before summing over $f$ to contradict POVM completeness.

## Reproduction

Run the [combined verifier](verify_all.sh) from the project directory.

```sh
bash round37/verify_all.sh
```

The driver checks [15 file digests](SHA256SUMS), including the four unchanged dependencies in Round 36, then replays the spectral conversion, domain bounds and all four covers. It needs Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers. Set `JOBS` to change the worker count, `CXX` for the compiler and `PYTHON` for the interpreter.

The new [low table](low/cells.txt) and [middle table](main/cells.txt) specify boxes and local form bounds. The [driver](replay.py) checks every elementary product for containment or exact emptiness. Floating-point computations propose directions and thresholds. Acceptance uses rational or integer tests, with outward rounding of enclosures. An uncovered patch or gap fails verification. Patch counts can vary with the compiler.

The combined replay passed in 2 minutes 40 seconds with 16 workers. The new ranges verified 5,145 quadratic supports and 27,807 additional joint trace rows. The four final covers checked 26,277,159 pairs of axis patches in this run.

| Range | Local pairs | Final pairs | Final pairs using a pointwise test |
|---|---:|---:|---:|
| Low | 25,712,274 | 7,307,937 | 5,207,086 |
| Middle | 7,922,082 | 17,314,782 | 13,004,001 |
| Upper | — | 1,627,245 | 884,356 |
| Top eigenray | — | 27,195 | 0 |

## Scope

The result gives a sufficient spectral neighbourhood. The perpendicular type 3 problem at general spectra, the nonperpendicular case and unrestricted $5\times8$ remain open.
