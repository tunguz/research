# Round 36 — A spectral neighbourhood for perpendicular type 3

**Perpendicular type 3 cannot yield a $5\times8$ pseudo-telepathy game throughout a two-dimensional region around $(5,6,10)/21$.** The exclusion holds for every marginal eigenbasis and every choice of companion bases. A simple sufficient condition on the ordered eigenvalues of Alice's trace-one marginal is
$$
 \boxed{\displaystyle
 \max\left\{\left|\lambda_1-\frac5{21}\right|,
            \left|\lambda_2-\frac6{21}\right|,
            \left|\lambda_3-\frac{10}{21}\right|\right\}\le\frac1{1402}.}
$$
Both spectral coordinates can vary simultaneously, subject to $\lambda_1+\lambda_2+\lambda_3=1$. All boundaries are included.

Let $u,v$ be perpendicular qutrit rays, each appearing in two of Alice's first four projective bases. The four complex companion bases are arbitrary. In the stated spectral region, every perfect quantum strategy in this profile admits a perfect classical strategy. The proof allows pure or mixed shared states, an arbitrary finite fifth Alice POVM and any finite family of finite Bob POVMs. In particular it excludes $5\times8$ pseudo-telepathy.

## The full regions

Write $c=(5,6,10)$ and set
$$
 G=\left(\frac{300}{\det\rho_A}\right)^{1/3}\rho_A,\qquad
 \mu_i=\left(\frac{300}{\lambda_1\lambda_2\lambda_3}\right)^{1/3}\lambda_i.
$$
For positive spectra define $\mathcal R_e$ by $\max_i|\mu_i-c_i|\le e$. The proof gives two results.

| Spectral condition | Eigenbasis condition | Included trace-one radius in maximum norm |
|---|---|---:|
| $\mathcal R_{1/50}$ | Every eigenbasis | $1/1402$ |
| $\mathcal R_{1/20}$ | $k\ge3/5$ | $1/562$ |

Here $w$ is perpendicular to $u,v$, and $a,b$ are unit eigenvectors for the largest and middle eigenvalues. Define
$$
 G_0=5I+5aa^*+bb^*,\qquad s=1-|a_w|^2,\qquad
 k=10-(G_0)_{ww}=5s-|b_w|^2.
$$
Use the reference spectrum to compute $k$ even when the actual eigenvalues differ. Orthonormality gives $4s\le k\le5s$. In particular the larger exclusion applies whenever $|a_w|^2\le17/20$, for every middle eigenray.

![Trace-one spectral regions for all eigenbases and for k at least three fifths](region.svg)

The point marks the [Round 35 spectrum](../round35/README.md). The shaded regions show the full normalized bounds. For example $(299,361,600)/1260$ has maximum shift $1/1260$, which exceeds $1/1402$, and still belongs to the region for every eigenbasis.

To check any positive proportional triple, use the [exact membership test](region.py) from the project directory.

```sh
python3 -B round36/region.py 299 361 600
```

It accepts integers, decimals and fractions, and sorts the weights. The test compares $(c_i\pm e)^3\prod_j\lambda_j$ with $300\lambda_i^3$ using rational arithmetic. This also works before trace normalization by homogeneity. The SVG is illustrative. Its generator fixes one $\mu_i$ at an endpoint, varies a second and computes the third from the determinant.

## Why the stated trace-one radii work

Let $x_i=21\lambda_i$, $r$ be the trace-one radius and $t=21r$. Then $\sum_i x_i=21$, $|x_i-c_i|\le t$ and
$$
 \mu_i^3=300x_i^2/(x_jx_k)
$$
for either ordering of the remaining two indices. Moving mass from another coordinate to $x_i$ strictly increases this ratio. Thus the maximum occurs at $x_i=c_i+t$ and the minimum at $c_i-t$. With the other two coordinates now of fixed sum, their product increases with the smaller of the two, since the allowed intervals stay disjoint. At the maximum of the ratio, lower the smaller remaining coordinate by $t$ and leave the larger unchanged. At the minimum, increase the smaller one by $t$.

[The rational checker](spectra.py) tests all six extrema at each claimed radius. The next larger reciprocal radii $1/1401$ and $1/561$ already have points outside their respective normalized regions. This only describes the conversion between regions. It gives no obstruction to a stronger proof.

The first row also excludes every trace-one marginal within operator norm $1/1402$ of **any** marginal of spectrum $(5,6,10)/21$. The min-max characterization of eigenvalues bounds each ordered eigenvalue shift by the operator norm of the perturbation. The second row still requires the actual eigenvectors to satisfy its condition.

## Exhausting the eigenbases

| Closed parameter range | Spectral error $e$ | Certificate |
|---|---:|---|
| $0\le k\le1/4$ | $1/50$ | [Low range](low/PROOF.md) · [116 cells](low/verify.py) |
| $1/4\le k\le3/5$ | $1/50$ | [Middle range](main/PROOF.md) · [223 cells](main/verify.py) |
| $s\le1/4,\ 3/5\le k\le5/4$ | $1/20$ | [Upper range](qubit/PROOF.md) · [111 cells](qubit/verify.py) |
| $1/4\le s\le1$ | $1/20$ | [Top eigenray](structure/PROOF.md) · [6 cells](structure/verify.py) |

For $s\le1/4$, $k\le5/4$, so the first three rows cover the whole range. For $s\ge1/4$ the last row suffices. The last two rows together cover all $k\ge3/5$ even at the larger spectral error.

### Why fixed determinant helps

If there is no perfect classical strategy, every Alice word must be excludable at some Bob setting. The [word determinant test](../round33/schur/PROOF.md#the-same-fifth-outcome) is homogeneous of degree three in the marginal. For any admissible Hermitian witness $F$ with $T=\operatorname{tr}(GF)<0$, each refined fifth ray $f$ must satisfy
$$
 T(Gf)^*F(Gf)+300f^*\operatorname{adj}(F)f\le0.
$$
Keeping the determinant at 300 preserves the exact coefficient used to combine the two companion planes. The determinant also limits the simultaneous shifts of the two smaller eigenvalues. Those limits tighten the diagonal bounds on both planes.

The low and middle certificates use the reference entries of $G_0$ to partition the eigenbases. The proof bounds the entries of the actual $G$ and $G^2$ over each cell and rephases the actual couplings. A rotation in the repeated plane gives a bound on $(G^2)_{uw}$ that works even when $G_{uw}=0$. The local forms yield [quadratic inequalities](supports.py) on the same fifth outcome before summing by POVM completeness. The upper proof uses spectral variances and the actual diagonal imbalance. The last proof bounds the middle eigenray's contribution using its compression and one common real matrix entry.

## Reproduction

Run the [combined exact replay](verify_all.sh) from the project directory.

```sh
bash round36/verify_all.sh
```

The driver checks [digests](SHA256SUMS) for every verification dependency, proves the spectral inclusions and replays all four covers. The verification code and data are self-contained within Round 36. Use Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers. Set `JOBS` for the worker count, `CXX` for the compiler and `PYTHON` for the interpreter.

The [sphere checker](cover.cpp) and [joint trace generator](low/traces.py) use floating-point proposals. Every acceptance uses exact integer or rational comparisons and directed bounds. Subdivision counts can vary by compiler. An unresolved patch or a missing cell fails verification.

The combined replay passed in 4 minutes 26 seconds with 18 workers. It checked 4,977 quadratic supports and 28,354 extra joint trace rows. Across all four ranges the final covers used 44,901,840 pairs of axis patches, in addition to the local checks. The following counts describe this run.

| Range | Local axis pairs | Final axis pairs | Final pairs using the pointwise test |
|---|---:|---:|---:|
| Low | 30,624,420 | 13,171,113 | 9,981,519 |
| Middle | 9,125,550 | 30,076,287 | 24,066,152 |
| Upper | — | 1,627,245 | 884,356 |
| Top eigenray | — | 27,195 | 0 |

## What remains open

The proof gives sufficient regions and makes no claim of maximality. Other spectra in perpendicular type 3, general nonperpendicular configurations and unrestricted $5\times8$ remain open. To enlarge the uniform region, the next target is the range $k<3/5$. The other two proofs already cover $k\ge3/5$ at the larger spectral error.
