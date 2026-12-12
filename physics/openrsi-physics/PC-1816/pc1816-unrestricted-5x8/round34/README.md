# Round 34 — Equal top weights, arbitrary middle eigenray

**The equal-weight case is closed for all companion bases.** In the perpendicular type 3 profile let $u,v$ be the orthogonal repeated rays, each present in two of the first four Alice bases, and let $w$ be their common perpendicular. Suppose Alice's trace-one marginal has eigenvalues $(5,6,10)/21$ and the eigenray $a$ for $10/21$ satisfies
$$
 |a_u|^2=|a_v|^2.
$$
Then every perfect quantum strategy in this profile admits a perfect classical strategy. In particular this excludes a $5\times8$ game witnessing pseudo-telepathy. The result holds for pure or mixed shared states, arbitrary complex companion bases, an arbitrary finite fifth Alice POVM and any finite family of finite Bob POVMs.

## Which marginal eigenbases are included?

Choose phases, put $C=|a_w|^2$, $s=1-C$ and write
$$
 a=(\sqrt{s/2},\sqrt{s/2},\sqrt C),\qquad
 G=21\rho_A=5I+5aa^*+bb^* .
$$
Up to global phase, every unit middle eigenvector $b\in a^\perp$ is of the form
$$
 b=\sqrt\theta\,(-\sqrt{C/2},-\sqrt{C/2},\sqrt s)
   +e^{i\phi}\sqrt{1-\theta}\,(1,-1,0)/\sqrt2,
 \qquad 0\le\theta\le1.
$$
The two vectors in this expansion are orthonormal even at $C=0,1$. [Round 33](../round33/README.md) treated $\theta=0$ along the full $C$ interval. Here the phase and mixing weight are free. In particular $G_{uu}$ and $G_{vv}$ may differ. Swap $u,v$ to put $d=(|b_u|^2-|b_v|^2)/2\ge0$. Then $d^2\le C\theta(1-\theta)\le1/4$.

## How the proof covers the full interval

The useful second coordinate is $k=10-G_{ww}=s(5-\theta)$, so $4s\le k\le5s$. All four entries in this table are closed ranges.

| Range | Certificate |
|---|---|
| $1/4\le s\le1$ | The [Round 32 trace proof](../round32/structure/PROOF.md) covers $0\le C\le3/4$ even without equal weights. |
| $23/200\le s\le1/4$ | The [projected fifth-outcome proof](qubit/PROOF.md) tracks the linked changes in one diagonal and one coupling as $d$ varies. Eight cells cover the full range of $\theta$. |
| $2/25\le k\le3/5$ | The [joint proof](moment/PROOF.md) combines both companion planes at each individual fifth outcome. Its 49 rectangles in $(k,d)$ each allow the full range of the remaining mixing parameter. |
| $0\le k\le2/25$ | The [endpoint proof](near/PROOF.md) puts the two coupling magnitudes in a sector certified by 415 of the earlier Schur boxes. It includes $s=0$. |

For $s<23/200$ we have $k\le5s<23/40<3/5$, so the last two rows cover everything left by the first two.

### Why the two planes still work

With a free middle eigenray the two companion planes can require different local bounds. The joint proof chooses a separate diagonal and bound on the off-diagonal modulus for each plane. It combines these two forms in one Hermitian matrix. For a given fifth ray $f$ the opposite plane bounds $|(Gf)_v|^2$, and a positive term from the adjugate improves the estimate. Together they give inequalities of the form
$$
 300 |f_v|^2\ge\tau |(Gf)_w|^2-\kappa |(Gf)_u|^2 .
$$
The verifier proves 21 such inequalities in each rectangle by strict principal-minor tests. It combines them with the ordinary projected bounds **before** using completeness of the fifth measurement. The reference replay checked 1,029 quadratic inequalities and 1,872,555 final pairs of axis patches in this step.

## Reproduction

From the project directory run

```sh
bash round34/verify_all.sh
```

The [driver](verify_all.sh) checks file digests, polynomial identities, all three Round 34 certificates and the lower-$C$ proof from Round 32. It requires Python 3.9 or later with the standard library and a C++17 compiler supporting signed 128-bit integers. Set `JOBS=1` for serial replay. `PYTHON` and `CXX` select the executables. No optimization solver is needed.

The [identity checker](identities.py) independently derives the squared couplings and cofactor formulas from the spectral diagonals and Jacobi's identity. After substituting $Z=ky$, $s=(k+Z)/5$, all compared expressions are polynomials of degree at most four in **each** of $k,y,d$. The maximum degree comes from products of two squared couplings. Equality on five distinct rational values per variable proves the identities by successive univariate interpolation. Some nodes lie outside the physical domain, which is valid for these polynomial equalities. The actual exclusions use closed interval and sphere covers.

The [projected](qubit/verify.py) and [joint](moment/verify.py) verifiers share the [sphere checker](cover.cpp). The Python programs supply directed bounds and the checker uses exact integer comparisons for acceptance. Floating-point suggestions can change the subdivisions. Each accepted replay must cover every patch, including boundaries. The [endpoint verifier](near/verify.py) selects, checks and replays the needed [Round 32 boxes](../round32/joint/cells.txt).

## Remaining case

At this spectrum a surviving perpendicular type 3 strategy must have unequal top weights. The [Round 32 restrictions](../round32/README.md) also still apply. The general perpendicular profile and unrestricted $5\times8$ remain open.

For a next test, keep the diagonal imbalance $d_G=(G_{uu}-G_{vv})/2$ as a coordinate and introduce $q=(|a_u|^2-|a_v|^2)/2$. Subtracting the two repeated-coordinate diagonals of $G^2$ gives
$$
 |G_{uw}|^2-|G_{vw}|^2=40q-2k d_G .
$$
The sum is still $5k-4|b_w|^2-k^2$. This gives both couplings in terms of the changed top weights and makes a direct extension of the joint proof possible to test.
