# Round 41 — Closing the spectral gap between Rounds 39 and 40

**The entire gap is excluded for perpendicular type 3, including $(65,69,119)/253$, for every marginal eigenbasis and all complex companion bases.** Let $\rho_A$ be Alice's positive definite trace-one marginal. Define
$$
 G=(300/\det\rho_A)^{1/3}\rho_A,\qquad L\le M\le H\ \text{the eigenvalues of }G .
$$
The closed region is
$$
 \boxed{9.42\le H\le10.147,\qquad 0\le M-L\le0.646.}
$$
It contains the [Round 39 box](../round39/README.md), whose largest possible lower gap is at most $5.91-5.36=0.55$, and the [Round 40 strip](../round40/README.md). It extends to equality of the two smaller eigenvalues at every height.

Alice has two projective qutrit bases through each of two perpendicular rays $u,v$. Her fifth measurement may be any finite POVM. For pure or mixed shared states in the region and **any finite family of finite Bob POVMs**, a perfect quantum strategy implies a perfect classical strategy. In particular there is no $5\times8$ pseudo-telepathy game with these properties. Other spectra in this profile and unrestricted $5\times8$ remain open.

![The blue region bridges the gold Round 39 box and purple Round 40 strip. The dashed hexagon around the test point is included. Round 37 lies separately at left.](region.svg)

## Reading the region at trace one

Let $\lambda_1\le\lambda_2\le\lambda_3$ be the eigenvalues of $\rho_A$. A simple sufficient condition is
$$
 \boxed{0.455\le\lambda_3\le0.482,\qquad \lambda_2-\lambda_1\le0.030.}
$$
Indeed for $z=\lambda_3$, $\delta=\lambda_2-\lambda_1$,
$$
 H^3=\frac{1200z^2}{(1-z)^2-\delta^2},\qquad
 (M-L)^3=\frac{1200\delta^3}{z((1-z)^2-\delta^2)} .
$$
Both quantities are nondecreasing in $z$ and $\delta$ on this rectangle. In particular the derivative of the second denominator in $z$ is $(1-z)(1-3z)-\delta^2<0$. The [rational checker](region.py) checks the two extreme corners and the full strip's boundaries.

### The test spectrum

At $p=(65,69,119)/253$ the two exact comparisons reduce to
$$
 H^3=\frac{283220}{299},\qquad (M-L)^3=\frac{1280}{35581}.
$$
Thus $H\approx9.820891$ lies strictly between $9.52$ and $10.047$, with $M-L\approx0.330114$. The proof includes the entire closed trace-one neighbourhood
$$
 \boxed{\max_i|\lambda_i-p_i|\le1/133 .}
$$
To check this, fix $r=1/133$. The positive ordered trace-one points in this ball form a hexagon with vertices $p$ plus all permutations of $(-r,0,r)$. Write $(l,m,h)$ for a point in the hexagon. The coordinate intervals remain disjoint even at $r=1/132$.

* Transferring weight from either smaller coordinate to $h$ increases $H^3=300h^2/(lm)$. On each extreme edge for $h$, the product $lm$ is monotone since $l+m$ is fixed and $l<m$. Thus both height extrema are at vertices.
* To maximize $300(m-l)^3/(lmh)$, transfer weight from $l$ to $m$ until $l$ is minimal or $m$ maximal. At minimal $l$ transfer from $h$ to $m$, increasing $(m-l)^3/m$ and $1/h$. At maximal $m$ transfer from $l$ to $h$, decreasing $lh$ and increasing $m-l$. Both paths lead to the shift $(-r,r,0)$.

All six vertices pass the exact inequalities. At $1/132$ the shift $(-r,r,0)$ exceeds the lower-gap limit. This bounds containment in this particular strip. It leaves the existence of a strategy at that larger radius undecided.

## Covering all marginal eigenbases

Let $w$ be the common perpendicular and $t=H-G_{ww}$. The proof uses the actual displacement $t$, with no choice of reference eigenbasis.

| Normalized height | Displacement | Proof |
|---|---|---|
| $9.42\le H\le10.047$ | $0\le t\le3/4$ | [Round 41 main cover](main/PROOF.md) |
| $10.047\le H\le10.147$ | $0\le t\le3/4$ | [Round 40 lower cover](../round40/main/PROOF.md) |
| $9.42\le H\le10.147$ | $t\ge3/4$ | [Round 40 broad upper cover](../round40/upper/PROOF.md) |

**The new step is to condition the two-plane bound on the actual companion axes.** Of the 402 cells, 125 close with one plane and 277 use both planes at the same fifth outcome. In 77 of the latter cells the checker tries additional local forms. It uses a form's inequalities only when one common direction is certified on both retained axis patches. This lets the proof exploit tighter bounds on those patches while preserving the other plane's guarantee for every possible basis. The [main proof](main/PROOF.md#additional-bounds-conditional-on-the-retained-axes) details the two separate checks.

An independent [one-plane proof](upper/PROOF.md) also covers $0.55\le t\le0.75$ across the new height range. It chooses the repeated ray maximizing $|G_{iw}|^2+2.3G_{ii}$ and retains a positive correction from the variance and the square of the lower gap. Together with the previous upper theorem it handles $t\ge0.55$ in this range without using the two-plane bounds.

## A separate coherence constraint at every spectrum

For this result only, rescale to $G_{ww}=1$. Write $x=G_{uu}$, $y=G_{vv}$, $h=|G_{uw}|$, $g=|G_{vw}|$ and $c=G_{uv}$. By the [six-box argument](point/PROOF.md), a perfect quantum strategy without a perfect classical strategy requires
$$
 0.59\le x,y\le0.61,\quad 0.075\le h,g\le0.10
 \quad\Longrightarrow\quad |c|>1/20 .
$$
This excludes the [Round 40 test marginal](../round40/README.md#next-test) and a closed box of radius $1/100$ in $(x,y,h,g,\Re c,\Im c)$. At its center $x=y=3/5$, $h=g=2/23$, $c=0$. In units of $1/115$ the antisymmetric eigenvalue is 69 and the symmetric block has diagonal $(69,115)$ and coupling $10\sqrt2$, giving eigenvalues 65 and 119. The spectral proof above covers every orientation with this spectrum.

## Exact replay

From the project directory run

```sh
JOBS=20 bash round41/verify_all.sh
```

The [combined verifier](verify_all.sh) checks the [23 file digests](SHA256SUMS), exact membership calculations, [earlier inputs](inputs.sh) from Rounds 38 and 40, and all three Round 41 covers. It uses Python 3.9 or newer and a C++17 compiler with signed 128-bit integers. Set `PYTHON`, `CXX` and `JOBS` as needed. Floating point proposes directions and witnesses. The proof uses rational enclosures and integer comparisons for acceptance. The [plot generator](plot.py) is outside the proof.

| New cover | Cells | Final axis patch pairs | Using projected fifth outcomes |
|---|---:|---:|---:|
| [Main](main/verify.py) | 402 | 86,758,614 | 74,446,381 |
| [One plane](upper/verify.py) | 219 | 7,126,608 | 3,744,701 |
| [Coherence](point/verify.py) | 6 | 1,706,175 | 1,461,689 |

The combined replay passed in 5 minutes 32 seconds with 20 workers. The main replay also checked 23,743,269 local leaves, 23,310 joint trace tests, 5,777 common axial inequalities and 19,404 conditional ones. Counts can vary with the proposed witnesses. The following quick checks verify the manifest, the marginal partition and the spectral conversion. They omit the sphere replays.

```sh
bash round41/verify_all.sh --checksums
python3 -B round41/main/verify.py --partition
python3 -B round41/region.py --check
python3 -B round41/region.py 65 69 119
```

## Next test

The [Round 37 region](../round37/README.md) has $9.95\le H\le10.05$ and $0.9\le M-L\le1.1$. Extending the new strip to $M-L\le1.1$ in that height interval would connect the two regions. The Round 40 broad theorem already covers $t\ge3/4$ there.

One test is the spectrum $(20,23,39)/82$. Take the trace-one marginal
$$
 \frac1{82}\begin{pmatrix}22&-1&3\\-1&22&3\\3&3&38\end{pmatrix}.
$$
Its antisymmetric eigenvalue before dividing by 82 is 23 and the symmetric block has eigenvalues 20 and 39. It gives $H\approx9.973$, $M-L\approx0.767$ and $t\approx0.256$. This is a target for the lower range. No winning game is known there.
