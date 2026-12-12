# Round 25 — Mixed tilts and obtuse azimuths with perpendicular repeated rays

**Every pair of azimuths is excluded at the four original mixed slopes, with an independent tolerance of $1/100$ in each slope.** At the original obtuse-angle point, the certified half-width in all six coordinates grew from $1/1000$ to $3/40$, a factor of 75. These exclusions allow every shared state, including complex non-diagonal marginals, every finite fifth Alice POVM and any finite collection of finite Bob POVMs. They imply an all-state $5\times8$ exclusion on each stated domain. The rest of the perpendicular type-3 profile remains open. [All-azimuth proof](angles/PROOF.md) · [Central box proof](large_center/PROOF.md)

## Coordinates and checked regions

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. In each basis through $u$, write the companion nearer to $v$ as $v+r e^{i\phi}w$ before normalization. Define the two slopes through $v$ by exchanging $u$ and $v$. Order the slopes within each plane and let $t=\tan(\alpha/4)$, where $\alpha\in[0,\pi]$ is the azimuth separation of its two nearer rays. The center in the order $(r_1,r_2,r_3,r_4,t_u,t_v)$ is
$$
                  (2/5,\ 9/10,\ 1/2,\ 3/4,\ 3/5,\ 1/2).
$$
The central azimuths are about $123.86^\circ$ and $106.26^\circ$. A half-width below applies independently in every indicated coordinate.

| Region | Four amplitude slopes | Two azimuths |
|---|---|---|
| Full angular square | Each central slope $\pm1/100$ | Both independently anywhere in $[0,180^\circ]$ |
| Centered obtuse-angle box | Each central slope $\pm3/40$ | Each central $t$ value $\pm3/40$ |
| Nearly opposed pairs | Each central slope $\pm3/100$ | Both independently in $[\pi-4\arctan(1/10),\pi]$ |

The centered box is covered by 15 closed rectangles for one relative phase orientation and 16 for the other. The two azimuth ranges are approximately $110.80^\circ$ to $136.08^\circ$ and $92.10^\circ$ to $119.60^\circ$. A direct fit at half-width $1/10$ did not yield a strict certificate. The optimal width is unknown. [Central cover and verifier](large_center/PROOF.md)

The angular verifier checks each of the 100 closed cells of $[0,1]^2$ in the two $t$ coordinates, for both relative phase orientations. Forty-two certificates per orientation suffice. For each cell, the verifier checks its entire product with the four slope intervals. [Angle proof and verifier](angles/PROOF.md)

The five-setting word obstruction uses one conjugate copy of each fifth-measurement ray. Every completed-word decomposition yields a decomposition of $I\otimes G$ for the same marginal $G$. Each term is a sum of positive product operators and hence stays positive under partial transpose. Enforcing this property in both the prescribed slots and the free fifth slot makes the all-angle result possible. The final sign is checked on a full $3\times3$ Hermitian matrix. [First-moment construction](first_moment/PROOF.md) · [Old-slot transpose test](angles/PROOF.md)

## Other all-state exclusions

- At the center itself, independent matched projector perturbations of the first four qutrit bases by operator distance **$1/50$** are allowed. The two occurrences of a repeated ray can move apart and the bases can leave the nominal planes. Both phase orientations have seven-word certificates. [Projector neighbourhood](projectors/PROOF.md)
- A separate box allows slope pairs in $[1/5,9/20]\times[9/10,1]$ and $[3/10,1/2]\times[1/2,3/4]$ while the two $t$ values range over $[21/50,7/10]$ and $[21/50,13/25]$. Two-copy moment certificates also extend the exclusions near opposite azimuths at several other slope pairs. [Asymmetric box](first_moment/PROOF.md) · [Opposed-azimuth regions](moment/PROOF.md)
- If **any three slopes are at most $2/5$**, the fourth companion basis and both azimuths are unrestricted. A second three-word argument allows both slopes in one plane up to $9/20$ and one in the other up to $1/4$. Four rational marginal eliminations with 1,096 closed leaves also certify the stated slope–azimuth tradeoffs. [Structural exclusions and verifier](structure/PROOF.md)

## Replay

From the project directory, run `bash round25/verify_all.sh`. The combined replay checks the file digests and reconstructs all continuous support, marginal and cover tests with the Python standard library. The archive contains the Gaussian-integer matrices used for the proof. Semidefinite optimization was used for discovery. [Run all verifiers](verify_all.sh) · [File digests](SHA256SUMS)
