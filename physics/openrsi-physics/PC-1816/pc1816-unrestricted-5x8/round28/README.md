# Round 28 — Spectral bounds and rank-two fifth measurements

**Every viable Alice marginal in the perpendicular type-3 profile must have all its eigenvalues strictly between $1/20$ and $59/100$. Every fifth POVM consisting of weighted rank-two projectors is excluded at all shared states.**

Two of Alice’s first four qutrit bases share $u$ and the other two share $v$, with $u\perp v$. Write $w$ for their common perpendicular. The spectral bounds hold for all four companion bases, any finite fifth POVM, arbitrary finite Bob POVMs, and mixed or pure shared states. Both numbers refer to the trace-one Alice marginal. The previous general five-projective-setting bounds were $2/327$ and $2/3$. [Lower bound](anchor/SPECTRUM.md) · [Upper bound](ceiling/PROOF.md) · [Earlier bounds](../round22/endpoint/FIFTH.md)

## Following the marginal eigenvectors

Round 27 excludes the case where $w$ is a marginal eigenvector. If a repeated ray $v$ is the eigenvector instead, $G$ can still couple $u$ to $w$. The new tests restrict this coupling and the spectrum independently of its phase.

| Hypothesis | Necessary condition for a winning strategy |
|---|---|
| $v$ is a marginal eigenvector | $0<\lvert G_{uw}\rvert^2/(G_{uu}G_{ww})<101/1000$. The lower endpoint follows from Round 27. [Coherence bound](anchor/PROOF.md) |
| $v$ carries the middle eigenvalue | $\lambda_{\max}>(6/5)\lambda_{\mathrm{mid}}$. Eight certified regions give further exclusions. [Spectral envelope](disks/ANCHOR.md) |
| The two largest eigenvalues coincide, in any eigenbasis | $5/4<\lambda_{\max}/\lambda_{\min}<7/2$. Seven regions also extend these exclusions to simple spectra. [Double-largest branch](structure/SPECTRUM.md) |
| The two smaller eigenvalues are close, in any eigenbasis | Eight regions are excluded in the two ordered eigenvalue ratios. For example, $\lambda_{\max}/\lambda_{\min}\ge4$ and $\lambda_{\mathrm{mid}}/\lambda_{\min}\le71/50$ suffice together. [Spectral regions](disks/PROOF.md) |

The bounds on the smallest and largest eigenvalues use 79 and 1,975 closed cells respectively. The upper-bound witness uses the two complex entries coupling the anchors to $w$. In each old basis its Schur complement has nonnegative trace, so one companion can always be selected. This reduces the upper-bound calculation to two real coordinates, the population of $w$ and the larger eigenvalue of the anchor block. [Witness and two-coordinate cover](ceiling/PROOF.md)

## All-state exclusions from the fifth measurement

A rank-two fifth effect has a one-dimensional kernel, say $n$. In any word selecting that effect, the associated positive conditional summand has range in the line through $n$. Testing both signs and every phase of a Hermitian form supported on a coordinate pair forces $G_{ij}$ to be a nonnegative real multiple of $n_i\overline{n_j}$. For a fifth POVM of weighted plane projectors, completeness makes the weighted sum of the kernel projectors a scalar identity. Its off-diagonal entries vanish. The phase constraints therefore force every $G_{ij}$ off the diagonal to vanish, and the Round 27 theorem excludes that marginal. The same proof applies to a subset of rank-two effects whose kernels form a positively weighted tight frame. [Proof and four-outcome example](disks/KERNELS.md) · [Round 27 theorem](../round27/block/PROOF.md)

A second exclusion applies if **the support of any fifth effect contains a ray within projector distance $1/140$ of either repeated ray**. The other effects and all four companion bases are free. This includes a marked direction of arbitrarily small weight. At the common perpendicular $w$ there is also a uniform excluded neighbourhood for a marked direction, with its radius undetermined. [Explicit repeated-ray radius](ceiling/MARKED.md) · [Common-perpendicular sector](disks/PROOF.md)

## What remains

The full repeated-eigenray case and the unrestricted $5\times8$ problem remain open. There is a specific limit to pursuing them by incidence alone. On the thirteen-ray projective chart with only the prescribed coplanarities, the test using the nonzero entries of one repeated eigenray’s row admits a four-mask cover. Even imposing the corresponding avoidance test for all 91 unordered label pairs admits a five-mask cover. Both minima are exact for their respective relaxations. The five masks do not give five physical Bob measurements with a common positive marginal. [Constructions and cover lower bounds](structure/PROOF.md)

From the project directory run `bash round28/verify_all.sh`. The replay checks the digests, matrix identities, closed rational covers, fifth-measurement example and incidence counts with standard-library Python. [Combined verifier](verify_all.sh) · [Digests](SHA256SUMS)
