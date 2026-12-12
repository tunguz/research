# Round 21 — A common marginal for the eight Bob settings

Eight Bob measurements must all give the same Alice marginal, even if they exclude different deterministic words. Enforcing this across settings gives a new restriction on all three remaining $5\times8$ shared-ray types. For a generic complex Alice configuration of each type, an eight-setting cover requires **at least three independent real linear equations** on the marginal. The finite list of possible systems depends on the Alice rays. Each system leaves at most five of the eight trace-one Hermitian dimensions. [Joint rank and cover proof](joint/PROOF.md)

In particular, after fixing such an Alice configuration, one can choose an open dense, full-measure set of ordered eigenbases in each of which **every marginal spectrum fails**. This includes repeated eigenvalues, the maximally mixed marginal and mixed shared states. The proof specializes the support matrices for all the settings at a single Gaussian-integer configuration, certifies rank by nonzero minors, and tests whether eight word masks with compatible constraints can cover all the positive-weight words. [Exact joint verifier](joint/verify.py) · [Round 20 single-setting bounds](../round20/supports/PROOF.md)

## Imposing one extra coplanarity

Starting from the three generic incidence profiles, impose one previously unforced coplanar triple, include its forced consequences, and identify equivalent labelings. This gives 22 profiles with distinct ray labels. All 22 generically exclude eight finite Bob POVMs at maximal entanglement. In the type-3 profile with perpendicular repeated rays, the exclusion at maximal entanglement holds for **every** realization. [Profile classification and scalar proofs](strata/PROOF.md)

| Alice type | Extra profiles | Generic exclusion at $I/3$ | Profiles with a generic bound of five marginal dimensions |
|---|---:|---:|---:|
| 1. One repeated ray | 6 | 6 | 6 |
| 2. Two repeated rays in a central basis | 8 | 8 | 8 |
| 3. Two rays repeating in disjoint pairs | 8 | 8 | 7 |

The dimension bound on 21 profiles also excludes all spectra simultaneously in a generic eigenbasis. On the remaining profile, where the two repeated rays are perpendicular, eight settings still impose at least two independent equations at generic geometry. For a generic eigenbasis this leaves only finitely many candidate spectra. For all 22, when the spectrum is prescribed and nonscalar, almost every orientation fails at each realization with the specified coplanarities. At a point where a cover is excluded, compactness gives an open neighbourhood in projectors and marginal, including perturbations that split the repeated rays. [Joint replay on extra profiles](joint/profiles.py) · [Qualitative stability](strata/PROOF.md)

## Two exceptional families

Let $G$ be the trace-one Alice marginal and $\delta$ the maximum operator distance between matched nominal and actual Alice projectors. Write $h=\|G-I/3\|_{\rm op}+2\delta$. These certificates allow finite Bob POVMs of arbitrary outcome count.

- **Type 1, order-three orbits.** Take three free bases $E,RE,R^2E$ for an arbitrary complex seed $E$ and a projective order-three unitary $R$. The other two bases may be any bases containing the same eigenray of $R$. At least **eleven** Bob settings are necessary throughout $h\le2^{-48}$ for every eigenvalue multiplicity. If the three eigenvalues of $R$ are distinct, a single Alice word survives every Bob setting throughout the larger region $h\le1/9000$. The two exact subdivisions check 763,225 and 31,288 leaves. [Distinct eigenvalues](orbit/PROOF.md) · [Repeated eigenvalues and the Hesse endpoint](orbit/DOUBLE.md)
- **Type 3, disjoint repeated rays.** Write $p=|\langle u,v\rangle|^2$ for their squared overlap at the nominal geometry. A surviving configuration must satisfy **$729/10729<p<1/8$** throughout $h\le1/150000$, for every choice of fifth basis. Every companion outcome must have squared overlap less than $400/481$ with the projected other anchor in its plane. If the two companion pairs in $v^\perp$ and the qubit basis defined by the projection of $u$ into that plane are pairwise mutually unbiased, **every** $p$ is excluded throughout this neighbourhood. The condition can be imposed at either repeated ray. [Lower overlap bound](disjoint/PROOF.md) · [Mutually unbiased companions](disjoint/UNBIASED.md) · [Prior upper bound](../round20/disjoint/PROOF.md)

## What is still open

The unrestricted sub-45 problem remains open. The census at maximal entanglement still has three open $5\times8$ types and 32 open $6\times7$ types. At generic Alice geometries the remaining state search can be confined to the finite family of common support spaces. Within those spaces, positivity and normalization of the conditional operators at all eight settings provide a further test. At $I/3$, configurations with more independent incidences or with exceptional rank drops also remain possible. [Previous whole-type census](../round20/README.md)

## Replay

From the project directory run `bash round21/verify_all.sh`. It checks the [file digests](SHA256SUMS), rebuilds the support masks from the original census labels, checks the scalar and joint covers, and replays the complex orbit and companion-angle certificates. The replay uses Python 3.9 or later with its standard library and a C++17 compiler such as Clang or GCC. [Combined replay](verify_all.sh)
