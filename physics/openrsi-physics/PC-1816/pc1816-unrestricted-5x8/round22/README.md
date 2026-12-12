# Round 22 — Positivity at the perpendicular type-3 endpoint

**None of the 335 explicitly reconstructed spectra satisfies positivity at eight Bob settings.** At the geometry used for that test, three deterministic Alice words already have incompatible positivity requirements on the common marginal. This rules out every shared state, in every eigenbasis, for any finite number of Bob settings. The result persists throughout a closed projector neighbourhood of radius **$23/200$**. The corresponding radius at the original Round 21 Gaussian-integer reference is **$67/500$**. Each radius bounds the largest operator distance between matched Alice projectors after alignment and allows the repeated occurrences to separate. [Three-word certificates at both geometries](geometry/REFERENCE.md)

The profile has two perpendicular rays $u,v$. Each occurs in two Alice bases and the fifth basis is free. Let $w$ be perpendicular to both. Bob may use arbitrary finite POVMs, and the conditional-operator arguments include mixed shared states.

## What happened to the spectra

Round 21 bounded the compatible marginals by a finite union of spaces and showed that each generic marginal eigenbasis at generic geometry admits only finitely many candidate spectra. Their values depend on both the Alice rays and the chosen eigenbasis. The 335 in this round are distinct strictly positive, simple spectra reconstructed at one explicit complex rational geometry and frame from the relaxed eight-slot word-cover calculation. All pass their listed enclosing equations. None passes all the original support spans of its listed allocation. The separate positivity certificates apply to the entire spectrum simplex in this frame. [Candidate definitions, archive and verifier](spectra/PROOF.md)

For the entire tested eigenbasis simplex, the same word $(2,5,1,1,11)$ survives. Its small integer Hermitian certificate has trace pairing $-1$ with every diagonal trace-one marginal, while its compression to every selected perpendicular plane is positive. [Single-word verifier](spectra/word.py)

The positivity test also distinguishes individual from shared measurements. At the listed spectrum proportional to $(46723163,50928092,47785740)$, each of ten words admits an exact positive conditional decomposition. For every one of the 45 word pairs the conditional support spans all nine Hermitian dimensions, yet no positive decomposition can serve both words at one Bob setting. A larger set of twelve words is pairwise incompatible throughout the entire spectrum simplex in the specified eigenbasis. The three-word all-state proof uses a separate choice of words. [Positive decompositions and pair certificates](spectra/PROOF.md) · [All-state proof](geometry/REFERENCE.md)

## Generic complex configurations

Across the perpendicular-ray profile, eight settings impose at least **three independent real linear equations** on the common marginal at a generic Alice geometry. Its trace-one candidates lie in a finite union of affine spaces of dimension at most five. For each such geometry an open dense, full-measure set of eigenbases now excludes **every spectrum simultaneously**. This brings the perpendicular endpoint up to the generic bound already proved for the other 21 extra-incidence profiles. The proof repeatedly tightens the unrestricted allowance for a light setting and keeps the specialized support equations common to all eight settings. [Joint support proof](joint/PROOF.md)

| Maximum weight credited to a light setting | Candidate groups tested | Two-dimensional spaces still allowing a relaxed cover |
|---:|---:|---:|
| 13 | 25,979 | 1,077 |
| 12 | 1,077 | 9 |
| 11 | 9 | 0 |

## Positivity over continuous families

- **Arbitrary companion rotations and fifth basis.** Every geometry on the perpendicular profile excludes all marginals with $\lambda_{\max}(G)/\lambda_{\min}(G)\le27/25$, including the closed operator-norm ball $\|G-I/3\|\le1/78$. If $G$ is diagonal in $(u,v,w)$, viability requires $g_w>(10/9)\max(g_u,g_v)$. With arbitrary marginals, all states are excluded when a fifth-basis ray is within projector distance $1/10000$ of $w$ or $1/20000$ of either repeated ray. [Spectrum and coherence bounds](endpoint/PROOF.md) · [Fifth-basis sectors](endpoint/FIFTH.md)
- **Example with a free fifth basis.** Keep only the first four bases of the candidate-spectrum example and its specified marginal eigenbasis. Three Hermitian forms and a subdivision into 19 closed spectrum triangles exclude every spectrum for every choice of fifth basis and any number of finite Bob settings. The bound persists for a marginal within operator distance $1/5000-2\delta$ of that diagonal simplex when the first four bases move by projector distance $\delta$. [Free fifth basis and exact replay](endpoint/FREE.md)
- **Four independent phases.** Suppose each companion pair is unbiased to the two coordinate rays in its plane, and the fifth basis is unbiased to $(u,v,w)$. Word-positivity certificates cover all 18,496 cells for the four independent phases. They exclude every shared state throughout a closed projector neighbourhood of radius $1/200$. [Proof and integer checker](geometry/PHASES.md)

## Scope and replay

The full perpendicular profile remains open for exceptional combinations of Alice geometry and marginal eigenbasis outside these exclusions. The unrestricted sub-45 problem also remains open. The count of unresolved whole shared-ray types at maximal entanglement is unchanged, with three at $5\times8$ and 32 at $6\times7$. [Previous census](../round21/README.md)

From the project directory run `bash round22/verify_all.sh`. The replay checks the [file digests](SHA256SUMS), reconstructs the candidate and reference geometries, and checks the joint ranks, positive decompositions, word separators, perturbation bounds and interval partitions. It uses the Python standard library and a C++17 compiler. [Combined replay](verify_all.sh)
