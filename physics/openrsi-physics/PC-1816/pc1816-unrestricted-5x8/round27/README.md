# Round 27 — Excluding the common perpendicular as a marginal eigenvector

**In the perpendicular type-3 profile, the common perpendicular $w$ cannot be an eigenvector of a winning Alice marginal.** Here two of Alice's first four qutrit bases contain $u$ and two contain $v$, with $u\perp v$. All four companion tilts and both azimuths are free. The exclusion applies to mixed or pure shared states, any finite fifth Alice POVM and any finite collection of Bob POVMs. It rules out $5\times8$ on this whole marginal family. [Theorem and exact verifier](block/PROOF.md)

Round 26 covered marginals proportional to $\operatorname{diag}(x,x,1)$. This round first removed the equal-population assumption, then allowed an arbitrary complex entry $G_{uv}$. Equivalently, the new theorem excludes every positive trace-one matrix of the form
$$
 \begin{pmatrix}
 g_u&c&0\\
 \bar c&g_v&0\\
 0&0&g_w
 \end{pmatrix}
$$
in the anchor frame. Normalized by $g_w>0$, the exact checker covers both independent populations and the entire interval $0\le |c|/\sqrt{g_ug_v}\le1$. Rank-deficient cases are included by the singular-state argument. [Previous axisymmetric segment](../round26/eight/PROOF.md) · [Full coherence cover](block/cells.json)

## What closes the case

For a fixed outcome of the fifth measurement, each of the two companion planes gives a disk of couplings that would contradict an excluding word. For viability, each disk must fit inside its plane's two allowed failure strips. Since the disk contains the origin in its closure, two equatorial pairs admit radius at most $3/4$. This constant is sharp. [Strip geometry and equality example](strip_radius/PROOF.md)

The two disk bounds must hold at the *same* fifth outcome. POVM completeness fixes the sums of the squared anchor amplitudes and forces the sum of their cross terms to vanish. Taking a weighted average over the fifth outcomes gives a contradiction even when the anchor populations differ and the marginal has coherence between them. The check combines these inequalities with trace tests that are uniform over companion azimuths. [Disk bounds](disks/PROOF.md) · [Trace identities and full proof](block/PROOF.md)

| Exact calculation | Coverage |
|---|---|
| Common perpendicular is an eigenvector | 1,785 closed population and coherence cells, with finest population side $1/1536$. |
| All diagonal marginals | An independent 1,472-cell proof using the two asymmetric disk inequalities and their exact feasibility criterion. [Diagonal proof](diagonal/PROOF.md) |
| $\lvert G_{uv}\rvert/\sqrt{g_ug_v}\ge1/5$, with $w$ an eigenvector | A 546-cell proof using summed trace tests alone. The azimuths that pass one trace test determine a witness for the next. [Large-coherence proof](large_coherence/PROOF.md) |

## Consequences and remaining scope

- For any possible counterexample with these repeated rays, $\sqrt{|G_{uw}|^2+|G_{vw}|^2}$ must exceed a uniform positive threshold in trace-one normalization. Compactness proves a gap across all four companion geometries and all finite fifth POVMs. Its numerical value remains open. [Separation in marginal space](block/PROOF.md)
- If reflection through the anchor plane preserves all five measurements' support rays up to relabelling, **every shared state is excluded**. Averaging the word decompositions over that reflection makes $w$ an eigenvector. The report includes a mixed-tilt example with a fifth basis that has no coordinate outcome. [Corollary and exact example](block/PROOF.md)
- For a general marginal, if anchor $u$ has the largest of the three coordinate populations, viability requires $|G_{uw}|>g_u/13$. The analogous result holds on exchanging the anchors. The single-plane calculation also gives a sharp threshold for its trace test and six further population-dependent coherence bounds. [Planar theorem and bounds](planar/PROOF.md)

A marginal can still couple $w$ to the anchor plane in a geometry outside the proved exclusions. The full perpendicular type-3 profile and the unrestricted $5\times8$ problem remain open.

## Replay

From the project directory run `bash round27/verify_all.sh`. The replay uses Python's standard library to check file digests, trace identities, rational interval bounds, coverage of closed cells and the reflection example. [Combined verifier](verify_all.sh) · [Digests](SHA256SUMS)
