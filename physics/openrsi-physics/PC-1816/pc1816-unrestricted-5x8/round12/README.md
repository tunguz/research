# Round 12 · Cabello’s neighbourhood, shared rays and registry corrections

10 December 2026. With Alice’s five projective measurements sufficiently close to Cabello’s, eight Bob settings fail for **every shared two-qutrit state**. A second argument excludes eleven more shared-ray types at **maximal entanglement**. The unrestricted five-by-eight problem and the global minimum question product remain open. Cabello’s $5\times9=45$ gives the best known complex construction. [Consolidated results](../RESULTS.md)

## Cabello’s five bases

| Configuration | E57 bases | Distinct rays | Certified conclusion |
|---|---|---:|---|
| Cabello | `[0,10,13,18,21]` | 15 | At least nine Bob settings throughout the closed projector ball of radius $1/4000$. At the centre nine suffice at $\Phi_3$. |
| Hesse quadruple plus basis 1 (Hesse+B1) | `[0,1,10,12,14]` | 14 | The only viable marginal at the centre is $I_3/3$. The round-eleven all-state lower bound of nine holds within aligned unit-vector distance $33/5000$. |

The Cabello distance is the largest operator-norm difference between corresponding rank-one projectors after a common unitary alignment and relabelling. Alice uses five orthonormal qutrit bases. Bob may use any finite complex POVMs with effects of any rank. The shared state may be mixed or rank deficient. A surviving deterministic response rules out a perfect quantum game with no perfect classical strategy.

The verifier rebuilds the signed Fourier bases and matches their labelled projectors to the public control. Each of the nine reference Bob settings excludes 50 words. Together they cover all 243, and each has eight private words. Under a perturbation, exact cuts show that in a putative cover a Bob setting could exclude at most eight of these 72 private words. The calculation checks 1,026,802 intersections and bounds the perturbation error by $833/2000<1/2$. Five negative controls exercise the centre, ordered masks, cut, radius and separator margin. [Proof and replay](cabello_neighbourhood/PROOF.md) · [Hesse+B1 proof](../round11/family_allstate/REPORT.md)

## Eleven additional shared-ray exclusions

At $\Phi_3$, the incidence patterns below force a word that survives every finite Bob measurement, with arbitrary effect ranks. Alice’s effects are rank-one projectors forming orthonormal bases. Two rays meeting every basis, or three rays satisfying the common-plane condition, supply the word. The result covers every complex qutrit realization of a listed Alice type. The skeleton counts refer to projective Bob completions in the round-eleven census. [Plane argument, type IDs and replay](shared_ray_exclusions/PROOF.md)

| Shape | Previously excluded types | Additional types | Additional projective skeletons | Shared types remaining |
|---|---:|---:|---:|---:|
| $5\times8$ | 3 | 4 | 999,890 | 12 |
| $6\times7$ | 3 | 7 | 1,803,252 | 39 |
| Total | 6 | 11 | 2,803,142 | 51 |

The verifier reconstructs the bases in each row of the pinned census, finds and validates the incidence witnesses, and reconciles the projective multiplicities. Its controls check an orthogonal pair, a ray outside the required plane, an incomplete transversal, an uncovered basis and a valid relabelling. The other 51 shared types and configurations outside these state and measurement assumptions remain open under this argument.

## Audit of the 35 registry entries

The audit traces each statement to its inputs, proof or certificate, and supported quantifiers. It records 18 verified entries, nine qualified entries and eight corrections, including corrections to replay commands. Each record gives the claim, checks, evidence paths and any amendment. [Universal bounds, rigidity and projective results](registry_audit/universal_rigidity_projective.json) · [Games, families and state deviation](registry_audit/games_families_deviation.json) · [Library results](registry_audit/libraries.json) · [Source replay commands](registry_audit/replays.json)

- **Valentiner four-basis census (THM-R04).** All 64 four-basis orbits in the 45-ray set have empty viable set. In the separate 120-ray set, 183 of 184 orbits are empty and the remaining orbit contains ten Hesse quadruples. Mixed quadruples lie outside the two censuses. [Four-basis theorem](../round9/exceptional/REPORT.md)
- **Eight of Cabello’s nine (THM-L07).** The lower bound is seven Bob settings over all states. At $I_3/3$ the fractional optimum is seven and the integer optimum is nine. The Peres `p7+1` optimum of seven also uses $I_3/3$. [Exact bounds](../round9/sum14/REPORT.md)
- **Valentiner tails (THM-L08).** The 33 tail certificates exclude four Bob settings at $I_3/3$. Adding settings to the Hesse quadruple can enlarge its viable marginal set. Of the separate 142 standout certificates, 128 prove all-state emptiness and 14 supply cliques at $I_3/3$. The all-state upgrades for the tails and point-only cliques remain open. [Certificates and corrected scopes](../round10/val_tails/REPORT.md)

Earlier result pages and registry statements have been amended in place. The historical compressed proof payloads retain their original file and field names. The verifier binds those names to the corrected coordinates. The change inventory gives the before-and-after hashes, and the reverse patch restores the previous revision. [Amendments](amendments.json) · [Previous revision patch](previous-revision.patch.gz)

## Replay

From `pc1816-unrestricted-5x8` run the following with Bash and Python 3.9 or later.

```sh
bash round12/verify_all.sh
```

The command checks the round-twelve SHA-256 manifest, binds the audited theorem statements and their 141 proof-file references, and runs both standalone verifiers with their controls. It also constructs the Real-5 fractional cover of weight $21/2$ used in THM-G05. Each proof directory contains its own verifier and required inputs and can be copied and replayed independently. The registry check uses the surrounding repository for its evidence paths. [Cabello verifier](cabello_neighbourhood/verify.py) · [Shared-ray verifier](shared_ray_exclusions/verify_shared_ray_exclusions.py) · [Audit verifier](registry_audit/verify.py)

To rerun the underlying archived proofs for one entry, use `python3 -B round12/registry_audit/verify.py --replay-entry THM-R04` from the same directory. `--replay-sources` runs every distinct source command listed in the audit.

On 10 December 2026 all 41 source replay commands passed. The unified round-eleven replay also passed all 14 stages on the amended checkout, including the final 1,008 checksums. Both new proof directories replayed under stock Python 3.9.6.
