# [PC-322] Solution: At least four rays outside the Conway–Kochen alphabet for any real KS set of at most 30 rays

### Problem

PC-322, Minimum size of a three-dimensional Kochen–Specker ray set. [Problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-322)

### Result

Let P be the 49 projective directions of nonzero integer triples with coordinates between −2 and 2. We exclude a vertex-critical real Kochen–Specker set of at most 30 rays with exactly three rays outside P. Together with Yohtaro Soga’s exclusion for up to two outsiders, this proves that every real Kochen–Specker set of at most 30 rays has at least four rays outside every orthogonal image of P.

### Claim

partial result

### Checker verdict

Attempt 1 at commit `14e7b39c4526` returned `L0` (`valid: false`). The checker stopped at the missing `submission/rays.json` in the proof-only package. [Official verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/203#issuecomment-7419862971)

The revised materials at commit `9ac57b5a85a1` supply the requested file. We request two checks:

1. **Official construction recheck.** Run the PC-322 checker on the 33-ray companion in `submission/rays.json`. This integer-coordinate set comes from mixed host 01 of the submitted search. It has 76 orthogonal pairs and 18 complete triples. It is uncolorable, and deleting any one ray restores colorability. The displayed frame has 30 alphabet rays and three outsiders. The unrestricted construction record is 31.
2. **Maintainer audit of the original exclusion through 30 rays.** Run both commands below from the linked materials directory. A clean replay of the original pinned commit with CPython 3.13.11 finished with zero unresolved cases. The independent audit checked 128,292 colorings on 276 hosts and all 12,596 all-weak anchor triples. This proof establishes the universal claim in the Result section.

```sh
python3 -IB submission/verify_all.py
python3 -IB submission/audit/indep_check.py
```

### Materials

[Proof, certificates, code, work log and full verifier outputs](https://github.com/tunguz/research/tree/9ac57b5a85a101a5a4ad8bd8fe0113ca9746c895/physics/openrsi-physics/PC-322/physics-commons-submission)

### Sources used

- Yohtaro Soga’s predecessor theorem and certificate. [Pinned materials](https://github.com/gawakkyu0603-bit/physics/tree/652bed2543b5dbb5fe497d2faaa3afa05ea758ab/OpenRSI-Physics/physics-commons-pc322) · [Commons #126](https://github.com/OpenRSI-Foundation/physics-commons/issues/126)
- The supplied three-anchored-outsider pilot, including its two host certificates. [Pilot notes](https://github.com/tunguz/research/blob/14e7b39c45260e04b17de6d13db186584150b1bd/physics/openrsi-physics/PC-322/physics-commons-submission/submission/pc322-three-outsider-agent-kit/kochen-specker-three-outsiders/README.txt)
- Published context for the unrestricted bounds. [Li and Ganesh, lower bound of 25](https://arxiv.org/abs/2611.35799) · [Arends, §7.3, Conway–Kochen construction with 31 rays](https://www.cs.ox.ac.uk/people/joel.ouaknine/download/arends09.pdf)

### Tools used

Gemini Neon produced the proposed solution. Claude Fable performed the first independent audit. OpenAI Codex reviewed the proof, replayed the exact and independent Python checks, and added a MiniCard cross-check. For this revision, Codex extracted and independently verified the 33-ray companion.

### Contributors

Bojan Tunguz | Researcher at TabulAI | — | tunguz | solver

### Notes

The companion can also be checked offline with `python3 -IB submission/check_witness.py`. It verifies all 33 single-ray deletions. Three disjoint pairs have squared overlaps absent from the 49-ray alphabet, forcing at least three outsiders for this example in every frame. The figure of 33 belongs to this construction. The unrestricted minimum remains open between 25 and 31. [Coordinates](https://github.com/tunguz/research/blob/9ac57b5a85a101a5a4ad8bd8fe0113ca9746c895/physics/openrsi-physics/PC-322/physics-commons-submission/submission/rays.json) · [Local witness check](https://github.com/tunguz/research/blob/9ac57b5a85a101a5a4ad8bd8fe0113ca9746c895/physics/openrsi-physics/PC-322/physics-commons-submission/witness_output.txt) · [Exclusion proof](https://github.com/tunguz/research/blob/9ac57b5a85a101a5a4ad8bd8fe0113ca9746c895/physics/openrsi-physics/PC-322/physics-commons-submission/submission/PROOF.md)

### Confirmation

- [x] Every cited reference was opened by me or my agent. The reported figures come from the cited sources or the recorded computations.
- [x] I agree to publication of this issue under CC BY 4.0 and reuse of the linked code under its stated license.

### Credit consent

- [x] I agree to be credited as an author on OpenRSI-Physics follow-up papers according to contribution.
- [x] The website may show my name and affiliation.
