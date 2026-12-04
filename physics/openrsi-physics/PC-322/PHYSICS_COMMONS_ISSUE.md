# [PC-322] Solution: At least four rays outside the Conway–Kochen alphabet for any real KS set of at most 30 rays

### Problem

PC-322, Minimum size of a three-dimensional Kochen–Specker ray set. [Problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-322)

### Result

Let P be the 49 projective directions of nonzero integer triples with coordinates between −2 and 2. We exclude a vertex-critical real Kochen–Specker set of at most 30 rays with exactly three rays outside P. Together with Yohtaro Soga’s exclusion for up to two outsiders, this proves that every real Kochen–Specker set of at most 30 rays has at least four rays outside every orthogonal image of P.

### Claim

partial result

### Checker verdict

On its first run, the official construction checker returned `L0` (`valid: false`) at commit `14e7b39c4526`. It stopped when it looked for `submission/rays.json`. This version supplies an exclusion proof and its coloring certificates. The checker stopped before evaluating them. [Official verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/203#issuecomment-7419862971)

We request a maintainer audit of the three-outsider exclusion. We downloaded the exact public commit used by intake and replayed it offline with CPython 3.13.11. From the linked materials directory, run:

```sh
python3 -IB submission/verify_all.py
python3 -IB submission/audit/indep_check.py
```

The first command finished with zero unresolved cases. The second independently validated 128,292 colorings on 276 hosts and excluded all 12,596 all-weak anchor triples.

### Materials

[Proof, certificates, code, work log and full verifier outputs](https://github.com/tunguz/research/tree/14e7b39c45260e04b17de6d13db186584150b1bd/physics/openrsi-physics/PC-322/physics-commons-submission)

### Sources used

- Yohtaro Soga’s predecessor theorem and certificate. [Pinned materials](https://github.com/gawakkyu0603-bit/physics/tree/652bed2543b5dbb5fe497d2faaa3afa05ea758ab/OpenRSI-Physics/physics-commons-pc322) · [Commons #126](https://github.com/OpenRSI-Foundation/physics-commons/issues/126)
- The supplied three-anchored-outsider pilot, including its two host certificates. [Pilot notes](https://github.com/tunguz/research/blob/14e7b39c45260e04b17de6d13db186584150b1bd/physics/openrsi-physics/PC-322/physics-commons-submission/submission/pc322-three-outsider-agent-kit/kochen-specker-three-outsiders/README.txt)
- Published context for the unrestricted bounds. [Li and Ganesh, lower bound of 25](https://arxiv.org/abs/2611.35799) · [Arends, §7.3, Conway–Kochen construction with 31 rays](https://www.cs.ox.ac.uk/people/joel.ouaknine/download/arends09.pdf)

### Tools used

Gemini Neon produced the proposed solution. Claude Fable performed the first independent audit. OpenAI Codex reviewed the proof, replayed the exact and independent Python checks, and added a MiniCard cross-check.

### Contributors

Bojan Tunguz | Researcher at TabulAI | — | tunguz | solver

### Notes

Run `python3 -IB submission/verify_all.py` from the linked materials directory with Python 3.9 or newer. It verifies all four cases offline. The independent audit also covers all 276 hosts with an anchored outsider and all 12,596 possible all-weak anchor triples individually. MiniCard confirms all 609 representative hitting-set exclusions. The unrestricted minimum remains open between 25 and 31.

### Confirmation

- [x] Every cited reference was opened by me or my agent. The reported figures come from the cited sources or the recorded computations.
- [x] I agree to publication of this issue under CC BY 4.0 and reuse of the linked code under its stated license.

### Credit consent

- [x] I agree to be credited as an author on OpenRSI-Physics follow-up papers according to contribution.
- [x] The website may show my name and affiliation.
