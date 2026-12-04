# Three outsiders in a three-dimensional Kochen–Specker set

Let P be the 49 directions represented by nonzero integer triples with all coordinates between −2 and 2. Every real Kochen–Specker set of at most 30 rays must contain at least four rays outside P in every orthogonal frame. This is a partial result for [Physics Commons PC-322](https://openrsi.foundation/openrsi-physics/#commons/p/PC-322). The unrestricted minimum remains open between 25 and 31. [Li and Ganesh](https://arxiv.org/abs/2611.35799) · [Arends, §7.3](https://www.cs.ox.ac.uk/people/joel.ouaknine/download/arends09.pdf)

## Reproduce the proof

From this materials directory (`physics/openrsi-physics/PC-322/physics-commons-submission` in the research repository), run the following command with Python 3.9 or newer. The replay uses the standard library and works offline.

```sh
python3 -IB submission/verify_all.py
```

The verifier reconstructs orthogonality by exact arithmetic, validates each certificate coloring and exhausts the cardinality-constrained hitting sets. For three weakly anchored outsiders, it checks a necessary coloring condition for all 596 symmetry classes of possible anchor triples. That check covers irrational directions as well. The four-case argument and certificate hashes are in the [proof](submission/PROOF.md). The [replay output](check_output.txt) records the results for each case.

A second implementation enumerates all 276 hosts with an anchored outsider, checks the transported colorings on each, and checks all 12,596 possible all-weak anchor triples individually. It needs Python 3.10 or newer and the standard library. [Independent replay output](independent_output.txt)

```sh
python3 -IB submission/audit/indep_check.py
```

An optional third check uses MiniCard's native cardinality constraints for the 609 representative hitting-set instances. In a Python environment with `python-sat==1.9.dev25`, run the command below. [MiniCard output](minicard_output.txt)

```sh
python3 -IB submission/audit/pc322_recheck_sat.py submission
```

## What to review

The exclusion concerns a vertex-critical set with **exactly three** exterior rays. It completes the weakly anchored cases using the two fully anchored hosts from the supplied pilot. An inclusion-minimal uncolorable subset and Soga’s exclusion for zero through two outsiders give the result for all sets of at most 30 rays, in every orthogonal frame. We request a maintainer audit of this universal claim using the two proof replays above.

## 33-ray companion for the official construction checker

The official PC-322 program reads an explicit ray set from `submission/rays.json`. Its first run stopped because the original proof-only submission omitted that file. This revision supplies an integer-coordinate example from mixed host 01 of the original search. In the displayed frame it has 30 alphabet rays and three outsiders. All 33 rays are indispensable. The known unrestricted construction record is 31. [Coordinates](submission/rays.json) · [Source host](submission/certificates/case2-host-01.json) · [First official verdict](https://github.com/OpenRSI-Foundation/physics-commons/issues/203#issuecomment-7419862971)

To check the companion locally, run:

```sh
python3 -IB submission/check_witness.py
```

The program reconstructs 76 orthogonal pairs and 18 complete triples, proves uncolorability, and finds a coloring after each single-ray deletion. It also verifies that three is the minimum possible number of outsiders for this example over all orthogonal frames. Three disjoint pairs have squared normalized overlaps of 1/14, 49/50, and 2/35. None occurs between two distinct alphabet rays, so every frame leaves at least one ray of each pair outside. The displayed coordinates attain three. [Local verification output](witness_output.txt)

## Sources and attribution

- Yohtaro Soga proved the predecessor exclusion for up to two outsiders. The `pair-30.json` file is an unchanged copy of his certificate at revision `652bed2543b5dbb5fe497d2faaa3afa05ea758ab`. The Case 3 library transports its alphabet colorings, and the Case 2 generator uses its omitted-ray sets and computes fresh colorings. [Pinned proof and certificate](https://github.com/gawakkyu0603-bit/physics/tree/652bed2543b5dbb5fe497d2faaa3afa05ea758ab/OpenRSI-Physics/physics-commons-pc322) · [Earlier Commons submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/126)
- The two fully anchored host certificates and their verifier and generator came from the local three-outsider pilot. Its dated notes record the scope of that earlier result. [Pilot notes](submission/pc322-three-outsider-agent-kit/kochen-specker-three-outsiders/README.txt)
- Gemini Neon produced the proposed solution, Claude Fable performed the first independent audit, and OpenAI Codex reviewed the argument, replayed the certificates and added the MiniCard cross-check. The [verification log](log.md) records what was rerun for this submission.

New text and certificate data use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). New Python code uses [Apache-2.0](LICENSE-APACHE-2.0.txt). Soga’s certificate retains its original CC BY 4.0 attribution.
