# PC-1816 research archive

**The unrestricted problem is open.** The minimum product of input counts for a perfect nonclassical two-qutrit game is now between **25 and 45** in this work. Cabello’s fixed five Alice measurements require nine Bob inputs. The five-input problem with both parties free remains open.

[Round 66](pc1816-unrestricted-5x8/round66/README.md) proves that four inputs on either side require at least twelve on the other for arbitrary states and finite POVMs. This closes every four-input case below 45. To establish 45 it remains to exclude unrestricted **5×8 and 6×7**. See the [equality argument](pc1816-unrestricted-5x8/round66/moments/PROOF.md) and [replay instructions](pc1816-unrestricted-5x8/round66/README.md#checks-and-scope).

[Round 67](pc1816-unrestricted-5x8/round67/README.md) constrains the remaining cases. Reduced-state purity must be below **0.4551 at 5×8** and **0.4731 at 6×7**, regardless of the number of outcomes. At maximal entanglement both sides also need at least six independent projectors in every rank-one refinement.

[Round 68 and progress report](pc1816-unrestricted-5x8/round68/README.md) proves that a 5×8 example needs at least ten distinct rays on the five-input side and nine on the other. At 6×7 both sides need at least nine. A ray repeated on all but two inputs has marginal population at most one fifth. The unrestricted interval remains unchanged.

Read the [three-page assessment of Rounds 51–60](PC-1816-Research-Assessment-Rounds-51-60.docx) or the [detailed assessment with proof links](pc1816-unrestricted-5x8/review/progress60/README.md). The [consolidated results](pc1816-unrestricted-5x8/RESULTS.md) include earlier searches, exact proofs and their scope.

| Model | Lower bound | Evidence |
|---|---:|---|
| Arbitrary states and finite POVMs | 25 | [All-state four-input rigidity](pc1816-unrestricted-5x8/round66/README.md) |
| Any state, both players projective | 25 | [Four inputs against three answers](pc1816-unrestricted-5x8/round53/README.md) |
| Maximal entanglement, arbitrary finite POVMs | 25 | [Four-input rigidity](pc1816-unrestricted-5x8/round57/README.md) |
| Maximal entanglement, both players projective | 36 | [Five inputs against seven](pc1816-unrestricted-5x8/round56/README.md) |

The [unfinished projective 5×8 search](pc1816-unrestricted-5x8/review/progress60/unfinished/README.md) preserves the completed records and restart list. The lower bounds above do not rely on those unfinished calculations.

## Restoring the two large proofs

After cloning, run this from the PC-1816 directory before checking the Round 5 and Round 6 projective proof manifests.

```sh
python3 -B restore_proofs.py
```

Two proofs exceed GitHub’s individual file size limit. The script joins their tracked parts into the original paths under `round5/proj13/proofs` and `round6/proj13/proofs`. It checks each SHA-256 against the original manifest and leaves existing files untouched. Allow about 350 MB of additional disk space. All other round archives can be read directly.

## Replaying selected results

Use Python 3.9 or later with assertions enabled. From this directory, run the following commands to check the two fixed-measurement results and the four-input theorem.

```sh
(cd pc1816-agent-kit && python3 -B replay.py)
(cd pc1816-variable-state && python3 -B replay.py)
(cd pc1816-unrestricted-5x8 && sh round66/verify_all.sh)
```

See the individual round reports for other dependencies and longer enumerations. Integer replays check the computational steps. The analytic reductions require separate mathematical review.
