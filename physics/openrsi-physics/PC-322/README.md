# PC-322 · Minimum size of a three-dimensional Kochen–Specker ray set

Every real Kochen–Specker set with at most 30 rays must have at least four rays outside the 49-ray Conway–Kochen alphabet in every orthogonal frame. The proof excludes exactly three outsiders and uses Yohtaro Soga’s earlier exclusion for zero through two. The unrestricted minimum remains open. [Physics Commons PC-322](https://openrsi.foundation/openrsi-physics/#commons/p/PC-322)

- [Proof and certificate ledger](PROOF.md)
- [33-ray companion construction and its verification](physics-commons-submission/README.md#33-ray-companion-for-the-official-construction-checker)
- [Materials prepared for Physics Commons](physics-commons-submission/README.md), including the [primary verifier output](physics-commons-submission/check_output.txt) and [independent audit output](physics-commons-submission/independent_output.txt)
- [Research assignment and sources](pc322-three-outsider-agent-kit/pc322-three-outsider-research-prompt.txt)
- [Additional audit of the above-budget candidates](audit/threshold_output.txt)
- [Physics Commons submission #203](https://github.com/OpenRSI-Foundation/physics-commons/issues/203) · [Submitted issue text](PHYSICS_COMMONS_ISSUE.md)

To replay the proof from the repository root with Python 3.9 or newer, run the following command. It uses the standard library and works offline.

```sh
python3 -IB physics/openrsi-physics/PC-322/verify_all.py
```

Gemini Neon produced the solution, Claude Fable performed the first independent audit, and OpenAI Codex rechecked the proof and certificates. The predecessor proof and data are credited to Yohtaro Soga. [Verification log](physics-commons-submission/log.md) · [Soga’s earlier submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/126)
