# PC-1816 · Nine Bob settings are necessary and sufficient

With Cabello’s five Alice measurements and the maximally entangled qutrit pair fixed, a perfect quantum game with no perfect classical strategy needs at least **nine Bob settings**, even allowing arbitrary finite POVMs. Cabello’s nine bases attain the bound.

Run `python3 replay.py` here using Python 3.9 or later. All proof checks use the standard library and run offline.

- [Research prompt](RESEARCH-PROMPT.txt) gives the exact coordinates, an independent audit plan, a protocol for testing counterexamples, and a separate route for varying the shared state.
- [General-POVM proof](dual/PROOF.txt) explains the 72 private classical responses, the reduction of continuous measurement directions to 69 lines and 15 whole planes, and the exact separation certificates.
- [Original projective proof](projective/README.md) establishes nine settings for all projective Bob measurements and provides the nine-setting witness.
- [Replay guide](REPLAY.txt) gives commands, expected counts, controls and certificate regeneration.
- [Constructive experiments](primal/PRIMAL.txt) and the [candidate checker](tools/check_effects.py) test proposed measurements.
- [Source notes](evidence/AUDIT-AND-SOURCES.txt) and the [optional official replay](evidence/OFFICIAL-REPLAY.txt) document provenance and construction-checker access.
