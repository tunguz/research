# Round 59 · A necessary incidence for 5×8

For **projective measurements at maximal entanglement**, a 5×8 obstruction needs a Bob axis $p$ equal to an Alice ray and perpendicular to a ray $q$ in another Alice basis. In fact every subcollection of Bob settings still blocking all words must have such an axis. The repeated-ray theorem from [Round 58](../round58/README.md) ensures that the two Alice bases are disjoint. Alice and Bob rays here are compared in the common space obtained using the shared state.

This excludes all pairs of strategies with no such incidence. It includes arbitrary choices of the five Alice bases with no zero overlap between different bases, and allows any extra Alice perpendicularities that involve no shared axis. It gives no new lower bound on the overall minimum. In particular it leaves the strategies with such an incidence open.

The [proof](cross/PROOF.md) uses a finite cover search and an additional linear test on squared overlaps. It is important to apply the second test. **58 terminal covers** pass the earlier tests, with **38 different lists** after sorting the measurements. Every one has a strict integer contradiction.

Run `sh round59/verify_all.sh` from the project directory for the C++17 search and exact Python check. Set `WORKERS` to choose the number of threads. No optimizer is needed. For the shorter check of the 38 contradictions alone, run `python3 -B round59/cross/verify.py round59/cross/covers.txt`. This shorter check does not verify completeness.
