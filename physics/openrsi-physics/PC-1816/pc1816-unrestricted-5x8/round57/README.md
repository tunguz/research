# Round 57 · Four inputs at maximal entanglement

**The minimum question product with maximally entangled qutrits and arbitrary finite POVMs is at least 25.** More precisely, four inputs on one side require at least twelve on the other. If every word of the four inputs can be blocked at all, these four measurements must be the four mutually unbiased bases after rank-one refinement and merging parallel terms. Twelve measurements suffice in this case.

The same exclusion holds for pure states with $\|3G-I\|_{\mathrm{op}}\le 1/8\,000\,000$ for the reduced state $G$. At a nonuniform marginal in that neighborhood even arbitrarily many inputs on the opposite side cannot block every word. The neighborhood is small. The advance is coverage of **all** four-input measurements at maximal entanglement, with no restriction on cross overlaps or outcome counts.

The [proof](four/PROOF.md) separates words containing an excludable triple from words requiring all four choices. It combines polynomial inequalities for each word with averages over independent draws. For large squared overlaps it fixes a pair attaining the maximum and averages only over the two remaining inputs. The [integer checker](four/verify.py) and [symbolic identity checks](four/identities.py) require only the Python standard library. Run `sh round57/verify_all.sh` from the project directory.

The earlier three-input theorem covers smaller counts. If both sides have at least five inputs, their product is at least 25. With arbitrary shared states the interval remains **16 to 45**. This result leaves the other states at 4×11 and both 5×8 and 6×7 open.
