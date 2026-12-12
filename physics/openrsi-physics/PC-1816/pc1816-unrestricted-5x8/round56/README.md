# Round 56 · Five projective inputs against seven

**For two maximally entangled qutrits with projective measurements, the minimum question product is at least 36.** The [exact exclusion of 5×7](seven/PROOF.md) checks all 7,042 five-input Alice diagrams, allowing arbitrary complex bases and repeated directions. Of 135,366 completed cover tests, none passes the geometric conditions. The positive control retains the nine bases of Cabello's game.

The [four-input exclusion](../round53/README.md) applies to either side. With five inputs on the smaller side, at least eight are needed opposite. With six or more on both sides the product is at least 36. In particular, 6×6 is now the smallest open shape in this model. Excluding 5×8 and 6×7 would suffice to prove optimality of 45 in this model.

For arbitrary states the projective lower bound stays at 25. With both arbitrary states and arbitrary finite POVMs the interval stays at 16 to 45. This enumeration uses perpendicularity between two orthonormal bases on a common space. It does not apply to general measurements or nonuniform Schmidt coefficients.

Run `sh round56/verify_all.sh` from the project directory with a C++17 compiler. Set `WORKERS` to select the thread count. The verifier reports a line per diagram and checks all completions internally.
