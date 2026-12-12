# Round 58 · Completing a partial word

With five inputs on a maximally entangled qutrit, a shared ray between two inputs guarantees a classical response against **any number of Bob inputs with at most three nonzero answers each**. Alice can use arbitrary finite POVMs. The result extends to nearby pure states and nearby steered rays, and to prescribed answers on all but three inputs.

The [proof](pin/PROOF.md) gives the more general condition on the ranges hit by the prescribed answers. The [exact verifier](pin/verify.py) uses the Python standard library. Run `sh round58/verify_all.sh` from the project directory.

Of the 7,042 [five-basis diagrams](../round56/seven/PROOF.md), 4,038 have fewer than 15 distinct Alice rays and are now excluded for **any** number of projective Bob settings at maximal entanglement. The 3,004 diagrams without repeated rays still need further tests for 5×8. These counts refer to abstract diagrams, with no assertion that every diagram is realizable or equally difficult. One can reproduce the split by counting lines of the Round 56 replay with zero in the second column.

This does not settle 5×8 with general measurements or states. The unrestricted interval remains 16 to 45.
