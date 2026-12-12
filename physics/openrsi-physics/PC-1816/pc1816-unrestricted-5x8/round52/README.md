# Round 52 · Counting in both directions at 4×4

**Main result.** For any two-qutrit state and finite measurements, a 4×4 support has a classical response if on **each** side one can select five spanning answers per input whose rays are distinct at all twenty selected positions of that side. This uses rank-one refinements in the common-marginal formulation. There is no restriction on incidence degrees. In particular, four of the five directions may lie in one plane.

The [proof](count/PROOF.md) also gives a purely combinatorial result. Four groups of five vertices on each side always have an independent selection if the forbidden bipartite graph has no four-cycle and no vertex forbids a whole opposite group. This controls all dense patterns satisfying these hypotheses. At marginal $I/3$ a repetition already gives a classical response, so any 4×4 counterexample there requires **at least one input with at most four distinct directions** in a full rank-one refinement.

**With repetitions allowed, some reduced input has at most seven directions at every shared state.** The [private-answer proof](repeats/PROOF.md) shows that on any party with four inputs every input has a direction occurring nowhere else on that party, and at least three inputs have two each. This forces disjoint selections by Hall's theorem if every input has at least eight directions. The reduction uses linearly independent ray projectors at each input. When the least marginal eigenvalue exceeds $1/(1+2\sqrt{2})$, some input already has at most four directions without this reduction.

## How the count works

A Bob input blocks an Alice word when every Bob answer is forbidden by at least one of the four chosen Alice answers. If no classical response exists, all 625 words on Alice must be blocked. Interchanging the parties gives the same requirement for Bob. For each input the verifier bounds its blocked count by charging pairs of answers that hit the same slot. The same pair cannot be charged twice. One additional term measures the difference between four-hit columns and four-hit rows of a block with at least five incidences. It cancels upon interchanging the parties.

The [five-slot verifier](count/five.cpp) checks 5,723 assignments and an [independent control](count/control.py) attains the local maximum. Together the eight inputs can block at most **1,247 words counted with multiplicity**, short of the necessary **1,250**. The difference measures a counting contradiction under these hypotheses. It does not measure the gap to a solution of the unrestricted problem.

A [second count](count/six.cpp) permits repeated directions across Bob inputs. It takes six directions per input, all distinct across Alice inputs and with at most four per plane per list. Each Bob input then blocks at most 323 of 1,296 Alice words. The verifier tests 3,034,151 assignments, with 25 requiring a further search.

## Smaller inputs and limitations

* [Near-maximal projective measurements](near/PROOF.md). For a pure state let $\lambda_{\max},\lambda_{\min}$ be its extreme marginal eigenvalues. All projective 4×4 strategies have a response when $(\lambda_{\max}-\lambda_{\min})/(\lambda_{\max}+\lambda_{\min})\le1/10000$. A geometric argument enlarges the forbidden table, and 137,678 checked Boolean proof steps exclude even this stronger obstruction. This small interval removes the exact state equality in one of the [Round 51](../round51/README.md) results.
* [After fixing two answers](active/PROOF.md). An answer on a free input is active if the resulting triple leaves some legal reply at every Bob input. For example, under the stated distinctness and plane conditions, four active answers on one free input and five on the other guarantee a completion. At $G=I/3$ a pair attaining the greatest cross-input overlap in a counterexample forces at least two active answers on each free input. The counts do not yet meet.
* [A failed approach to unrestricted averaging](barrier/PROOF.md). A universal multilinear majorant for one measurement has an exact lower bound of $2/5$ in the proposed normalization. Even with all [four Hesse bases fixed](barrier/HESSE.md), a correlated distribution supported entirely on blocked words reproduces every entry of the independent four-fold projector moment. A test using that moment alone cannot distinguish this false positive. Conditional completeness of the fourth measurement detects it.

**Status.** The unrestricted minimum remains **16 to 45**, and the projective maximally entangled minimum remains between 30 and 45. No smaller game was found. At 4×4 the new counting method leaves short lists and failures of disjoint selection open. In particular it does not apply to general ternary projective measurements away from maximal entanglement. The full 4×11, 5×8 and 6×7 targets remain open.

## Replay

From this directory, with Python 3.9+ (assertions enabled), a C++17 compiler and no external solver, run

```sh
shasum -a 256 -c SHA256SUMS
sh verify_all.sh
```

The checks cover the arithmetic, finite searches and Boolean proof. The linked notes give the mathematical reductions and completeness arguments.
