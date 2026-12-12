# Round 53 · Four inputs against three answers

**For every shared state, four qutrit inputs on Alice and at most three nonzero answers at each Bob input admit a deterministic response in the joint support.** Alice may use arbitrary finite POVMs. Bob may have any finite number of inputs, arbitrary dimension and arbitrary effect ranks.

This closes the four-input branch for projective measurements on two qutrits. In that class, **both sides need at least five inputs**, hence the question product is at least **25**. At maximal entanglement the [five against five exclusion](../round51/five/PROOF.md) still gives the stronger lower bound of 30 for projective measurements.

## Why the result holds

Refine Alice's measurements into rank-one terms. A word picks one outcome at each of her four inputs. The [all-state proof](triple/STATES.md) shows that some word has no triple of positions that could be excluded by a POVM. It proves this for four arbitrary finite lists of pure qutrit states with a common mean projector, allowing different weights and list sizes. A Bob input with three effects could block this word only by annihilating rays in at most three positions. This is impossible.

The proof uses the full set of input choices at once. Even if we reorder each word by choosing a different triple, summing a polynomial over all 24 orders and their conjugates restores the independent-sampling identities. Nine [integer certificates](triple/all_states) cover the closed range of the marginal purity, including singular states. Their sign checks use only integers and rational arithmetic. A [shorter certificate](triple/PROOF.md) uses fewer polynomial identities and covers an operator-norm neighborhood of the maximally mixed marginal.

A counterexample with four Alice inputs would therefore need some Bob measurement and a word for which **every one of the four positions has a private Bob answer**. Such an answer is forbidden at that position and allowed at all three others. Otherwise deleting the position without a private answer would leave a blocked triple. This requirement applies in both directions at 4×4.

## Independent result for repeated rays

For [two repeated directions on disjoint pairs of inputs](repeats/PROOF.md), physical effect weights of at least one third on the four occurrences suffice for a response even against arbitrary Bob POVMs. Neither orthogonality in the physical coordinates nor maximal entanglement is assumed. This uses the earlier [four-ray inequality C2](../round6/rigidity_c2/REPORT.md) and a Schur complement estimate.

## Limit

The unrestricted minimum remains **16 to 45**. A fourth Bob effect changes the geometric problem. The [Hesse construction](../round51/geometry/PROOF.md) has four-input words of minimum purity one half with every triple above one half. Thus no extension that simply replaces a four-ray exclusion by a three-ray one can work. General 4×11, 5×8 and 6×7 remain open.

## Exact replay

Use Python 3.9+ with assertions enabled. No external solver or package is needed. From this directory run

```sh
shasum -a 256 -c SHA256SUMS
sh verify_all.sh
```

The [triple checker](triple/states.py) expands and bounds all terms and checks coverage. The [control](triple/control.py) separately compares the expansions with direct complex-vector and matrix calculations on an example using Gaussian integers. It is a regression test. The proof of the inequalities and the sign checks are independent of that example. The replay also includes the [shorter checker](triple/verify.py), the [repeated-ray identities](repeats/verify.py) and the Round 6 verifier for C2.
