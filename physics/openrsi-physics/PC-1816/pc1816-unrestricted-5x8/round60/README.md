# Round 60 · Repeated rays are impossible on four inputs

A four-input party cannot use the same ray at two inputs in any perfect two-qutrit strategy without a classical response. This holds at **every shared state**, for arbitrary finite POVMs, with any finite number of inputs on the other side.

A stronger statement holds for **any pair of answers on different inputs**. Their combined forbidden answers on the opposite side must span three dimensions. The proof first bounds the purity of the marginal. It then uses the largest squared overlap in two free input lists to rule out a plane of hits.

* Before refinement, the ranges of two effects on different inputs on the four-input side have trivial intersection. At most one input can use an effect of rank two and none can have rank three.
* At **4×4** the [five-answer theorem](../round52/count/PROOF.md) now implies that at least one input has **at most four distinct directions** in every rank-one refinement, after merging parallel summands within each input. This conclusion holds without a separate distinctness assumption. A spanning triple can always be extended to a spanning five-element sublist when the list has at least five entries.
* In the zero graph after merging, every vertex on the four-input side has at least one neighbor. At most one of its four groups contains a vertex of degree one. If a vertex has just one neighbor, no other input on that side hits that neighbor.
* The proof needs no restriction on how many other rays a high-degree ray can hit. It leaves the unrestricted product interval **16 to 45** unchanged.

[Proof and scope](four/PROOF.md) · [Integer checker](four/verify.py) · [Formal phase checks](four/identities.py)

Run `sh round60/verify_all.sh` from the project directory with Python 3.9 or later, assertions enabled. The new certificate uses only the Python standard library. The script also replays the two-sided count used in the 4×4 corollary with a C++17 compiler. The algebraic checks complement the analytic arguments in the proof.

**Addendum.** Three more [exact comparisons](stronger/PROOF.md) give $3\operatorname{tr}G^2-1<0.017625$, so $\operatorname{tr}G^2<0.339209$. This is a necessary condition for all words to be blocked. It still leaves nonuniform marginals outside the Round 57 neighborhood. Run `sh round60/stronger/replay.sh` for this result alone. The main plane theorem also has its separate shorter proof.
