Three anchored exterior rays in a real Kochen–Specker configuration
Physics Commons PC-322 · pilot certificate · 4 December 2026

Result

Let P consist of the projective directions of nonzero integer triples whose coordinates have absolute value at most two. An exterior ray is anchored if it is perpendicular to at least two distinct rays in P. No vertex-critical real Kochen–Specker set of at most 30 rays has exactly three rays outside P with all three anchored. These statements also apply to any common rotation of the coordinate frame.

A Kochen–Specker coloring is a zero-one assignment with at most one 1 on every orthogonal pair and exactly one 1 on every complete orthogonal triple. A vertex-critical set is uncolorable and becomes colorable after deletion of any ray. The other cases in the three-outsider problem are still open work in this analysis. The published unrestricted real minimum lies between 25 and 31.

How to replay

From this directory, run

    python3 verify.py

The verifier uses the Python standard library and checked-in host-1.json and host-2.json. It reconstructs both hosts, checks every coloring against integer dot products, and proves the covering bounds. Any missing file or failed check causes a nonzero exit. Verification runs offline, including under python3 -O. Tested with Python 3.9 and 3.12.

Why the reduction is complete under the stated hypothesis

1. Every ray in a vertex-critical set belongs to a complete orthogonal triple. Otherwise, extend a coloring of its deletion by assigning it 0. Every such ray also has at least three neighbors. If it has just two neighbors and belongs to a triple, assign it one minus the sum of the neighbors’ colors. This satisfies the triple and both incident pair constraints.

2. Two distinct alphabet directions determine their common perpendicular by an integer cross product. Enumerating all pairs among the 49 rays in P yields 300 possible anchored exterior rays. For each such ray, the enumerator checks whether it has at least three neighbors within P and participates in a triple with two rays in P. No exterior candidate satisfies both conditions. Every outsider in a critical configuration therefore needs an orthogonal exterior neighbor.

3. With three outsiders, their orthogonality graph contains two edges sharing a vertex. There are 1,332 unordered triples with this property. For each triple, include all 49 alphabet rays as possible neighbors and retain the triple if every outsider has degree at least three and participates in a complete orthogonal triple. Forty-eight triples survive. Signed coordinate permutations split them into two orbits. The verifier enumerates these operations explicitly. The corresponding 52-ray hosts contain every vertex-critical configuration under the hypothesis.

4. Each certificate includes colorings of the whole host except a small subset D of alphabet rays. Every uncolorable subset must intersect D because a coloring restricts to any subset on which it is defined. The three forced exterior rays lie outside every D. A configuration with all three outsiders and at most 30 rays can therefore use at most 27 alphabet rays to intersect all D. An exhaustive branch over members of an unhit D excludes that possibility. Pairwise disjoint unhit sets give an additional verifiable lower bound at each branch.

The first host uses 455 colorings, the second uses 451. The covering verifier visits 206 and 207 distinct subproblems respectively. This establishes a local certificate for the stated anchored case. The result has not been submitted to the Commons or independently reviewed by a third party.

A finite next problem

The unresolved three-outsider branch has an outsider u perpendicular to at most one ray of P. Degree at least three forces u to have exactly one such neighbor and to be perpendicular to both other outsiders, v and w. There are three cases.

• If v and w are not perpendicular to each other, each must be anchored, since its only exterior neighbor is u. Enumerate v,w from the 300-element pool and set u proportional to v × w.

• If the outsiders are an orthogonal triad and at least one ray v is anchored, enumerate v from the pool. Choose an unanchored exterior ray u and its alphabet neighbor p. Then u is proportional to v × p, and the third ray to v × u.

• If all three are unanchored and form a triad, record their respective alphabet neighbors p,q,r. These are distinct: if any two were equal, their common perpendicular would be the third exterior ray and the shared alphabet ray at the same time. In the plane perpendicular to p choose projective u. Then v is proportional to u × q and w to ||u||²q − (q·u)u. The last perpendicularity constraint is the binary quadratic

        (q·r)||u||² − (q·u)(r·u) = 0,     u perpendicular to p.

  This quadratic is not identically zero. The projections q′,r′ onto the plane perpendicular to p are both nonzero. In an orthonormal basis of that plane, the symmetric part of q′r′ᵀ has eigenvalue gap ||q′|| ||r′||, whereas a scalar multiple of the identity has zero gap. Each ordered choice p,q,r therefore gives at most two real projective solutions. Include the possible solution at infinity in any affine parametrization. Filter out zero vectors, coincident rays, and rays in P. Quadratic irrational directions can occur and require exact arithmetic.

This argument supplies a finite enumeration strategy. The included verifier covers only the fully anchored case. Testing the remaining hosts with algebraic dot products and covering certificates is the proposed next research task.

Optional generation

The verifier does not invoke the SAT solver. To regenerate the included colorings, install python-sat in a disposable virtual environment and run

    python3 -m venv /tmp/ks322-generate
    /tmp/ks322-generate/bin/python -m pip install python-sat==1.9.dev25
    /tmp/ks322-generate/bin/python generate.py

The generator fetches the cited seed from a pinned public Git revision and verifies its SHA-256. Supply a local copy as the single command-line argument to run generation offline. It takes the seed’s candidate omitted-ray sets, applies all projective signed coordinate permutations, and independently recolors the new 52-ray hosts with Glucose. Before writing certificates it calls the same verification routine. Different satisfying assignments may give equally valid colorings.

Provenance

Yohtaro Soga’s accepted two-outsider result gives the criticality argument, the list of 300 possible cross products, and a covering-certificate method. The ≤30 search in that work uses 129 colorings of a 51-ray host. This pilot extends the geometry to three anchored outsiders, derives two different 52-ray hosts, and constructs and verifies their certificates.
https://github.com/OpenRSI-Foundation/physics-commons/issues/126
https://github.com/gawakkyu0603-bit/physics/blob/652bed2543b5dbb5fe497d2faaa3afa05ea758ab/OpenRSI-Physics/physics-commons-pc322/proof.md
https://raw.githubusercontent.com/gawakkyu0603-bit/physics/652bed2543b5dbb5fe497d2faaa3afa05ea758ab/OpenRSI-Physics/physics-commons-pc322/pair-30.json

The Commons problem and the independent published lower-bound preprint give the global context.
https://openrsi.foundation/openrsi-physics/#commons/p/PC-322
https://arxiv.org/abs/2611.35799
