# Localization at the vertex with dominant jet \(g\)

For every ordered nonconstant regular stable half-line with unit
inward slope and \(0<K<32/729\), write \(g=G(0)\), \(P=P_i\) and
\(D=K/(2gP)\). The following computer-assisted bound is outside Lean.

\[
  \boxed{\quad P\le2^{-24},\quad D\le2^{-24}
    \quad\Longrightarrow\quad 1023/1024<g<1 .\quad}
\]

In particular this holds when \(P+D\le2^{-24}\), with no restriction
on the ratio of the two jets.

## Scalar exclusion

The upper bound follows from \(0<G<1\). A counterexample to the
lower bound belongs to the single closed box
\[
 (P,D,g)\in[0,2^{-24}]^2\times[0,1023/1024].
\]
Apply the [scalar vertex calculation](JET_SEPARATION.md#a-scalar-polynomial-system-in-physical-time)
to this box. The [driver](verify_g_local.py) checks the digest of the
[original solver](verify_jet_vertices.py) and changes only the input
intervals. Both small coordinates have center and radius \(2^{-25}\).
The large one has center and radius \(1023/2048\).
The axis cut at \(x=1/8\), the degree 13 physical Taylor steps of length
\(3/16\), the exclusion tests and the binary64 rounding bounds are unchanged.

Every successful leaf contradicts a necessary condition for a stable
shot at a finite cut. These conditions are \(0<G<1\), the
[scalar and Riccati barriers](JET_SEPARATION.md#1-a-scalar-barrier-with-no-inverse-volume)
and \(0<B\le1/8,\ B_x\ge0\) for the volume. An inconclusive
trial causes subdivision and reaching the subdivision limit without
a proof fails the run. The successful tree has 17,507 nodes,
17,504 axis attempts, 733,720 trial steps, 8,754 finite exclusions,
zero algebraic cuts and maximum depth 24. The exact dyadic bisections
cover the entire closed box. This proves the strict lower bound.

## Replay

Use Python 3 with assertions and Clang C++20 under the
[existing arithmetic assumptions](MIDDLE_FLOW.md#6-arithmetic-and-replay).
The command regenerates and runs the full solver. The [record](g_local_replay.txt)
contains its C++ digest and counts. The same command then replays
the separate [small-jet displacement bound](G_VERTEX.md#4-consequences).

~~~sh
python3 -B verify_g_local.py
~~~
