# Alternating products and a common incidence geometry

[The checker](moments.py) asks whether a specified pattern of positive
and zero probabilities can occur with **one local dimension at most
three**. It allows mixed states, arbitrary ranks on the recorded
outcomes and any finite dimension on the other side. Every label is
active. The tests use the common marginal across all settings. They
require no guessed directions, phases, eigenvalues or coordinates.

## A five-step example

Take the following support with three Alice inputs of size four and
two Bob inputs of size three. Each space separates Bob's two inputs.

```text
101 110
100 111
110 111
110 111

111 110
011 111
111 110
011 111

111 101
111 101
110 100
011 111
```

This is a restriction of [Round 45](../../round45/README.md) sweep
index 55. The test extracts Alice rows 0–3, 12–15 and 20–23 and Bob
columns 0–2 and 18–20. Number the displayed rows and columns from zero.
Each input pair passes the single-block criterion. The ordinary
pairwise Gram screen and the entire Round 45 local filter, including
phase and shared-axis checks, also pass.

Use positive matrices $A_i$ summing to $I$ for Alice and conditional
positive matrices $B_j$ for Bob. A zero cell means perpendicular
ranges. Write $a_i,b_j$ for those ranges.

1. Row 0 vanishes on columns 1 and 5, whose ranges differ by row 1.
   Thus $a_0$ is one-dimensional.
2. Insert $I=A_0+A_1+A_2+A_3$ in $B_0 B_2$. The only surviving
   product is $B_0 A_0 B_2$. It is nonzero since $A_0$ has rank one
   and both cells are positive. Thus $b_0$ and $b_2$ are not
   perpendicular.
3. Inserting the last Alice input shows $B_0 B_4=0$. Each term
   vanishes on at least one side.
4. Inserting the middle Alice input similarly gives $B_0 B_5=0$.
5. Row 10 vanishes on columns 2, 4 and 5. Its range therefore differs
   from $b_0$ by step 2. Both $b_4$ and $b_5$ are perpendicular to
   $a_{10}$ and $b_0$. The latter span at least a plane, so the
   former are the same line. Row 8 distinguishes them, a contradiction.

The machine certificate uses just 20 entries. It couples a measured
Alice range and a conditional Bob range in one three-dimensional
geometry. The original support alone has only the incidences between
the two parties.

## Why the products apply to arbitrary ranks

Take Alice's physical effects and Bob's conditional matrices on
Alice, obtained by partially tracing the state after the corresponding
Bob effect. They satisfy
$$
\sum_{i\in x} A_i=I,\qquad
\sum_{j\in y} B_j=G,\qquad
p_{ij}=\operatorname{tr}(A_i B_j).
$$
Compress to the support of $G$. This preserves the probabilities,
makes $G$ invertible and can only reduce the dimension. If Bob is the
party of dimension at most three, start instead with Alice's conditional
matrices summing to $G$ on Bob and Bob's effects summing to $I$.
Congruence by $G^{-1/2}$ on the first family and by $G^{1/2}$ on the
second gives the displayed convention with the same probabilities.

Index all labels by $i$ and write $s_i=0$ for Alice and $s_i=1$ for Bob.
Take a full-column-rank factor $F_i$ of each matrix, so the matrix is
$F_i F_i^\dagger$. Nonzero marginal probability ensures $F_i\ne0$.
For integers $d\ge0$ of the same parity as $s_i+s_j$, define
$$
 T^{(d)}_{ij}=F_i^\dagger G^{(d-s_i-s_j)/2} F_j .
$$
Each assertion records only whether the matrix is zero or nonzero.
Reversing the labels takes the adjoint. Each defined diagonal block
is positive definite. For $d=1$ the squared Frobenius norm is the
crossing probability, so these bits are exactly the input support.
The order-two terms are the same-side Gram products. Order three
probes $F_i^\dagger G F_j$ across the parties.

### Summing through a measurement

For any input $Y$ on side $s$, take $0\le e\le d$ with the required
parities on both factors. Completeness gives
$$
 T^{(d)}_{ij}=\sum_{h\in Y} T^{(e)}_{ih}\,T^{(d-e)}_{hj},
 \qquad \sum_{h\in Y} F_h F_h^\dagger=G^s .
$$
If every term has a zero factor, the result is zero. If only one term
remains possible, a nonzero result forces both factors nonzero. For
the converse implication the intermediate label must be proved rank
one. The product is then an outer product of a column and a row and
cannot vanish when both are nonzero. Equivalently, a zero result and
one known nonzero factor force the other factor zero in that case.
This argument does not assume that a product of two arbitrary nonzero
matrices is nonzero.

### Lifting the incidence plane

For any integer $t$ with parity $s_i$, consider the subspace
$$
 W_{t,i}=\operatorname{ran}\bigl(G^{(t-s_i)/2}F_i\bigr).
$$
Its dimension equals the rank of the label. For $t+u\ge0$,
$W_{t,i}\perp W_{u,j}$ holds exactly when $T^{(t+u)}_{ij}=0$.
In particular the same space contains the ordinary ranges,
the ranges of $G F_i$ for Alice, and those of $G^{-1}F_j$ for Bob.

A witness perpendicular to one subspace and nonperpendicular to a
second proves that the two subspaces differ. Their span has dimension
at least two. Any nonzero subspace perpendicular to both has dimension
one and forces the ambient dimension to be three. This proves the
`rank` and `ray` rules, the former using only the initial support.
Two such common perpendiculars coincide. Their zero and nonzero tests
against every other lifted subspace agree, giving the `line` transfer.

For a single measurement on side $s$, the factors $G^{-s/2}F_h$
resolve $I$. Their pairwise products are the order-zero blocks. Three
proved rank-one effects here give an orthonormal basis, since the rank
proof already established dimension three. This is the `triple` rule.
For the `axis` rule, an opposite label positive only at slot $h$ gives
a nonzero probe after multiplication by $G^{s/2}$. It is perpendicular
to all other normalized slots of this measurement. Applying their
resolution of $I$ shows the probe lies in the range of slot $h$. When
$h$ has proved rank one this entire slot is perpendicular to the others.

## Replay and scope

In [moments.json.gz](moments.json.gz), keys specify the Round 45
archive, run index and within-run record index. The verifier reads
each proof in order. Labels are concatenated, Alice first. A step's
first four integers give $d,i,j$ and the nonzero bit. The special
conclusion $(-1,i,i,1)$ asserts rank one. A lifted vertex uses the
integer $tN+i$ with $N$ labels. For each `sum` rule a bit mask chooses
one missing factor in every excluded term. The last argument identifies
whether the claim concerns the whole sum or one of its two surviving
factors. Both zero and nonzero must have been proved for the final
target. Only the initial support facts actually read are pinned.

| Source | Checked masks | Proofs without line transfer | Proofs with line transfer | Total proofs |
|---|---:|---:|---:|---:|
| Sweep | 1,195 | 599 | 521 | 1,120 |
| Extensions | 1,056 | 430 | 547 | 977 |
| Total | 2,251 | 1,029 | 1,068 | 2,097 |

All three masks missed by the earlier arbitrary-rank phase method
are among these proofs. Round 45 had already excluded those three
by loss certificates. The new proofs use 10–61 support cells and
apply to every completion preserving those pins on the **same active
profile**. Adding zeros can change an essential positive entry.
The remaining 154 masks are undecided by this search alone.

From the Round 46 directory run

```sh
python3 -B local/replay.py
python3 -B local/test_moments.py
```

Both commands use Python's standard library and the repository's
existing controls and data. The test suite checks the displayed
example and its transpose, altered proofs, lower-dimensional controls,
Cabello's game, complex mixed-size controls and merged higher-rank
outcomes. The proof checker in [moments.py](moments.py) has no
repository imports.

The optional command `python3 -B local/replay.py --build` regenerates
the archive. It first tries two rounds at depth three. Remaining cases
get four rounds at depths three, four and five including order-zero
splits and rank tests on lifted subspaces. Discovery is incomplete.
The callable interface is `discover(mask)` followed by
`verify(mask, certificate)`, which returns the set of sufficient
row-major support indices. A result of `None` from discovery gives
no conclusion.
