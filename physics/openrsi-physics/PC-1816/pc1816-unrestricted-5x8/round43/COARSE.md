# Original outcome labels and arbitrary shared states

`coarse.py` handles a prescribed support on the original, grouped answers. It accepts any positive number of labels per setting. Each label can have a zero effect or any effect of rank one, two or three. The marginal can be singular. A `1` in `rows` means positive joint probability, `0` means zero and `?` leaves the entry free. Use `?` for answers a loss predicate allows to have arbitrary probability.

## Exact formulation

Factor Alice's effects \(E_i=U_i U_i^\dagger\) and the conditional matrices \(F_j=V_j V_j^\dagger\) into complex three-by-three matrices. The indices include setting and answer. Lower triangular factors with real nonnegative diagonal suffice by semidefinite Cholesky factorization. In a zero pivot row positive semidefiniteness forces the other entries of that row to vanish, so the construction also works at rank deficiency.

Require \(\sum_{i\in x} E_i=I_3\) for every Alice setting and \(\sum_{j\in y} F_j=G\) for every Bob setting, with \(\mathrm{tr}\,G=1\). Then

\[
  p_{ij}=\mathrm{tr}(E_i F_j)=\|U_i^\dagger V_j\|_F^2.
\]

All nine inner products must vanish at a zero. At a positive entry at least one must have a nonzero real or imaginary part. The resulting quantifier-free real formula has only linear and quadratic atoms.

This formulation preserves entire probability tables even for mixed states. Given a two-qutrit state and Bob effects \(B_j\), use \(F_j=\mathrm{tr}_B[(I\otimes B_j)\rho]\). These matrices are positive by testing on every Alice vector, and sum to Alice's marginal. Conversely use the pure state with coefficient matrix \(G^{1/2}\) and effects \(B_j=(G^{-1/2}F_jG^{-1/2})^\mathsf{T}\), with inverse on the support. Each \(F_j\) has support in that of \(G\) since \(0\le F_j\le G\). Add the missing orthogonal complement of the sum of Bob's effects to one answer per setting. This leaves all probabilities unchanged.

## Running it

With `z3-solver` installed, run from `round43`

```sh
python3 -B test_coarse.py
printf '%s\n' '{"alice":[1],"bob":[2],"rows":["??"]}' > /tmp/r43-tiny.json
python3 -B coarse.py /tmp/r43-tiny.json
python3 -B coarse.py /tmp/r43-tiny.json --game --smt2 /tmp/r43-game.smt2
```

The example gives `sat` for ordinary realization and `unsat` when a game is required. The tests also force a rank-one marginal, a zero-probability answer and a rank-three Alice effect simultaneously.

The Python interface is `coarse.check(mask, timeout_ms=5000, game=False)`. In game mode each satisfying model specifies the binary support. If there is an all-positive rectangle selecting one answer per setting on both sides, add a clause requiring at least one of its entries to vanish. This excludes the current model and preserves every possible game. There are only finitely many rectangles. If none survives, the support itself defines the winning predicate. For a prescribed game with a fixed winning predicate, classical feasibility of that *predicate* must be tested separately, since some allowed entries may receive zero probability.

`--smt2 PATH` exports a standalone formula. With `--game` it expands the smaller side's words eagerly for export, which can be expensive. `--export-only` skips the solver. `--timeout-ms` supplies a shared soft budget across solver calls and model checking, excluding construction and export. Zero disables the limit. A solver result is diagnostic, and `unknown` leaves feasibility open. Even the two-binary-output diagonal support timed out with a one-second budget here. The smaller refined formulation in [REALIZE.md](REALIZE.md) is useful when the rank-one support is the intended input.
