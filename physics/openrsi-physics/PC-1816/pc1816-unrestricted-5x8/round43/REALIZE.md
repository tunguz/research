# Continuous realization of a support mask

`realize.py` tests the quantum part of a candidate. The input object contains `alice` and `bob` lists of active slot counts, each at least three. Within `rows` the slots are concatenated in setting order. A character `0` imposes zero joint probability, `1` requires strictly positive probability, and `?` imposes no condition. For a loss predicate with unspecified probabilities on winning answers, use `?` for those entries. Existence of a deterministic strategy on a support is a separate combinatorial test.

## Formula

Use a complex three-vector \(a_{xi}\) for each Alice slot and a complex three-vector \(b_{yj}\) for each Bob slot. Require all columns to be nonzero and impose

\[
  \sum_i a_{xi}a_{xi}^\dagger=I_3,\qquad
  \sum_j b_{yj}b_{yj}^\dagger=G,\qquad
  G=LL^\dagger,\qquad \operatorname{tr} G=1.
\]

Here \(L\) is lower triangular with real, strictly positive diagonal. A single \(G\) is shared by all Bob settings. Each complex scalar is represented by a pair of real numbers. An inner product of zero gives two real equalities. A positive joint probability means at least one part of \(a_{xi}^\dagger b_{yj}\) is nonzero. All atomic polynomials have degree at most two.

The column \(b_{yj}\) is conditional. The pure state with coefficient matrix \(L\) is normalized, and Bob's physical POVM vectors are \(\overline{L^{-1} b_{yj}}\). Their effects resolve the identity and give probabilities \(|a_{xi}^\dagger b_{yj}|^2\). Conversely every full-Schmidt-rank pure strategy with rank-one effects has this representation. The coefficient matrix times its adjoint is positive definite and has a Cholesky factor. This free-direction formula includes every marginal eigenbasis and spectrum of full rank, and arbitrary numbers of finite active rank-one outcomes. The solver permits linearly dependent effects within a setting.

The reduction to full rank and rank-one active slots applies to the **existence of a game**. For a prescribed mask this solver concerns that refined support. It does not test whether a different, possibly mixed strategy with higher-rank grouped outcomes has exactly the same coarse support.

A common unitary acts on all columns. When Alice has a triple, set that frame to the standard basis, since a square frame resolving the identity is unitary. Otherwise triangularize the first three Alice columns by QR, allowing zero diagonal entries. A phase can make one selected coordinate of each remaining column real and nonnegative, even if that coordinate vanishes. These gauge choices preserve every support and every marginal spectrum.

## Fixed-direction test

`--directions` takes an object with keys `alice` and `bob`. Each side lists settings, each setting lists rays, each ray lists three coordinates, and each coordinate is an integer pair \([a,b]\) representing \(a+b\,i\sqrt3\). The supplied vectors need no normalization. For each ray \(v\) introduce an unknown real weight \(p>0\) and replace its effect by \(pvv^\dagger\). Compute support directly in this field and require each frame to span three dimensions by checking \(\det\sum vv^\dagger>0\) with integers. Positive weights now guarantee full rank. The remaining frame identities and common trace-one constraint are linear over the rationals. This mode fixes directions on both sides, leaving weights and the common marginal to be solved.

## Reproduction

Install `z3-solver` in an isolated environment. From `round43` run

```sh
python3 -B test_realize.py
python3 -B realize.py controls/cabello.json --directions controls/cabello_rays.json
python3 -B realize.py controls/povm.json --directions controls/povm_rays.json
python3 -B realize.py bench/core.json --timeout-ms 10000
python3 -B realize.py controls/cabello.json --export-only --smt2 /tmp/cabello.smt2
```

The Python interface is `realize.check(mask, timeout_ms=5000, directions=None)`. Its answers are `sat`, `unsat` and `unknown`. The timeout is a soft Z3 limit on the check, excluding formula generation. Set it to zero for no time limit. SMT-LIB export includes a check command and no time limit.

The tests pass the recovered rational weights of both fixed-direction controls to the separate exact decomposition checker in `controls/verify.py`. The free-ray tests include a common-marginal obstruction. One Bob triple has identity support against an Alice triple, so \(G_{01}=0\) in that basis. A second has support `110/010/001`, so exactly one column contributes to \(G_{01}\), forcing it nonzero. Both triples are individually possible and simultaneous realization fails. Relaxing that second column's first entry to `?` restores feasibility.

Observed with Python 3.9.6 and `z3-solver` 5.5.0.0, running each large check in a fresh process

| Input | Mode | Soft limit | Result |
|---|---|---:|---|
| Cabello and four-outcome POVM controls | fixed directions | 5 s | both `sat`, exact weights checked |
| Same controls | free directions | 3 s | both `unknown` |
| `bench/core.json` | free, exact support | 10 s | `unsat` |
| `bench/f25.json`, `f9_unit.json`, `f9_null.json` | free, exact support | 10 s | all `unknown` |
| All four benchmark masks, `1` changed to `?` | free, required zeros | 10 s | all `unknown` |

These are solver diagnostics. Only an independently checked witness or proof supplies a certificate. In particular, the positive Cabello test recovers weights for supplied directions. Free search did not reconstruct those directions within the budget.
