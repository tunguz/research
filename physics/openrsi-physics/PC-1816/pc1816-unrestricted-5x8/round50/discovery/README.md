# Optional search for integer duals

The proof checkers do not use this directory. These scripts are a fast
way to find candidate Round 44 joint and conditional certificates for
individual auxiliary games. They use NumPy and SciPy. The optional
`--fallback` also requires CVXPY with Clarabel. The replay of a proposal
uses the exact integer routines in `round44/loss.py`, or
`round49/consistent.py` for the last fallback.

From `pc1816-unrestricted-5x8` run

```sh
python3 -B round50/discovery/propose_fast.py results.jsonl keys.json 4 --fallback
```

Use a new output filename. The input is a JSON array of game keys in the
format of `round47/heavy/keys.py`. Each key is a pair with Alice's input
sizes first and Bob's groups of bit masks second. Bit `i` of a mask
forbids the corresponding Bob answer together with Alice's global answer
`i`, starting at zero. Here is a small example with two Alice inputs
whose first input alone is forbidden against all three Bob answers.

```json
[[[3,3],[[7,7,7]]]]
```

To retry the keys of an existing archive in this format, extract them
first. This example uses the Alice branch.

```sh
python3 - <<'PY'
import gzip, json
with gzip.open("round50/alice/loss.jsonl.gz", "rt") as archive:
    keys = [json.loads(line)[0] for line in archive]
with open("alice-keys.json", "x") as out:
    json.dump(keys, out)
PY
python3 -B round50/discovery/propose_fast.py new-alice.jsonl alice-keys.json 4
```

Each output line contains `[key, method, bound, proof]`. Line order
depends on scheduling. The search saves any unresolved keys in a JSON
array at the output name followed by `.pending` and exits with a nonzero
status. Search failure does not establish that a perfect strategy exists.
Successful records still need verification against the independently
generated set of required keys for the relevant branch. Different methods,
bounds and multipliers can certify the same keys.

## Objective

The dual constraints in Round 44 consist of symmetric matrix blocks
linear in the multipliers. We use L-BFGS-B to minimize the sum, over
blocks, of half the squared distance from `M − tI` to the positive
semidefinite cone for a fixed `t` slightly above one. An eigendecomposition
gives this objective as half the sum of squares of the negative eigenvalues.
Its gradient in matrix space is the same eigenbasis with positive
eigenvalues replaced by zero. The transpose of the sparse coefficient
map then gives the gradient in multiplier space. Normalizing the map's
columns improves numerical conditioning.

For the joint dual let `c` be the coefficient of each cross term.
An allowed term must have `c ≤ 0`. A forbidden term has no sign constraint,
since the common loss denominator can be chosen after rounding as any
positive integer at least as large as every forbidden coefficient.
The associated nonnegative multiplier is the denominator minus `c`
on forbidden terms and `−c` elsewhere. The normalization multiplier is
constrained to be nonpositive and rounded to at most −1.

For the conditional dual the common-block and orthogonality terms have
a fixed coefficient map for each input profile. The loss denominator
gives one more column depending on the forbidden positions. The
normalization term is omitted during the floating search and set to
−1 after rescaling and rounding. In both methods the shift is zero.
Every rounded record must pass the exact positivity and bound checks.
The numbers used for scaling, stopping and rounding have no proof role.

With `--fallback` the unsuccessful keys are retried by
`round47/heavy/propose.py` followed by `round49/discover.py`.

