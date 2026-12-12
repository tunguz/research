# Exact controls for the zero-pattern solver

Run from `round43` with standard-library Python 3.9 or later.

```sh
python3 -B controls/verify.py
python3 -B controls/verify.py --reference ../../pc1816-agent-kit/projective/control-game.json
python3 -B controls/verify.py --deletions
```

The first command runs without any external files. The second also checks the
SHA-256 and labelled coordinates of the original control from the kit. The
third prints the eight surviving Alice words for every single deletion along
with a compatible Bob response for each. Labels start at zero. A null entry
marks the deleted input. Use `--write` only to regenerate the four JSON files.

The two support masks use setting sizes and a rectangular array of strings.
A 1 means strictly positive joint probability. Each `*_rays.json` lists
directions by party, setting and outcome, with each complex coordinate
encoded as two integers representing \(a+b i\sqrt{3}\). Directions are
unnormalized. The replay builds the positive rational weights separately
from the formulas in `cabello()` and `povm()`.

For a strategy with state coefficient matrix \(S\) of squared Frobenius norm
one, the Alice side stores physical effects \(p uu^*\). The Bob side stores
the conditional matrices \(q vv^*=S E^{\mathsf T} S^*\) on Alice.
The joint probability is \(p q |u^*v|^2\). The verifier checks that all
Alice sums equal the identity, all conditional sums equal the same full-rank
trace-one marginal, all outcome matrices are linearly independent within
each measurement, and each tile sums to probability one.

## Cabello

Here \(S=I/\sqrt3\). The formula uses the conjugates of the signed Fourier
columns for Alice and the conjugates of the three-coordinate Bob bases
with their projector weights divided by three for the conditional matrices.
The ordering matches the pinned source, including the sign on the fourth
Alice basis. The checks cover the 15 distinct Alice projectors, 33 rays in
the union, cross-basis overlap histogram, and the Round 12 SHA-256 of the
nine ordered word masks. All 243 Alice words fail somewhere. Each Bob input
excludes 50 words, of which eight fail only there. Single deletions admit
a classical strategy. This last check concerns the nine deletions alone.

## Nonprojective control

Let \(\omega=(-1+i\sqrt3)/2\),
\(T=I+\omega |0\rangle\langle1|\) and \(S=T/2\).
Alice uses the coordinate basis and a frame with four effects
\(u u^*/4\), where \(u=(\omega,\pm 1,\pm 1)^T\)
with independent signs. Bob uses the same physical measurements. The
conditional vectors are obtained by applying \(T\) to conjugated Bob
rays, with the factor \(1/4\) from the state included in the weights.
The replay also recovers the physical Bob effects with \(T^{-1}\).
The four nonprojective effects on each side have trace \(3/4\).

The common marginal \(TT^*/4\) has determinant \(1/64\) and nonreal
off-diagonal entries. A nonreal cyclic product of three inner products
rules out making these particular rays simultaneously real by a common
unitary and individual phases. This property concerns the supplied
realization. The support alone need not force complex amplitudes. The
all-zero answer functions win classically, as expected for this test.
