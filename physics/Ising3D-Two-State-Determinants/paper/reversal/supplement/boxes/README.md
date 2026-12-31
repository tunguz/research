# Open-box pressure check

`pressure.tsv` lists the even coefficients through degree 28 of the simple-cubic
pressure per site after subtracting `log 2 + 3 log cosh K`, with `t = tanh K`.
The constant and odd coefficients vanish. The tabulated values agree with
Arisue and Fujiwara, Table I (arXiv:hep-lat/0209002). The checker computes
the series before reading the table. It also checks the square-lattice
Onsager series.

Run from the supplement directory with Python 3.9+ and a 64-bit C++17
compiler supporting POSIX threads. Set `CXX` to override `c++`. No packages,
network access or precomputed box data are needed.

```sh
python3 boxes/test_box.py                       # compare against a dense reference
python3 boxes/check.py                          # pressure through order 12
python3 boxes/check.py --order 26 --jobs 3      # smaller verification run
python3 boxes/check.py --order 28 --memory-only # sizing only, no transfer
python3 boxes/check.py --order 28 --jobs 12     # full pressure enumeration
```

Any even order from 2 through 28 is supported. The memory-only option counts
rows by color multiplicities and exits before compiling or allocating the
transfer. The largest arrays have the following calculated sizes. Allow
additional memory for the runtime and operating system. Threads share the
arrays.

| Order | Largest box | 64-bit coefficients | Bytes including 32-bit offsets | GiB |
|---:|:---|---:|---:|---:|
| 26 | 5 × 5 × 6 | 113,798,488 | 977,496,772 | 0.910 |
| 28 | 5 × 6 × 6 | 3,464,899,440 | 29,866,679,172 | 27.816 |

The order-28 run with 12 workers took 59.34 seconds and reached a maximum
resident set of 27.818 GiB on arm64 macOS. See the
[validation record](../VALIDATION.md) for the measurements and checks.

## From boxes to pressure

Let `S(a)` count even edge sets in an open box of site lengths `a`, by edge
count. In the formal logarithm, only connected supports contribute. Indeed,
restricting the edge variables to disconnected components makes the
polynomial factor and its logarithm split. Each translated support with
minimal box `b` has multiplicity `prod_i max(0,a_i-b_i+1)`. Applying the
second backward difference in each side of `log S(a)` therefore extracts
exactly the weight with minimal box `a`, counted once per translation class.
Use zero for the logarithm at nonpositive side lengths. Sum these weights
over ordered triples to obtain the pressure per site. Every separating
coordinate cut crosses an even multigraph at least twice, so a connected
term has degree at least `2 sum_i (a_i-1)`. At order 28 the side sum is at
most 17 and the volume at most 180.

## Transfer and exact integer recovery

At each layer, record the odd-degree sites of the partial edge set. Each
in-layer edge can be omitted or inserted, toggling its endpoints in the
latter case. The next vertical edges are forced at precisely the odd sites.
Only the empty state is accepted after the last layer. The state has even
size, so one bit is redundant. On a bipartite graph the edge count modulo
two equals the number of odd sites of either color modulo two. Hence each
state needs only one parity of powers, unchanged by a layer crossing.

### Adaptive coefficient storage

Let `b` and `w` be the numbers of odd black and white vertices in the current
layer and put `h = max(b,w)`. Both the partial edge set and any completion
must have the same odd vertices. Every edge supplies one incidence of
each color. Thus both sets have size at least `h` and parity equal to
`b mod 2 = w mod 2`. At truncation order `M` the only possible degrees of
the partial set are

```text
h, h + 2, ..., M - h.
```

A discarded degree cannot reach a valid final coefficient. For a layer with
`B` black and `W` white sites, each pair of counts with even sum occurs in
`binom(B,b) * binom(W,w)` rows. Each such row takes
`max(0, M/2 + 1 - h)` words. A prefix array stores the starting word of
each row and one past the final word. The largest possible word count is
below 2^32. The implementation accumulates it in 64 bits and checks the
range before narrowing each offset.

Toggling an in-layer edge changes both counts by one in absolute value.
Their maximum changes by exactly one because its parity flips. Let `p`
be the longer row and `q` the shorter one. Inserting the edge increases the
degree by one, so it takes `p[d]` to `q[d]` and `q[d]` to `p[d+1]`.
Process indices of the shorter row in descending order, adding `q[d]` to
`p[d+1]` before adding `p[d]` to `q[d]`. This reads both original values
before either can be overwritten. An empty shorter row needs no update.
Between layers the color classes swap, preserving `h`. The forced bonds
shift the row by `(b+w)/2` slots, dropping terms past its upper end.

### Exact integer recovery

The transfer uses additions modulo `2^64`. Only the final empty-state
coefficients need a size bound. Let `R_j` count oriented, rooted, cyclically
nonbacktracking returns of length `j` per site of the infinite cubic lattice.
The Python code fixes the first step, excludes immediate reversals including
the join at the root, and multiplies by six. It discards only walks too far
from the origin to return by step 28.

There are at most `180 R_j / (2j)` simple cycles of length `j` in any box,
since each has two orientations and `j` roots. Every even set decomposes
into edge-disjoint simple cycles. Allowing arbitrary subsets of distinct
cycles and using `1+x <= exp(x)` coefficientwise gives

```
S(a) <= product_cycles (1 + t^length) <= B(t) = exp(90 sum_j R_j t^j / j).
```

The recurrence `k B_k = 90 sum_{j=1}^k R_j B_{k-j}` with `B_0 = 1` gives
a maximum through degree 28 of `2606979290349917880 < 2^63`. Thus each
returned residue is the exact count even if intermediate additions wrap.
All logarithms and finite differences use exact rational arithmetic.
