# Round 48 · Two distinct directions are necessary

**At $5\times8$, every perfect quantum advantage on two qutrits requires
at least two distinct directions which repeat or have at least three
opposite perpendiculars.** This holds for arbitrary shared states and
finite POVMs. It also holds with **at most four inputs on one side**
against any finite number on the other.

The unrestricted minimum remains open. No game with product below 45
was found.

## What changed

Use any [full rank-one refinement](../round43/COARSE.md), combining
parallel directions within an input. Work with Alice's measured rays
and Bob's conditional rays on Alice. Distinguish the parties when
naming directions. Write $\mathcal R$ for the directions occurring
at multiple inputs of their party and $\mathcal H$ for those
perpendicular to at least three **distinct** directions on the other
side. Put $R=|\mathcal R|$ and $H=|\mathcal H|$.

[Round 47](../round47/README.md) proved $R+H\ge2$ at five by eight
and four by eleven. For example, that test permits a single ray
appearing at three inputs and annihilating six opposite directions.
The same ray contributes twice. Round 48 proves

$$
  |\mathcal R\cup\mathcal H|\ \ge\ 2
$$

in the ranges above. Arbitrarily many repetitions and perpendiculars
concentrated at one direction cannot suffice. This is a statement
about every complete refinement. A selection of three outcomes per
input need not satisfy it.

For scale, the [exact Cabello control](reference.py) at $5\times9$
has $R=3$, $H=33$ and union size **36**. There are fifteen Alice
directions and twenty-one Bob directions. Three axes appear on both
sides, giving 33 geometric rays in total. All fifteen Alice rays and
eighteen Bob rays have high degree. The other three Bob rays repeat.
The new lower bound still leaves a large range of possibilities below
the complexity of that example.

## All-state proofs

| Setting | Argument | Integer loss checks |
|---|---|---:|
| At most four inputs against any finite number, either orientation | [Enumerating private pairs and ordinary triples](special/PROOF.md) | 16 |
| Repeated ray on the five-input side against at most eight | [Cover words with and without that ray](alice/PROOF.md) | 8,827 |
| Repeated high-degree ray opposite five inputs, in at most one actual triple | [Two cycles and a varying fifth input](onebob/PROOF.md) | 4 |
| Repeated ray opposite five inputs, in at least two actual triples, at most eight inputs | [Reconstruct all compatible measurements](bob/PROOF.md) | 19,311 |

With zero or one repeated direction and no high degree, the earlier
[repetition proof](../round47/copies/five/PROOF.md) also covers the
at-most-one-triple case. With no repetition use the earlier
[single high-degree theorem](../round47/heavy/PROOF.md).

The new computations use **28,158 positive-loss certificates**.
These are counts across the proof archives, including auxiliary
predicates. They should not be interpreted as distinct physical
configurations or as a lower bound on the error of an unrestricted
strategy.

The main difficulty is recovering whole measurements. With the
special direction $x$ on Bob, first cover the Alice words avoiding
its neighbours. Introduce each other selected Alice answer only
after covering the preceding lists. Such an answer hits $x$ and
has room for just one other forbidden neighbour. This cuts the
first search to 81,487 graphs after relabelling. Returning to full
Bob inputs and adding the smaller-degree branches gives 283,949
covers. The verifier restores every possible extra Alice answer.
In 1,646 cases even the choice of additional Bob inputs matters.
A second search permits fresh Bob columns and keeps every possible
way the extra Alice answers could meet them. Only after this step
are the quantum loss bounds used.

## A stronger bound for maximally entangled bases

At **every product below 45**, including $6\times7$, maximally
entangled rank-one ternary strategies require $R+H\ge3$. The
[common-axis and probability argument](analytic/PROOF.md)
excludes $R\le1,\ H\le1$ even when the two directions differ, and
also $R=0,\ H\le2$. The [two-repetition argument](analytic/TWO.md)
handles $R=2,\ H=0$. These use orthonormal bases in the same
coordinates on the two sides. The stronger bound is specific to
those assumptions.

## Replay and solver

Run from this directory

```sh
WORKERS=12 ./verify_all.sh
```

The proof uses standard-library Python 3.9+ and a C++17 compiler
supporting 128-bit integers such as GCC or Clang. The full enumeration
can take several minutes. `--quick` uses saved graph lists for two
long first passes on the Bob side. It still reruns all whole-input
searches there and verifies every exact certificate. `--checksums`
checks only file integrity, including the Round 47 dependencies.

[frontier.py](frontier.py) adds the count of distinct exceptional directions
to the earlier 3–5 outcome SAT model. The optional `maximal=True`
flag activates the count for maximally entangled ternary bases on
products below 45. It assumes this special class and applies a
necessary test only. Use `obstruction=False` for realization controls.
The [optional regressions](test_solver.py) use the
[Round 44 dependencies](../round44/requirements.txt) and check
Cabello at $5\times9$, mixed-size controls and the scope of the
bounds. No SAT answer is used as a proof.

## Next question

For unrestricted $5\times8$, try the case of **two high-degree
directions and no repetitions**. Deleting both leaves a degree-two
graph. The chain bound still forces an exceptional cycle because at
most two slots have been lost. If both exceptional directions occur
on one side their opposite neighbourhoods intersect in at most one
direction. Start by keeping that intersection explicit and testing
words that avoid both, then add one neighbourhood at a time. This
uses the same separation of the classical and whole-measurement
steps as the Bob proof. The all-state single-direction cases at
$6\times7$ remain open.
