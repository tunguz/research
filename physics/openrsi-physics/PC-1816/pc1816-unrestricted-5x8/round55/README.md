# Round 55 · Five against six

**Two maximally entangled qutrits with projective measurements need at least 35 question pairs.** The new result excludes 5×6 for every choice of complex bases. It permits shared rays, other incidences and arbitrary alignments. No coordinate library or numerical search cutoff enters the proof.

The [five against six proof](six/PROOF.md) enumerates all 7,042 Alice diagrams from Round 51 and generates possible Bob bases by their exact orthogonality patterns. A new geometric test imposes strict comparisons of squared overlaps. For example, if $a$ is perpendicular to the first axis of a basis and $b$ to its second, their squared overlap is the product of their squared overlaps with the third axis. When both factors are strictly between zero and one this gives two strict inequalities. Inconsistent cycles exclude whole families of patterns at once.

An integer weighted search asks whether six Bob bases can block all 243 Alice words. With the default settings, 324 search paths reach a complete cover test. All fail the geometric conditions. Cabello's nine bases pass the same geometry tests and cover all words.

## Implication for the minimum

Order the question counts as $m\le n$. By the [four-input theorem](../round53/README.md) any projective two-qutrit counterexample has $m\ge 5$. If $mn<35$, then $m=5$ and $n\le 6$. Repeating inputs would give the excluded case. Cabello's construction still gives 45.

| Model | Proved interval after this round |
|---|---:|
| Arbitrary finite POVMs and shared states | 16 to 45 |
| Projective measurements at arbitrary shared states | 25 to 45 |
| Projective measurements at maximal entanglement | 35 to 45 |

Only the last interval changes. Even in that model, 5×7, 5×8, 6×6 and 6×7 remain undecided by this proof. The general problem requires progress beyond this enumeration. Away from maximal entanglement, the conditional rays of a projective basis need not be orthogonal. With four or more outcomes the Bob tests used here also need replacement.

## Replay

From this directory, with a C++17 compiler and thread support, run

~~~sh
shasum -a 256 -c SHA256SUMS
WORKERS=8 sh verify_all.sh
~~~

The program generates and checks the search directly. It takes no external data files or solver output. Set `CXXFLAGS=-march=native` to use local CPU instructions if desired.
