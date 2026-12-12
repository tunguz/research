# Complex phase contradictions and loss certificates

A support here has one nonzero rank-one slot per listed answer, in
[Round 43's convention](../round43/REALIZE.md). For each Alice input
the columns $a_i$ resolve $I$, and for every Bob input the conditional
columns $b_j$ resolve the same invertible marginal $G$. Write
$K_{ij}=a_i^\dagger b_j$. The support is the entrywise nonvanishing
pattern of $K$. A phase certificate concerns this exact support or
a specified subset of its zero **and positive** entries. A loss
certificate below needs only the zeros and also covers unrefined POVMs.

## Phase equations

Let $\theta_{ic}=\arg(K_{ic})/\pi$ in $\mathbb R/2\mathbb Z$ for
positive support entries. All four rules in [phases.py](phases.py)
also apply to $K^\mathsf T$. In that orientation the row pair sums
are inner products of conditional rays by Alice completeness. The
transpose uses the same phase symbols as the original entries.

For rows $i,h$ and a column $c$ positive on both rows write
$\delta_c=\theta_{ic}-\theta_{hc}$. Consider
$$
 \sum_{c\in y} K_{ic}\overline{K_{hc}}=a_i^\dagger G a_h .
$$
It is independent of $y$. Each term that occurs is nonzero.

* **match.** If two inputs contribute just one term each, at $d,c$,
  the terms are equal. Thus $\delta_d-\delta_c=0$.
* **cancel.** If one input has no terms and another has just two at
  $d,c$, the two terms are opposite. Thus $\delta_d-\delta_c=1$.
* **parallel.** If the two rows both vanish on the same two columns
  with different support, those columns correspond to independent
  vectors. Both row rays lie on their common perpendicular. Their
  ratios are constant on positive entries, giving
  $\delta_d-\delta_c=0$ at any two common neighbours.
* **triple.** Suppose three rows $T$ with pairwise different supports
  vanish at a single common column. The three row vectors lie in a
  two-dimensional subspace, and every two are independent. There are
  nonzero coefficients $\lambda_i$ with
  $\sum_{i\in T}\lambda_i K_{ic}=0$ for **all** columns $c$.
  Use one set of auxiliary phases $\phi_{T,i}=\arg(\lambda_i)/\pi$
  per oriented triple, including when there are several possible
  common-zero witnesses. At any column positive on exactly two rows
  $u,v$ of the triple,
  $$
   \theta_{uc}-\theta_{vc}+\phi_{T,u}-\phi_{T,v}=1 .
  $$

All equations are modulo two. The rank arguments use ordinary
nonproportionality, certified by one different support entry. A triple
with coincident support rows is skipped. No assertion that equal
supports imply equal rays is needed.

## A replayable conflict

An integer combination of these equations whose left side vanishes
identically and whose right side is odd would assert $0=1$ modulo
two. This excludes complex amplitudes of **any** nonzero magnitudes.
The discovery routine eliminates a pivot only when its coefficient is
$1$ or $-1$. In particular it never divides a congruence by two. It
may miss contradictions. A surviving table remains undecided.

A witness is a list of integer multipliers and rules. A rule lists its
name, a transpose bit, and four indices in that orientation. For the
first three rules these are row pair $i,h$ and column pair $d,c$. For
the fourth these are three rows and the test column. The checker
reconstructs each equation from the support and sums it using exact
integers. It tracks a sufficient set of entries for every premise,
including one explicit zero per missing term, any common-zero witnesses
and an entry distinguishing each required pair. A replay on a different
completion with the tracked entries unchanged could use those very same
witnesses.

[The feedback search](hunt.py) negates the conjunction of tracked entries
in one SAT clause. A guard covers the active profile on both sides.
This ensures an unassigned slot cannot introduce a new term into
a sum without disabling the clause. A phase cut does not exclude all
patterns obtained by adding zeros, since a positive entry can be essential.

The three finite-field supports from [Round 43](../round43/bench/README.md)
all pass the original rank and Gram screens. All three have exact phase
contradictions. The positive Cabello and tetrahedral controls have none.
The latter has a genuinely complex realization with nonscalar marginal.

## Stronger certificates using only the forbidden pairs

We extended the [Round 16 Gram](../round16/bell/PROOF.md) and
[Round 17 conditional Gram](../round17/conditional/PROOF.md)
constructions to arbitrary slot-count profiles. The checker [loss.py](loss.py)
takes a forbidden set $Z$ indexed in row-major order. Let
$L=\sum_{(i,j)\in Z}p_{ij}$ over all input pairs. A strictly positive
lower bound also rules out every support with more zeros on those same
labels. These certificates hold for arbitrary finite-dimensional quantum
strategies, mixed states and finite POVMs. Divide the sum by the number
of question pairs to obtain uniform-input loss.

Purify the state and dilate the local POVMs to local projectors. A shared
dilation space suffices by using the fixed initial ancilla and an
input-dependent isometry extended to a unitary, with zero effects added
as necessary. The probabilities are unchanged. For a party having $m$
inputs keep the state vector and all but the last outcome vector of
each input. Use coefficient $e_0$ for the state, a fresh unit vector
for each retained outcome, and $e_0$ minus the sum of the retained
coefficients of that input for its last outcome. Denote the coefficients
by $s_i$. This identity follows from completeness.

**Joint Gram matrix.** Use both parties' outcome vectors in a single
real Gram matrix $M$ by taking real parts of inner products. It is PSD,
has $M_{00}=1$, and has trace at most $1+m+n$ because the squared norms
of one setting sum to one. Distinct outcomes of an input are orthogonal.
Cross-party forms are nonnegative probabilities. For an integer
denominator $D>0$, multipliers $y$ for the normalization and
orthogonalities, nonnegative $z$ for cross probabilities, and $t\ge0$,
verify positive definiteness of the matrix of twice the linear form
$$
 D L + y_0 M_{00}+\sum_{i<h\text{ in one input}} y_{ih}s_i^\mathsf T M s_h
       -\sum_{i,j} z_{ij}p_{ij} + t\,\mathrm{tr}(M).
$$
Pairing this matrix with $M$ implies $L\ge(-y_0-(1+m+n)t)/D$.

**Conditional matrices.** Choose a party with $m$ inputs as the Gram
side. The other side has $n$ inputs. For its every outcome $j$, insert
that outcome's projector between vectors of the Gram side to form a
real PSD block $M_j$. Orthogonalities within the Gram side remain
zero by commutation. The sums $S_y=\sum_{j\in y}M_j$ are identical
with $(S_0)_{00}=1$. One has $p_{ij}=s_i^\mathsf T M_j e_0$ and
$\sum_j\mathrm{tr}(M_j)\le n(1+m)$. Test the coefficient matrix of
each block in twice the form
$$
 D L + y(S_0)_{00} +\sum_{u>0}\langle C_u,S_u-S_0\rangle
 +\sum_j\sum_{i<h\text{ in one input}} h_{jih}s_i^\mathsf T M_j s_h
 +t\sum_j\mathrm{tr}(M_j).
$$
Here $C_u$ are symmetric integer matrices and $t\ge0$. Positive
definiteness gives $L\ge(-y-n(1+m)t)/D$. The transpose option switches
the two profiles and remaps every forbidden entry.

All matrix checks use fraction-free elimination with strictly positive
pivots and exact divisions. [dual.py](dual.py) and
[conditional.py](conditional.py) use floating-point optimization only to
suggest multipliers. Their solver status has no role in acceptance.
The two initial archives index records by collection filename and
zero-based sample number. Feedback logs carry each certificate beside
its support. [verify.py](verify.py) replays them without a SAT, SMT or
semidefinite solver.
