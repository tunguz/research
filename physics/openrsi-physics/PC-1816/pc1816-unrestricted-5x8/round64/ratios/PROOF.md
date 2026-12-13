# Propagating double-hit ratios

Use the [joint amplitudes](../../round63/joint/PROOF.md) on the four-outcome problem. Rows and columns include both input and answer. In the phase convention of Round 63,
$$
 K_{ij}=\sqrt{t_i s_j}\,a_i^* S b_j,\quad S=\sqrt G>0,\quad
 d_i=\sqrt{1-t_i},\quad e_j=\sqrt{1-s_j}.
$$
Here $t,s$ are positive physical effect traces and each four-slot measurement resolves the identity. The common state, kernel equations and nonrepetition used below are necessary in a counterexample by [Round 60](../../round60/four/PROOF.md) and [Round 61](../../round61/slots/FILTER.md). All conclusions concern four distinct directions at each input after merging. Within either party, any two directions in the whole table are distinct. Rectangular submatrices made of whole input blocks inherit these properties.

## Four sources of cancellation

1. **Kernel ratios.** On one opposite input, $\sum_j K_{ij}e_j=0$. If a row has two hits there, write $j,k$ for its two nonzero slots. Then
$$
 \frac{K_{ij}}{K_{ik}}=-\frac{e_k}{e_j}.
$$
Both kernel entries are positive. If one were zero the other would be zero too, impossible because the kernel of a four-slot frame with distinct directions and positive weights has at least three nonzero entries. A relation with two entries would identify parallel columns. If another row forces a unique reply there, the coefficient of that reply is zero and can be omitted for every row before applying the two-term test. The transposed rule uses $d$.
2. **Gram products.** For fixed $i,k$, $\sum_{j\in Y}K_{ij}\overline{K_{kj}}$ is independent of $Y$. Subtract two such sums. Two remaining terms give an exact equality or an exact minus sign between amplitude products, as in [Round 63](../../round63/joint/PROOF.md#exact-cancellation-tests-on-partial-supports). Equalities of moduli are retained along with the phases.
3. **Three dependent rows.** If three rows hit one column, their three weighted physical vectors lie in a plane. Since no two are parallel there is one relation up to scale, with three nonzero complex coefficients $c_i$. Use the coefficients for the rows of $K$, conjugating the vector relation if necessary. Then $\sum_{i\in T} c_i K_{ij}=0$ for **every** column $j$. A further hit by one of the three gives $K_{kj}/K_{lj}=-c_l/c_k$ whenever the two displayed entries remain. In an eight-row square every triple includes a double hit within a block. Its other row can transfer that relation to the second input. The same rule applies to columns.
4. **Longer sums.** If all remaining terms in a required zero sum have the same phase, strictly positive moduli make the sum impossible. If two terms are forced to have equal modulus and opposite phase, delete both. Then reapply the previous rules to any shorter sum.

[The checker](propagate.py) works on partial supports. A zero is a hit, a one is a required nonzero, and a question mark leaves the amplitude free. It only uses equations whose contributing terms are determined, except that known zero coefficients and products with a known zero factor can always be dropped. A support passing the tests is undecided.

## Why the integer elimination is sound

For a nonzero unknown $z$, use phase $\arg(z)/\pi$ modulo two and log modulus $\log|z|$. Neither is evaluated numerically. A product is represented by two sparse integer exponent vectors, with conjugation reversing the phase exponent only. In the kernel gauge negative signs add one half-turn. Positive kernel coefficients have log-modulus variables but no phase variables.

A two-term cancellation gives an integer phase congruence and a homogeneous log-modulus equation. The code uses integral Euclidean row operations, including exchanging a pivot with a smaller coefficient. Each subtraction records a consequence. A zero left side with right side one in the phase system is impossible. In particular no congruence is divided by a nonunit. For longer sums, terms are reduced by the same relations. Identical residues certify equality. Differing residues need not certify inequality. Terms cancel only when **both** the equal magnitude and the opposite sign are certified. Every further pass either uses a newly shortened relation or stops. This test does not claim to exhaust nonlinear consequences.

## A contradiction around four blocks

The [partial square](loop.json) uses two inputs on each side. All unspecified amplitudes and all physical weights can vary. Number rows and columns from zero and abbreviate the phase of $K_{ij}$ in half-turns by $p_{ij}$. Each ordered pair below gives a difference equal to one modulo two by the kernel equations.
$$
 (04,05),\ (16,14),\ (45,46),\ (10,00),\
 (05,25),\ (36,16),\ (27,37).
$$
The Gram equations yield
$$
\begin{aligned}
 p_{00}-p_{10}+p_{14}-p_{04}&=0,\\
 p_{76}-p_{36}+p_{37}-p_{77}&=1,\\
 p_{46}-p_{45}+p_{75}-p_{76}&=1,\\
 p_{25}-p_{27}+p_{77}-p_{75}&=0 .
\end{aligned}
$$
For example rows 3 and 7 have no common reply in the first column group and just columns 6 and 7 in the second. Adding all eleven equations cancels every phase on the left. The right side is nine half-turns, giving $0=1$ modulo two.

[verify.py](verify.py) checks the support of each of the eleven equations directly before checking the contradiction with the general propagator. It also checks the two earlier sign examples and the irredundancy of the fixed entries for the kernel and two-term Gram test alone. It also verifies a feasible complex control across all sixteen blocks. The control starts from the cyclic difference matrix of order four, of rank three with all-ones kernel, and applies rational complex unitaries fixing that kernel on both sides. It checks physical realization by the Round 63 equations, pairwise distinctness on each side and survival of fourteen kernel ratios. The control is for the amplitude identities and makes no game claim.
