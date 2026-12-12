# Positive quantum loss for the full finite patterns

The finite zero patterns found in the cyclic census cannot occur as perfect complex quantum strategies, in any local dimension, with any shared state or finite POVMs. For each predicate the loss below is the **sum** of its forbidden joint probabilities over all input pairs. Divide by the number of input pairs for uniform-input loss.

| Finite model | Inclusion-minimal covers tested | Certified lower bound on the sum |
|---|---:|---:|
| $\mathbb F_{25}$, $5\times6$ | 5 | 0.244869570 |
| $\mathbb F_{25}$, $5\times7$ | 490 | 0.076624079 |
| $\mathbb F_{25}$, $5\times8$ | 8,660 | 0.071426941 |
| $\mathbb F_9$, $5\times6$ norm-zero twist | 1 exhibited pattern | 0.087955751 |
| $\mathbb F_9$, $5\times6$ norm-one twist | 1 exhibited pattern | 0.052199523 |

For $\mathbb F_{25}$ the displayed bound is the weakest verified bound over the given row for one Alice representative. Relabellings transfer it to the whole winning cyclic class. Any nonminimal cover contains a minimal cover. Satisfying its full zero list would satisfy the list on that subcover. Thus every full finite predicate from the cyclic search below 45 has been excluded. Deleting individual forbidden entries can change the game. The separate weakening analysis covers the six-setting template under its stated hypotheses. [Exact bounds](results.json) · [Minimal finite covers](../symmetry25/PROOF.md) · [Weakened predicates](../lift/PROOF.md)

## The moment inequality

Purify a putative complex strategy and dilate the local POVMs to projective measurements on larger local spaces. Different inputs can share the same enlarged space and initial state. Write $e=\psi$ and use vectors $A_{ia}\psi$, $B_{jb}\psi$. Their real Gram matrix is positive semidefinite. For each setting retain only the vectors of outcomes zero and one, expressing the third as $e-v_0-v_1$. The resulting matrix $M$ has size $1+2(m+n)$. It satisfies:

- $\langle e,e\rangle=1$ and the three outcome vectors within each setting are mutually orthogonal.
- Every cross-party inner product is the corresponding nonnegative probability $p(a,b\mid i,j)$, since the operators act on different parties.
- $\operatorname{tr} M\le 1+m+n$. The squared norms of the three outcomes of any one measurement sum to one.

Write $A_j$ for the symmetric forms of the normalization and within-setting equations, with right sides $b_0=1$ and $b_j=0$ for $j>0$. Write $E_l$ for the cross-probability forms, and $C=\sum_{l\ \mathrm{forbidden}}E_l$. With $D=10^9$ the certificate supplies integers $y_j$, nonnegative integers $z_l$, and $s\ge0$ for which

$$
2D C+2\sum_j y_j A_j-2\sum_l z_l E_l+2sI
$$

is positive definite. Every doubled symmetric Gram form has integer entries. Fraction-free elimination checks strictly positive leading principal minors of this integer matrix. Pairing with $M$ gives

$$
\sum_{l\ \mathrm{forbidden}}p_l \ \ge\ 
\frac{-\sum_j y_j b_j-(1+m+n)s}{D} >0.
$$

The replay reconstructs the finite templates, the minimal-cover orbits, every matrix and every lower bound. Numerical optimization only proposes multipliers. Run `python3 -B verify_bell.py` from this directory. [Integer multipliers](duals.json.gz) · [Exact verifier](verify_bell.py) · [Optional numerical discovery](discover.py)
