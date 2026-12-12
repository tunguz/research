# Every classically impossible weakening has a positive quantum loss

Let a game retain any subset of the 66 forbidden joint outcomes of the round-sixteen 5×6 finite-field template. If it has no perfect deterministic strategy, every complex quantum strategy has a sum of forbidden joint probabilities at least **1,311/131,072**. Under uniformly random questions its loss probability is at least **437/1,310,720**. These lower bounds hold in arbitrary dimension, for arbitrary shared states and local POVMs. They also hold in the commuting-operator model. [Original template](../../round16/lift/PROOF.md) · [Class census](../cores/PROOF.md)

The finite set of forbidden outcomes in any such game contains an inclusion-minimal subset still excluding every deterministic strategy. The exhaustive census gives 23,705 such subsets, in 5,939 relabelling classes. Each representative has its own integer certificate. Relabelling preserves the sum of forbidden probabilities, and adding forbidden outcomes can only increase it. [Certificates](certificates.json.gz) · [Exact results](results.json)

## Conditional Gram matrices

Denote one party's projectors by $A_{ia}$, with $n$ settings and three outcomes at each, and the opposite party's effects by $B_{jb}$, with $m$ settings. Operators on different parties commute. Write $v_0=\psi$, $v_{2i+1}=A_{i0}\psi$, $v_{2i+2}=A_{i1}\psi$ for a unit state vector and $0\le i<n$. The real, symmetric matrices
$$
(M_{jb})_{uv}=\operatorname{Re}\langle v_u,B_{jb}v_v\rangle
$$
are positive semidefinite since $B_{jb}\succeq0$. Their sums over $b$ equal the same Gram matrix $G$ for every $j$, with $G_{00}=1$. Put $s_{i0}=e_{2i+1}$, $s_{i1}=e_{2i+2}$ and $s_{i2}=e_0-s_{i0}-s_{i1}$. Then
$$
s_{ia}^{T}M_{jb}s_{ia'}=0\quad(a\ne a'),\qquad
s_{ia}^{T}M_{jb}e_0=p(a,b\mid i,j).
$$
These identities use orthogonality of the three projectors at one setting and commutation with $B_{jb}$. Each pair $A_{i0},A_{i1}$ has sum at most the identity. Consequently $\operatorname{tr}G\le n+1$ and $\sum_{j,b}\operatorname{tr}M_{jb}\le m(n+1)$, which gives 36 on Alice's side and 35 on Bob's.

To see directly why arbitrary local POVMs are covered, start with effects $E_{ia}$ in place of $A_{ia}$ on a shared Hilbert space $H$. For each $i$, the isometry $V_i:H\to H^3$ sending $v$ to $(\sqrt{E_{ia}}v)_a$ intertwines every commuting opposite effect with its threefold direct sum. On the common extension $H\oplus H^3$ take
$$
U_i=\begin{pmatrix}0&V_i^*\\ V_i&I-V_iV_i^*\end{pmatrix}.
$$
This self-adjoint unitary commutes with each fourfold opposite effect. Take the three coordinate projections on $H^3$, assigning the extra summand $H$ to outcome zero, and conjugate these three projections by $U_i$. Their compressions to the first $H$ are precisely $E_{ia}$, so the state $(\psi,0)$ preserves all the cross probabilities. The same Gram calculation holds for mixed states by linearity or purification.

## Reading an integer certificate

For a particular representative, write $L$ for the sum of its forbidden probabilities computed from the chosen party's blocks. Each stored record contains the party, a positive denominator $D$, a nonnegative diagonal shift $t$, an integer normalization multiplier $y$, and lists of integer common-Gram and orthogonality multipliers. Form the linear expression
$$
D L+yG_{00}+t\sum_{jb}\operatorname{tr}M_{jb}
+\sum_{j>0}\langle C_j,\sum_b M_{jb}-\sum_b M_{0b}\rangle
+\sum_{i,a>a',j,b} h_{iaa'jb}\,s_{ia}^{T}M_{jb}s_{ia'}.
$$
The checker builds twice the symmetric coefficient matrix of each $M_{jb}$ in this expression. It verifies positive definiteness of all 106,308 coefficient matrices with fraction-free integer elimination. In 5,741 records it conditions Alice’s Gram matrices on Bob’s outcomes, and in 198 it exchanges their roles. Pairing these matrices with the positive semidefinite blocks gives a nonnegative expression. The final two sums vanish and $G_{00}=1$, hence $L\ge(-y-tm(n+1))/D$. The archived uniform bound is the smallest of the 5,939 rational bounds. These certificates do not determine the optimal quantum value.

Replay with `python3 -B verify.py` from this directory. The verifier uses the Python standard library. The optional discovery script uses NumPy, SciPy, CVXPY and Clarabel to obtain candidate duals. The archived search requested a floor of 1/100. To repeat discovery, run `python3 discover.py <empty-output-directory> --floor 1/100`. Exact replay checks the rounded integers independently of solver status or tolerance. [Verifier](verify.py) · [Discovery script](discover.py)
