# An overlap constraint coupling all four lists

Let $P_i$ be an independent draw of a rank-one projector from each of four finite ensembles in complex dimension three, all with the same mean $G$ of trace one. Assume $G$ is positive definite, as guaranteed in the [four-input application](../../round60/four/PROOF.md). All expectations below average over permutations of the four lists as well as the original independent draws. A numbered subscript on an expectation means to integrate only that list, with the other labels fixed. The results in this section need no blocking hypothesis.

Work in the real Hilbert space of traceless Hermitian matrices with inner product $\langle A,B\rangle=\operatorname{tr}(AB)$. Define
$$
 Z_i=\sqrt3(P_i-I/3),\quad M_i=\mathbb E_i Z_i Z_i^T,\quad
 D=3G-I,\quad d_i=\operatorname{tr}(D P_i).
$$
Here $Z_iZ_i^T$ is an outer product in an orthonormal basis of that real space. Use $y_{ij}=\langle Z_i,Z_j\rangle=3\operatorname{tr}(P_iP_j)-1$, so $\mathbb E_j y_{ij}=d_i$. Abbreviate
$$
 (a,b,c,d,e,f)=(y_{01},y_{02},y_{12},y_{23},y_{03},y_{13}),\qquad
 T_0=9\operatorname{Re}\operatorname{tr}(P_1P_2P_3).
$$
A letter $d$ without subscript is an edge variable. Write $v=\mathbb E a^2$.

## A sum of two conditional expectations

Fix the draws at 0 and 1 and consider
$$
 K=\mathbb E_2(y_{02}y_{12})+\mathbb E_3(y_{03}y_{13})
   =Z_0^T(M_2+M_3)Z_1.
$$
For any of the functions $F_0,\ldots,F_6$ below take their Gram matrix of expected products.
$$
 F_i=a^i\ \ (0\le i\le4),\quad F_5=(d_0+d_1)/2,\quad F_6=K .
$$
The first six functions and their products with $K$ can all be integrated using distinct labels. For $0\le i,j\le4$ this gives
$$
\begin{aligned}
 \mathbb E F_iF_j &= \mathbb E a^{i+j},&
 \mathbb E F_iF_5 &= \mathbb E a^i b,&
 \mathbb E F_iF_6 &= 2\mathbb E a^i b c,\\
 \mathbb E F_5^2 &= \tfrac12\mathbb E(b e+a d),&
 \mathbb E F_5 F_6 &=2\mathbb E b c e .
\end{aligned}
$$
For example, $\mathbb E b e=\mathbb E d_0^2$ and $\mathbb E a d=\mathbb E d_0d_1=(3\operatorname{tr}G^2-1)^2$. For the last entry
$$
 \mathbb E K^2=2(\mathbb E b c e f+L),\qquad
 L=\mathbb E\operatorname{tr}(M_0M_2M_1M_2).
$$
The two terms in the square with different integrated labels give the four-cycle. Each other term would need two independent draws from the **same** list, which accounts for $L$.

**Claim.** Either of the following upper bounds can replace $L$ in the last diagonal entry, preserving positive semidefiniteness.
$$
 \begin{aligned}
 L&\le v^2, \tag{1}\\
 3L&\le\mathbb E\!\left[
 a^2 T_0-a b-2 a c d+2 a b (T_0-1-f-d)\right]. \tag{2}
 \end{aligned}
$$
For a linear comparison with a known upper bound $v\le v_*$, use $v_* v$ in (1). The two versions of the enlarged Gram matrix can be used simultaneously. Every expression here uses unrestricted expectations before any word-dependent choice of a branch.

## The bound by the squared second moment

Write $B_{ij}=M_i^{1/2}M_jM_i^{1/2}$ and $p_{ij}=\operatorname{tr}B_{ij}$. In a uniform ordering of the four labels $L=\mathbb E\operatorname{tr}(B_{01} B_{02})\le\mathbb E p_{01} p_{02}$ by positivity. Group the six $p_{ij}$ into opposite pairs, with sums $s_1,s_2,s_3$. Their sum is $6v$. Each of the twelve unordered pairs of incident edges contributes once to $\sum_{i<j}s_i s_j$. Consequently
$$
 12L\le\sum_{i<j}s_i s_j\le (6v)^2/3 .
$$
This proves (1).

## The common marginal in the diagonal terms

Let $\mathcal H$ be the real self-adjoint operator on the traceless space defined by
$\langle U,\mathcal H V\rangle=3\operatorname{Re}\operatorname{tr}(GUV)$.
For traceless Hermitian $U$,
$$
 \langle U,M_i U\rangle=3\mathbb E_i(\operatorname{tr}P_i U)^2
 \le3\mathbb E_i\operatorname{tr}(P_i U^2)=\langle U,\mathcal H U\rangle.
$$
Set $N_i=\sum_{j\ne i} M_j$ and $R=\mathbb E\operatorname{tr}(B_{01}^2)$. We have $R\ge L$ by the squared distance between $B_{01}$ and $B_{02}$. Hence
$$
 9L\le3R+6L
 =\mathbb E\operatorname{tr}(M_0 N_0 M_0 N_0)
 \le\mathbb E\operatorname{tr}(M_0 N_0\mathcal H N_0)
 =\mathbb E\langle N_0 Z_0,\mathcal H N_0 Z_0\rangle .
$$
The inequality uses positivity of both $\mathcal H-M_0$ and $N_0M_0 N_0$. Expand the right side into three diagonal terms and six cross terms.

For a cross term use $M_1Z_0=\mathbb E_1 a Z_1$ and $M_2 Z_0=\mathbb E_2 b Z_2$. Direct expansion gives
$$
 \langle Z_1,\mathcal H Z_2\rangle
 =9\operatorname{Re}\operatorname{tr}(GP_1P_2)-1-d_1-d_2.
$$
Integrating list 3 therefore shows that the mean cross term equals $\mathbb E a b (T_0-1-f-d)$.

For the diagonal term at list 1 fix the draw at 0 and write $V=\mathbb E_1 a P_1$. Then $M_1 Z_0=\sqrt3(V-d_0 I/3)$, with $\operatorname{tr}V=d_0$. Thus
$$
 \langle M_1 Z_0,\mathcal H M_1 Z_0\rangle
 =9\operatorname{tr}(G V^2)-2d_0\operatorname{tr}((I+D)V)+d_0^2.
$$
To bound the first term, observe that
$$
 \operatorname{tr}(G V^2)\le\operatorname{tr}(G^2 V G^{-1} V)
 \le\mathbb E_1 a^2\operatorname{tr}(G^2P_1).
$$
Indeed in the eigenbasis of $G$ the difference in the first comparison is a sum over unordered pairs with eigenvalues $x,y$, each term equal to $|V_{xy}|^2 (x-y)^2(x+y)/(xy)$. For the second comparison, the block matrix with first row $(G,V)$ and second row $(V,\mathbb E_1 a^2P_1)$ is positive semidefinite by averaging the outer products of $(1,a)$ tensored with $P_1$. Its Schur complement gives $V G^{-1}V\preceq\mathbb E_1 a^2 P_1$.

The right side after multiplication by nine averages to $\mathbb E a^2 T_0$ by integrating lists 2 and 3. Also $\operatorname{tr}((I+D)V)=d_0+\mathbb E_1 a d_1$. The remaining terms therefore average to $-\mathbb E(a b+2 a c d)$, since the path of three edges integrates at its endpoints to a central edge times the two corresponding biases. Combining the three diagonal and six cross terms and dividing by three proves (2).

## Exact identity checks

Run `python3 -B identities.py` here. The checker expands the Gram entries with distinct or repeated integrated labels, the opposite-pair count, the diagonal and cross term coefficients, and the eigenvalue comparison. Positivity, independence and the operator inequalities above are analytic arguments. The checker can test their algebraic identities without evaluating any particular measurement.

## Including a conditional triangle

The same argument gives a larger matrix with thirteen rows. Let $X=a+1$, $T_i$ the scaled real triangular trace on the three labels other than $i$, and
$$
 W_{01}=27\operatorname{Re}\operatorname{tr}(P_0P_2P_1P_3).
$$
Condition on $P_0,P_1$ and write
$$
 m=\tfrac12(d_0+d_1),\qquad h=\mathbb E_2 T_3-X=\mathbb E_3 T_2-X.
$$
Take all the following functions as Gram vectors, in the indicated order.
$$
 a^i\ (0\le i\le4),\qquad
 a^i m\ (0\le i\le3),\qquad
 a^i h\ (0\le i\le2),\qquad K.
$$
Use the replacements
$$
 m_2=(b+c)/2,\quad m_3=(e+f)/2,\quad
 h_2=T_3-X,\quad h_3=T_2-X,\quad
 U=X(W_{01}-2T_3+X).
$$
For each entry multiply the corresponding expression in the upper triangle below by $a^{i+j}$ for the powers in its two row labels, with power zero for $K$. Then take the full expectation. Write $L_*$ for a polynomial whose expectation bounds $L$ by (1) or (2).
$$
 \begin{pmatrix}
 1&m_2&h_2&2bc\\
 &m_2m_3&m_2h_3&2bc m_3\\
 &&U&2bc h_3\\
 &&&2(a c d e+L_*)
 \end{pmatrix}.
$$
The four-cycle $a c d e$ and $b c e f$ have the same expectation by permutation. The mixed entries with $K$ use the fact that the two terms in $K$ exchange under the label swap $2\leftrightarrow3$. For the term $\mathbb E_2 b c$ the remaining conditional factor $m$ or $h$ uses only index 3, so the product is legitimate by conditional independence. The opposite term has the same expectation after permutation. This also works with any power of $a$ since that power is unchanged by the swap.

It remains to justify the entire $h$ block, whose entries use $U$ in place of $h^2$. For unit representatives $p,q$ at 0 and 1 put $x=p^*q$ and $w=p^*(3G)q$. Then
$$
 X=3|x|^2,\qquad \mathbb E_2 T_3=3\operatorname{Re}(\bar x w),
 \qquad \mathbb E_{2,3} W_{01}=3|w|^2.
$$
Consequently
$$
 \mathbb E_{2,3} U-h^2=9(\operatorname{Im}(\bar x w))^2\ge0.
$$
The difference of the two blocks is an average of this nonnegative quantity times the outer product of $(1,a,a^2)$, so it is positive semidefinite even though individual off-diagonal entries may decrease. Together with enlarging the last diagonal, this proves the claimed positive semidefiniteness. The argument also applies when $x=0$.

For (1), if $10^6 v_*$ is an integer, choosing $L_*=v_*a^2$ and scaling the entire matrix by $10^6$ clears all denominators. For (2), choose $L_*$ equal to one third of the displayed integrand there and scale by 12, clearing the factors $1/3$, $1/2$ and $1/4$. These positive scalings apply to both the seven-row and thirteen-row versions.

## Independent test of all 182 scaled entries

Run `python3 -B sample.py` to compare the two enlarged thirteen-row matrices in the [moment checker](../moments/verify.py) against a direct calculation from complex projectors. Use Schmidt amplitudes proportional to $(100,102,98)$, rotate the first two coordinate axes using a $(5,12,13)$ triangle and use the three Fourier-type bases $[\omega^{a i^2+b i}]_{i=0}^2$ for $a=0,1,2$, with $b$ ranging over the answers and $\omega$ a primitive cube root of unity. Conditional projectors are obtained by applying the Schmidt matrix to the selected columns and normalizing. The probabilities are the squared norms after applying that matrix to unit columns.

The test enumerates all 81 words in all 24 orders with exact arithmetic in $\mathbb Q(\sqrt{-3})$. It computes the conditional functions, the repeated-list contribution, the two enlargements and the imaginary correction directly. It independently evaluates the checker's polynomials on the same words and checks equality for every entry after dividing by its integer scale. This tests the implementation on one nonuniform example. The general bounds follow from the proof above.
