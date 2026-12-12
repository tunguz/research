# A projector neighbourhood allowing the four bases to move out of their planes

Start at the Round 24 mixed-tilt point with slopes $(2/5,9/10)$ and $(1/2,3/4)$ and azimuth parameters $3/5,1/2$. Both relative phase orientations are included. Match each outcome of each of the four actual qutrit projective bases to its nominal outcome after a common unitary alignment. If every matched pair of rank-one projectors has operator distance at most **$1/50$**, the configuration admits a surviving word at every shared state for any finite fifth Alice POVM and any finite family of Bob POVMs. The two occurrences of either nominal anchor may move apart. [Point and phase conventions](../../round24/interior/PROOF.md)

## A linear obstruction in the full marginal

Refine the fifth measurement into $\omega_bP_{x_b}$ with unit rays, so $\sum_b\omega_bP_{x_b}=I$. For a partial word $W$, suppose each fifth completion is excludable. The conditional Bob operators give a decomposition of the same trace-one marginal $G$ on the five selected perpendiculars. Write the summands as $F_{b,k}$ with label $k$ ranging over the five slots. Each $F_{b,k}$ is positive semidefinite. Tensor the decomposition with $\omega_bP_{\bar x_b}$ and sum over $b$. This expresses $I\otimes G$ as a sum of positive operators $V_k=\sum_b\omega_bP_{\bar x_b}\otimes F_{b,k}$. Each is separable. In particular $V_k$ stays positive under transpose on its input factor or its output factor. [Conditional word decomposition](../../round16/planes/PROOF.md)

For the fifth slot, $F_{b,5}x_b=0$. Its lifted contribution is supported on $\Omega^\perp$ for $\Omega=\sum_{i=0}^2|i,i\rangle$, since $\langle\Omega\mid\bar x_b\otimes y\rangle=x_b^*y$. Each word carries a Hermitian form $H_W$ on nine coordinates. Its fifth-slot certificate checks $J\succeq0$ and the positivity of $H_W-J^{\Gamma_{\rm out}}$ on $\Omega^\perp$. The trace pairing of $H_W$ with $V_5$ is therefore nonnegative.

## One inequality for the whole projector ball

For an earlier slot let $P$ be its nominal ray projector and $P'$ its actual projector. Every vector $z$ in $\mathbb C^3\otimes\ker P'$ satisfies
$$
 \langle z,(I\otimes P)z\rangle=\|(I\otimes P)z\|^2
 \le \|P-P'\|_{\rm op}^2\|z\|^2.
$$
The old contribution $V_k$ is supported on this subspace. For $\delta=1/50$ the verifier checks a separate $K\succeq0$ and scalar $b\ge0$ for each selected label, with
$$
 H_W-K^{\Gamma_{\rm in}}+b\left((I\otimes P)/\delta^2-I\right)\succ0 .
$$
The term multiplied by $b$ has nonpositive expectation on the actual support. Also $\operatorname{tr}(K^{\Gamma_{\rm in}}V_k)=\operatorname{tr}(K V_k^{\Gamma_{\rm in}})\ge0$. Together these give $\operatorname{tr}(H_W V_k)\ge0$. A repeated nominal label uses the same inequality separately for each occurrence.

Summing the slot inequalities for each word gives $\operatorname{tr}(H_W(I\otimes G))\ge0$. The final check is $-\sum_W \operatorname{Tr}_{\rm in}H_W\succ0$. This contradicts the word inequalities for every positive semidefinite trace-one $G$, including singular and complex non-diagonal marginals.

## Exact replay

The two archives each contain seven partial words. The program reconstructs the nominal rays as Gaussian integers, checks each basis, clears the positive projector and radius denominators, and uses leading principal minors for the Hermitian matrix signs. The two orientation choices account for both signed phase patterns up to simultaneous complex conjugation. Run `python3 -B verify.py` from this directory. [Verifier](verify.py) · [Same orientation](same.json.gz) · [Opposite orientation](opposite.json.gz)
