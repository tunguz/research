# Round 29 — A repeated ray as a marginal eigenvector

**Every viable marginal on this branch has condition number strictly below four. Every nonzero effect of Alice’s fifth measurement must have rank one.** The coherence has a certified gap above zero and its squared relative value is strictly below $3/40$.

Let $u,v$ be the two perpendicular repeated rays and $w$ their common perpendicular. Two old bases contain each repeated ray. Choose labels so that $v$ is an eigenray of the trace-one Alice marginal $G$. The four companion bases are arbitrary, as are the fifth finite POVM and Bob’s finite POVMs. All exclusions apply to mixed and pure shared states and in particular to eight Bob settings.

## The remaining marginal ranges

| Quantity | Necessary condition |
|---|---|
| Repeated eigenvalue | $7/50<G_{vv}<6/19$. [Population proof](marginal/PROOF.md) |
| Entire spectrum | $\lambda_{\max}(G)/\lambda_{\min}(G)<4$, and every trace-one eigenvalue exceeds $7/50$. [Joint scale test](marginal/PROOF.md) |
| Eigenvalues $\lambda_-\le\lambda_+$ of the $(u,w)$ block | $1/3<\lambda_-/\lambda_+<8/9$. If $v$ carries a least eigenvalue, the lower bound improves to $3/8$. [Lower ratio bound](marginal/PROOF.md) · [Other endpoints](spectrum/PROOF.md) |
| Orientation of the larger block eigenray | Its squared overlap $p$ with $u$ is below both $1/4$ and $G_{vv}/(3\lambda_+)$, so its angle to $w$ is less than $30^\circ$. This eigenray carries the largest eigenvalue of $G$. [Angular proof](spectrum/PROOF.md) |
| Squared relative coherence $\tau=\lvert G_{uw}\rvert^2/(G_{uu}G_{ww})$ | $21/352000<\tau<3/40$. The underlying lower bound is $\lvert G_{uw}\rvert/G_{ww}>3/400$. Round 28 had $0<\tau<101/1000$. [Lower bound](disks/PROOF.md) · [Joint upper bound](marginal/PROOF.md) |

The lower coherence bound uses both companion planes at the same fifth outcome and covers 646 closed cells. The spectral and upper coherence tests use the slopes allowed in one plane to choose a Hermitian witness in the other. The angular calculation checks both unrestricted qubit bases against a common witness, and the joint verifier checks the scale against the same marginal. The proof also gives a separate upper coherence test based on POVM completeness and a secant inequality for the fifth outcomes. [Fifth-outcome proof](coherence/HIGH.md)

## An exclusion inside these bounds

The trace-one marginal
$$
 \frac1{357}\begin{pmatrix}106&0&16\\0&85&0\\16&0&166\end{pmatrix}
$$
satisfies the scalar bounds above and is nevertheless excluded for **every choice** of the four companion bases. Its three eigenvalues are proportional to $85,102,170$. The exclusion persists on a closed box. Scale $G_{vv}=85$ and vary $G_{uu}$, $G_{ww}$ and $|G_{uw}|$ independently by $1/10$ about $106,166,16$, respectively. There is also a spectral box. With $G_{vv}=85$ fixed, the two block eigenvalues may vary independently by $1/10$ about $102$ and $170$. Every orientation with $p\ge9801/169801$ (about $0.05772$) is excluded throughout this box. The coordinate and spectral checks together cover 154,020 closed pairs of companion-axis patches. [Interior proof and exact certificate](spectrum/INTERIOR.md)

At the exact spectrum $(5,6,10)/21$ with $v$ carrying $5/21$, the disk test also excludes $0\le p\le33/5000$. Therefore the only tilt left by these two certificates is $33/5000<p<9801/169801$. This corresponds to an angle of about $4.66^\circ$ to $13.90^\circ$ between the top eigenray and $w$. [Low-tilt verifier](disks/local.py) · [High-tilt verifier](spectrum/interior.py)

## Consequences for the fifth measurement

The identity $G_{vw}=0$ makes a family of off-diagonal Hermitian witnesses have zero trace against the marginal. A marked fifth ray in $\operatorname{span}(v,w)$ lets one select the old word so that all positive summands together would annihilate $v$. The endpoint $w$ is excluded by the common-perpendicular theorem. Every subspace of dimension at least two meets this plane, so **even one fifth effect of rank two or three excludes the entire branch**. For rank-one effects the quantitative version requires $|u^*f|>1/1000$ at each unit outcome ray $f$. In particular, if Alice’s fifth measurement has three nonzero outcomes, it must be an orthonormal basis. [Fifth-plane proof](fifth/PROOF.md)

A fifth support ray in the complementary $(u,w)$ plane must have its off-diagonal projector entry opposite in phase to $G_{uw}$. A fifth direction within projector distance $1/236$ of the larger block eigenray is excluded at every companion geometry. Separately, a marked fifth direction within $1/1000$ of $w$ excludes even marginals outside the repeated-eigenray branch. [Complementary-plane proof](fifth/COHERENT.md) · [Unrestricted marked-perpendicular proof](coherence/MARKED.md)

The remaining question on this branch concerns rank-one fifth POVMs, nonzero intermediate coherence, and spectra and eigenvectors meeting the joint restrictions. The full perpendicular type-3 case and the unrestricted $5\times8$ problem remain open.

From the project directory run `bash round29/verify_all.sh`. It checks the digests and runs the exact rational and integer verifiers with standard-library Python. [Combined replay](verify_all.sh) · [Digests](SHA256SUMS)
