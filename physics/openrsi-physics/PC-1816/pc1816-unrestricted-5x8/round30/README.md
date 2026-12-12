# Round 30 — The remaining tilt interval at spectrum (5,6,10)/21

**The perpendicular type 3 configuration cannot realize a $5\times8$ game at any tilt when a repeated ray carries the smallest eigenvalue $5/21$ of this spectrum.** Both perpendicular repeated rays may play this role. The result covers arbitrary complex companion bases, any finite fifth Alice POVM, and any finite number of finite Bob measurements, for pure or mixed shared states with the stated marginal.

Let $v$ be the repeated eigenray, $u$ the other repeated ray and $w$ their common perpendicular. Write $p$ for the squared overlap of $u$ with the $10/21$ eigenray, $\theta$ for that eigenray’s angle to $w$, and $\beta=\tan\theta$. Then $p=\sin^2\theta=\beta^2/(1+\beta^2)$. Round 29 left $33/5000<p<9801/169801$, or approximately $4.66^\circ<\theta<13.90^\circ$.

| Closed part of the proof | Certificate |
|---|---|
| $0\le p\le33/5000$ | Round 29 two-plane disk bound. [Proof](../round29/disks/local.md) |
| $33/5000\le p\le2/125$ | Two-plane restrictions on each possible fifth ray, then 51 separating planes. [Low-tilt proof](fifth/PROOF.md) |
| $127/1000\le\beta\le7/40$ | A common affine bound on the fifth outcomes for each pair of old axes. Five intervals cover 345,654 closed pairs of old-axis patches. [Middle-tilt proof](cover/PROOF.md) |
| $7/40\le\beta\le121/500$ | Archived families of Hermitian witnesses and an independent closed cover of the two old axes. [Upper-band proof and exact replay](axes/COMBINED.md) |
| $121/500\le\beta\le99/400$ | The summed trace inequality alone excludes all companion bases. [Upper-tilt proof](axes/TRACE.md) |
| $9801/169801\le p\le1$ | Round 29 angular and spectral certificates. [Proof](../round29/spectrum/INTERIOR.md) |

The low and middle certificates overlap since $p(127/1000)=16129/1016129<2/125$. The upper certificate ends at $p(99/400)=9801/169801$, exactly where the previous exclusion begins. All internal endpoints are included.

The middle proof uses a constraint lost by summing the fifth-outcome tests one at a time. Every projected fifth outcome has a **unit** Bloch vector $F$. With the weights given by POVM completeness, $\mathbb E F=0$ and the mean ratio of repeated-ray population to projected population is $1/2$. For each pair of companion bases, the verifier can choose different Hermitian witnesses at different $F$. They prove that the population ratio exceeds the same affine function $1/2+q\cdot F$ over the whole sphere, contradicting its prescribed mean. This permits exclusions where a single averaged trace witness has insufficient margin. [Derivation](disks/FIFTH.md)

From the project directory run `bash round30/verify_all.sh`. The replay checks the file digests, executes the new verifiers and the two Round 29 endpoint proofs, and checks the exact joins. It uses standard-library Python and a Clang or GCC C++17 compiler with signed 128-bit integer support. The unrestricted $5\times8$ problem and the other marginal assignments on the perpendicular type 3 profile remain open. [Combined replay](verify_all.sh)
