# Round 26 — Three geometric exclusions and an excluded marginal family

**Reflection symmetry closes a full tilt square in the perpendicular type-3 profile.** In each plane the two nearer rays can have opposite azimuths and equal slope anywhere from zero to one. The first plane's slope and the second plane's slope vary independently. The exclusion extends to unequal slopes and complex phases. Two other all-state results allow every orientation in the opposite companion plane. A fourth theorem excludes all marginals axisymmetric about the common perpendicular for *every* geometry in the profile.

The first four Alice settings are projective qutrit bases. Two share $u$ and two share $v$, with $u\perp v$. Write $w$ for their common perpendicular. In a basis through one anchor, write the nearer companion as $h+r e^{i\phi}w$ before normalization, where $h$ is the other anchor and $0\le r\le1$. At $r=1$ either ray can serve as nearer companion. Each theorem allows any finite fifth Alice POVM and any finite collection of finite Bob POVMs. The obstruction gives a surviving deterministic Alice word. For each Bob input there is an outcome compatible with every choice in that word, so any game won perfectly by the quantum strategy also has a perfect classical strategy.

| Sufficient condition for exclusion | Scope |
|---|---|
| In each plane the two slopes differ by at most $1/50$, and the smaller separation $\alpha$ of their oriented nearer-ray azimuths satisfies $\tan((\pi-\alpha)/4)\le 1/20$. | Every shared state and both independent phase orientations. Both mean slopes are unrestricted. |
| Any one of the four slopes is at most $1/1000$. | Every shared state, all three other slopes and both azimuths. |
| In either plane the angle $\Delta$ between the two full, **unoriented qubit Bloch axes** satisfies $\tan(\Delta/4)\le 3/203$. | Every shared state, every tilt of the midpoint axis and both bases in the other plane. |
| The Alice marginal is $G=\operatorname{diag}(a,a,1-2a)$ in the $(u,v,w)$ frame, $0\le a\le1/2$. | All four slopes and both azimuths, including arbitrary complex companions. |

## Opposed azimuths

The first condition permits both azimuth separations to range independently from approximately 168.55 degrees to $180^\circ$. It includes the interior point with all four slopes $1/\sqrt3$. The proof uses a common two-copy moment of the fifth measurement. Every selected old-slot term remains positive after transposing the output. Testing that property separately at each slot, then averaging the transformed strategies over sign changes of the anchors, gives the contradiction. 29 integer certificates cover all 10,000 closed mean-slope cells. Independently moving each of the first four bases by matched projector distance $10^{-6}$ preserves the exclusion. [Proof and integer matrices](mirror/PROOF.md)

## One near-coordinate or nearly coincident pair

A single near-coordinate basis suffices even when the other three companions have arbitrary phases. The second geometric test permits a full-axis separation of about 3.39 degrees in one plane. Here $\alpha$ measures azimuth around the coordinate axis and $\Delta$ compares the full qubit bases after matching outcomes. The latter exclusion also permits independent matched projector perturbations of $10^{-6}$ on the four bases. [Near-coordinate proof](face/PROOF.md) · [Nearly coincident bases](coalescence/PROOF.md)

At exact coincidence the duplicated Alice setting can be dropped. In particular, a four-setting arrangement is excluded whenever two projective bases share $v$, a third projective basis contains a ray perpendicular to $v$, and the fourth measurement is any finite POVM. [Corollary and explicit complex example](coalescence/PROOF.md)

## Marginals across the entire geometry

The axisymmetric exclusion follows by combining two-plane and one-plane inequalities for the same marginal and averaging the per-ray constraints over the fifth POVM. After treating the singular endpoints and the scalar tails analytically, the exact verifier covers the interval $3/8\le x\le9/10$ in the parametrization $G\propto\operatorname{diag}(x,x,1)$. Compactness gives a positive uniform distance from this whole segment to the viable marginals, with its numerical size undetermined. For a general marginal, if the more populated anchor $e$ has $g_e\ge5g_w/6$, viability requires $|G_{ew}|>g_e/10000$. [Proof, interval inequalities and verifier](eight/PROOF.md)

The remaining perpendicular type-3 geometries with asymmetric marginals and the unrestricted $5\times8$ problem remain open. The combined replay uses Python's standard library and verifies the archived file hashes before checking every matrix sign and cover. From the project directory run `bash round26/verify_all.sh`. [Combined replay](verify_all.sh) · [File digests](SHA256SUMS)
