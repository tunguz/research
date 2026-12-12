# Three-word all-state exclusions for two reference geometries

At the Gaussian-integer realization used for the perpendicular-pair rank calculation in Round 21 (seed 45791, defining triple $(0,6,7)$), three words cannot all have positive conditional decompositions at a common trace-one marginal. **Every shared state and any finite number of Bob settings are excluded throughout the closed projector neighbourhood of radius $67/500$.** The distance is the maximum operator-norm displacement between matched Alice projectors after alignment. Each occurrence can move separately, including the two pairs of repeated rays. [Realization chart](../../round21/strata/PROOF.md) · [Words and integer forms](reference.json) · [Exact replay](reference.py)

For the exact Alice rays used in the independent candidate-spectrum test, another three-word certificate gives the same all-state conclusion on the closed projector neighbourhood of radius **$23/200$**. In particular every marginal eigenbasis is excluded at the geometry where 335 candidate spectra were reconstructed. [Spectrum-test rays](../spectra/example.json) · [Second three-word certificate](spectrum_words.json)

The verifier reconstructs all 13 Round 21 reference rays and checks their entire coplanarity profile against the census closure. In the original census labels the words are $(3,4,1,1,11)$, $(2,5,6,8,10)$ and $(0,0,7,9,12)$. For word $j$ the archive stores a Gaussian-integer Hermitian form with real diagonal entries followed by the real and imaginary parts of its upper entries in order $01,02,12$. Add $2I$ to each form to obtain $H_j$. For each selected nominal ray $a$, the checker evaluates the compression of $H_j$ on an orthogonal basis for $a^\perp$. Both leading principal minors are strictly positive. Another exact principal-minor test bounds the sum by $\sum_j H_j\prec-350882 I$. This already rules out a common positive marginal at the centre.

## Transporting each compression

Let a unit vector $y$ lie in the perpendicular plane of a perturbed selected ray. Its overlap with the normalized projection $z$ into the nominal perpendicular plane has squared magnitude at least $1-d^2$ for projector distance at most $d$, the certified radius for the chosen geometry. In particular, the projected vector is nonzero. Its nominal Hermitian expectation is nonnegative. Use strict spectral enclosures $-L I\prec H_j\prec U I$ and set $M=(H_j+LI)/(L+U)$. Define $p_s=s^*Ms$. Then $p_z\ge L/(L+U)$. By Cauchy–Schwarz applied separately to $M$ and $I-M$,
$$
 \sqrt{1-d^2}\ \le\ |z^*y|\ \le\ \sqrt{p_zp_y}+\sqrt{(1-p_z)(1-p_y)} .
$$
Putting $\theta_s=\arcsin\sqrt{p_s}$ gives $\theta_y\ge\theta_z-\arcsin d$. The replay checks $d^2\le L/(L+U)$ in every row. Taking the sine and squaring yields
$$
 y^*H_jy\ \ge\ -2d\sqrt{LU(1-d^2)}-(L-U)d^2 .
$$

| Word | $L$ | $U$ |
|---|---:|---:|
| $(3,4,1,1,11)$ | 764398 | 215921 |
| $(2,5,6,8,10)$ | 715729 | 230139 |
| $(0,0,7,9,12)$ | 693852 | 239983 |

If every word had an excluding measurement, each would give a decomposition of the same marginal $G$ into positive summands supported on its perturbed selected perpendicular planes. Each decomposition has total trace one. The three perturbed expectation losses therefore sum to at most $5480866191/15625<350882$ by integer square-root bounds. This contradicts $\operatorname{tr}(G\sum_j H_j)<-350882$. The three words may use different measurements. In particular, eight Bob settings cannot satisfy positivity here for any candidate spectrum or eigenbasis. The second certificate uses the following words and spectral bounds at the spectrum-test geometry.

| Word | $L$ | $U$ |
|---|---:|---:|
| $(0,0,6,8,12)$ | 578957 | 184439 |
| $(3,4,7,9,10)$ | 509292 | 193956 |
| $(2,5,1,1,11)$ | 601323 | 217086 |

At these coordinates, adding $2I$ to each archived form again gives strict positivity on every selected nominal perpendicular plane. Their sum is strictly below $-243524I$. For $d=23/200$ the total expectation loss is at most $9739398921/40000<243524$. The same three-word contradiction therefore holds for any finite number of Bob settings in the second closed neighbourhood. Run `python3 -B round22/geometry/reference.py` from the project directory to verify both geometries.
