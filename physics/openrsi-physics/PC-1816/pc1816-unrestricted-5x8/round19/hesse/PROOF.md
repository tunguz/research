# A fifth basis sharing a Hesse ray leaves the minimum at twelve

Take the four qutrit Hesse mutually unbiased bases and add **any** orthonormal basis sharing a ray with them. The only viable trace-one Alice marginal is $I/3$. At this marginal **exactly twelve finite Bob settings** are necessary and sufficient. The lower bound applies to arbitrary finite POVMs, mixed shared states, and any Bob dimension. The maximally entangled qutrit state attains it. The fifth basis may also coincide with a Hesse basis. This settles the full two-real-parameter Hesse extension within census type 1. Other type 1 realizations remain open. [Round 18 starting point](../../round18/hesse_extension/PROOF.md)

## A single chart for the fifth basis

Fix $\omega^2+\omega+1=0$, $\operatorname{Im}\omega>0$. Write the Hesse bases as the coordinate axes and the three bases of rays $(1,\omega^j,\omega^{b-j})$ with $b,j=0,1,2$. A coordinate cycle, the phase gate $\operatorname{diag}(1,1,\omega)$ and the qutrit Fourier transform permute the bases and act transitively on their rays. Move the shared ray to $e_0$. Choose one of the other fifth-basis rays with third-to-second coordinate ratio $z$ of modulus at most one. Applying the phase gate and, if necessary, simultaneous complex conjugation puts $\arg z$ between zero and $\pi/3$. These operations preserve the problem and the operator distance between projectors. Complex conjugation also permutes the three displayed bases.

A single closed square $0\le s,t\le1$ now parametrizes the whole family up to these symmetries. Write $u=3+t^2$, $v=s(3-t^2+2i\sqrt3\,t)$, and take the fifth basis to consist of $e_0$, $p=(0,u,v)$ and $q=(0,-\bar v,u)$ as rays. Indeed $v/u$ has modulus $s$ and argument $2\arctan(t/\sqrt3)$. Both vectors are nonzero on the boundary.

## Thirty-two words force the marginal

A word chooses one ray per Alice basis. A measurement excluding it would decompose the same trace-one marginal $G$ into positive conditional operators, each supported on a selected ray's perpendicular plane. Thus, if $H$ is positive semidefinite on every selected perpendicular plane, viability implies $\operatorname{tr}(HG)\ge0$. Conversely the maximally entangled state realizes all decompositions of $I/3$ by conjugate Bob POVMs, and the original Hesse strategy already excludes all its words after extension. [Word decomposition](../../round16/planes/PROOF.md) · [Twelve-setting attainment](../../review/verify_mub_state.py)

For each Hesse basis, order its three unnormalized equal-length rays as $(a,b,c)$. For $\gamma\in\{1,\omega,\omega^2\}$ form the traceless Hermitian
$$H=-aa^*+cc^*-\gamma ab^*-\bar\gamma ba^*.$$
There are 72 choices. The verifier checks that each of the four Hesse bases offers at least one ray with positive semidefinite perpendicular compression. For 24 forms the fifth basis can select $e_0$ throughout the chart. Eight more forms can always select $p$ or always select $q$ throughout the chart.

Here is the exact fifth-basis test. For $w=q$ when selecting $p$, or $w=p$ when selecting $q$, compress $H$ to the orthogonal basis $(e_0,w)$ of the selected perpendicular plane. Test the three principal minors
$$
 H_{00},\quad w^*Hw,\quad H_{00}\,w^*Hw-|e_0^*Hw|^2 .
$$
The last two are real rational polynomials in $s,t$ of bidegree at most $(2,4)$ because $i\sqrt3=1+2\omega$. Exact interpolation at three by five rational grid points gives their coefficients in the tensor-product Bernstein basis. Nonnegative coefficients prove nonnegativity on the whole square, including zero minors on its edges. The verifier keeps the 32 certified forms and checks that their integer weights are positive, their weighted sum is zero, and their real linear span has dimension eight. Rank is computed in rational coordinates over the Eisenstein basis, whose real extension is a change of coordinates on the Hermitians. For a viable $G$, all 32 trace pairings must vanish. The traceless Hermitians have real dimension eight, so $G=I/3$. [Exact chart verifier and weights](verify.py)

## Eleven forced measurement supports and the missing twelfth

Index the original twelve Bob measurements by their Hesse rays. Each has one rank-one effect on its indexing ray and three strictly positive rank-one effects on the incident Hesse SIC rays in its perpendicular plane. Round 18 identified eleven words choosing $e_0$ in both the first and fifth basis. Each has a traceless exposing form with positive semidefinite compressions. At $G=I/3$, every excluding conditional operator must be supported on the kernels of those compressions, since its trace pairing with the form is nonnegative and the pairings sum to zero. Each compression has at most a one-dimensional kernel: the exposing form has two positive eigenvalues and the compression interlaces it. The four allowed lines are precisely the support of the corresponding indexed Bob measurement, one word for each of the eleven indices other than $e_0$.

The verifier checks linear independence of the four rank-one projectors for each of those eleven supports. Thus the positive coefficients in the resolution of $I/3$ are unique; after merging proportional conditional operators they agree with those of the canonical measurement. Each of the four lines must occur. A single setting cannot cover two of these eleven words. If eleven settings sufficed, the complete list of supports would therefore be forced, even in a higher-dimensional or mixed-state implementation. The hit mask of each implemented setting is contained in the mask of its canonical support.

Exactly six four-basis words are missed by all eleven supports. To test if the fifth basis can repair them, first consider a fifth ray in $e_0^\perp$ perpendicular to none of the twenty other Hesse or SIC rays. It adds no new zero for any of the eleven supports, so appending it leaves each of the six words uncovered. The omitted indexing ray $e_0$ is absent from all eleven supports. Every exceptional fifth ray must be the Hermitian normal to $e_0$ and one of those twenty rays. Enumerating the eight distinct normals gives four unordered fifth bases. For each, the verifier extends the six words by the two outcomes in $e_0^\perp$ and finds a word still missed by every one of the eleven supports. Twelve settings therefore remain necessary. They suffice by appending an arbitrary fifth response to the existing Hesse construction. [Exact tests of all exceptions](verify.py)

## A quantitative neighbourhood, including split shared rays

Align the five bases with any member of the family by a common unitary and relabellings. If each of the fifteen rank-one projectors changes by operator norm at most **1/506**, eight Bob settings still fail at every shared state. At distance at most **1/755**, at least eleven settings are necessary. The two occurrences of a shared ray may move independently. The earlier all-state neighbourhood at the single Hesse+B1 configuration has a larger radius at its centre. [Earlier local result](../../round11/family_allstate/REPORT.md)

Write $\delta$ for the maximum displacement. Normalize each of the 32 forms to $T_i=H_i/\|a\|^2$, so its spectral diameter is $(3+\sqrt5)/2<3$. If $x$ is perpendicular to a perturbed selected ray, its distance as a unit projector to its normalized projection in the central perpendicular plane is at most $\delta$. For normalized rank-one projectors $P,Q$, $|\operatorname{tr}(T(P-Q))|\le\operatorname{diam}(T)\|P-Q\|_{\rm op}$ by the positive and negative parts of $P-Q$. Consequently viability of the perturbed configuration requires $\operatorname{tr}(T_iG)\ge-3\delta$ for every $i$.

For a pair of the eleven repeated-ray words, use the Round 18 integer matrix $M$ with negative trace, nonnegative on every central intersection $a^\perp\cap b^\perp$ from the two words. A unit vector in the corresponding perturbed intersection has projection of norm at most $\delta$ onto each of $a,b$. If the central rays coincide, its distance to the central plane is at most $\delta$. If distinct, the nonzero eigenvalues of $P_a+P_b$ are $1\pm|\langle a,b\rangle|$, and $|\langle a,b\rangle|\le1/\sqrt3<3/5$ for Hesse rays. Its distance to the central intersection is therefore at most $\sqrt5\delta<(9/4)\delta$. If a single Bob measurement excluded these perturbed words, all its conditional operators would obey the corresponding lower bound, giving $\operatorname{tr}(MG)\ge-(9/4)D\delta$ with $D=1+\lfloor\sqrt{2\|M\|_F^2}\rfloor\ge\operatorname{diam}(M)$.

For every pair, nonnegative rational multipliers $c_i$ in the archive satisfy
$$
 M+\sum_i c_iT_i=(\operatorname{tr}M)I/3.
$$
Adding the bounds shows the pair cannot coexist whenever
$$
 \delta<\frac{-\operatorname{tr}M}{9\sum_i c_i+(27/4)D}.
$$
The minimum over the 55 pairs is $14/10557>1/755$. Over the 36 pairs among the nine non-coordinate indices it is $8/4047>1/506$. The proof uses the bound on the perturbed common marginal and applies to arbitrary finite Bob POVMs. [Transfer multipliers](tube_weights.json) · [Exact transfer verifier](tube.py)

Replay the two results with standard-library Python 3.9 or later from the project directory.

    python3 -B round19/hesse/verify.py
    python3 -B round19/hesse/tube.py
