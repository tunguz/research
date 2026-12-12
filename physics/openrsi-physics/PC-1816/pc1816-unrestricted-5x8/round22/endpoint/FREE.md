# Three positivity tests exclude every reference spectrum with a free fifth basis

Use the **first four** bases of the Gaussian-integer reference configuration, with the original column coordinates as the marginal eigenbasis. For every normalized diagonal spectrum $D$, every complex fifth basis, every shared state, and arbitrary finite Bob measurements, a word survives whenever
$$
            \|G-D\|_{\rm op}+2\delta\le1/5000.
$$
Here $G$ is the actual Alice marginal and $\delta$ is the maximum matched projector displacement of the first four bases. The fifth basis varies freely. This excludes all 335 positive candidate spectra reconstructed at the reference geometry, including the closest candidate to $I/3$, using a positive-decomposition condition on individual words. [Reference coordinates](../spectra/example.json) · [Candidate reconstruction](../spectra/verify.py) · [Exact simplex replay](free_fifth.py)

## Polynomial test on a common marginal

Let $H$ be a Hermitian form nonnegative on the perpendiculars of a selection from the first four nominal bases. Suppose $\|H\|_1=1$ and $H$ has one negative, one positive and one zero eigenvalue. For a positive matrix $M$, define
$$
 T(M)=\operatorname{tr}(MH),\qquad
 B(M)=MHMHM+\sigma_2(MH)M.
$$
If the chosen rays and a fifth ray $x$ admit a positive decomposition of $M$ and $T(M)<0$, then $x^*B(M)x\le0$. This is the individual determinant inequality in the planar proof, before summing over the fifth basis. It also holds if $M$ is singular. Use its inverse square root on the support to obtain effects summing to the support projection, and give the kernel projection to any one effect. This still annihilates each relevant steered ray. If $M^{1/2}x=0$, the polynomial pairing is zero. [Determinant derivation](PROOF.md)

For each fifth outcome, a putative positive decomposition at the measured word gives a nominal decomposition at $M_x$ by compressing its positive summands onto the matched perpendicular planes. Thus $M_x\succeq0$, $\operatorname{tr}M_x\le1$, and $\|M_x-D\|_{\rm op}\le q=1/5000$. For each such matrix $M$, $|T(M)-T(D)|\le q$ and $\|B(M)-B(D)\|_{\rm op}\le8q$. To see the latter, telescope the three factors of $M$ in $MHMHM$, using operator norms at most one. The identity $2\sigma_2(MH)=T(M)^2-\operatorname{tr}(MHMH)$ bounds the change of $\sigma_2$ by $4q$: the square changes by at most $2q$ and the two terms from the trace change by at most $3q$ each. Also $|\sigma_2(DH)|\le1$ since $D^{1/2}HD^{1/2}$ has rank at most two and operator norm at most one. The change of $\sigma_2(MH)M$ is at most $5q$.

Consequently a certificate with $T(D)<-q$ and $\operatorname{tr} B(D)>24q$ rules out all fifth bases. Otherwise their three outcome projectors would sum the inequalities $x^*B(D)x\le8q$ to give the opposite bound. This argument allows the three words to be assigned to different Bob settings.

## Three forms on the complete spectrum triangle

Choose the two repeated unit axes $v,u$, in that order, and $w=\overline{v\times u}$ in the reference coordinates. For a nonzero $h=du+(m+in)w$ let $p$ be the minimum of the squared overlaps of its normalization with three selected rays in $v^\perp$. One is $u$, chosen from both bases containing it. In each of the other two bases, take the companion ray of greater squared overlap with $h$. The form
$$
                  H=(1-p)(I-P_v)-P_h
$$
has trace norm one and the specified inertia for $0<p<1$. Within $v^\perp$, the qubit line perpendicular to each selected ray has nonnegative expectation because its squared overlap with $h$ is at most $1-p$. Together with the kernel $v$ this verifies each full plane compression. Both repeated raw coordinate vectors have length 23, so rational choices of $(d,m,n)$ yield Gaussian-rational $H$ without square roots. Two of the forms fix $v$ to census label 1 and use $(6,2,-1)$ and $(17,-8,8)$. The last fixes label 0 and uses $(15,3,-8)$.

For diagonal $D$ with real entries $g_i$, $T(D)=\sum_i g_iH_{ii}$. The homogeneous cubic for the summed test is
$$
 \operatorname{tr}B(D)=\sum_{ij}g_i^2 g_j|H_{ij}|^2+
       \bigg(\sum_k g_k\bigg)\sum_{i<j}g_i g_j (H_{ii}H_{jj}-|H_{ij}|^2).
$$
The verifier subtracts $24q(\sum g_i)^3$ and adds $q\sum g_i$ to the linear form, then clears denominators. On each closed triangular cell it checks negativity of the linear expression at all three vertices and strict positivity of the cubic's ten polarized coefficients on triples of vertices, including repetitions. Barycentric expansion certifies the bounds everywhere on that cell. Midpoint subdivision of the initial probability simplex terminates in **19 closed cells**. [Integer verifier](free_fifth.py)
