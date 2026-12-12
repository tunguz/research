# Eleven Bob settings for the repeated Hesse ray

Take the four qutrit Hesse mutually unbiased bases and append any fifth basis sharing a ray with one of them. For every fifth-basis rotation, **at least eleven finite Bob POVMs** are necessary throughout the closed marginal ball $\|G-I/3\|_F\le1/89$. At $I/3$, eleven is the exact minimum for the 27 words choosing the shared ray in both bases. Twelve settings cover all 243 words. Thus this continuous subfamily of type 1 contains examples where every word is individually excludable and eight Bob settings still fail. The full type allows the other bases to vary as well. [Earlier four-basis construction and arithmetic](../../review/verify_mub_state.py)

Use the three coordinate rays and the three bases of rays $(1,\omega^j,\omega^{b-j})$ with $b,j\in\{0,1,2\}$ and $\omega^2+\omega+1=0$. The coordinate cycle, the phase gate $\operatorname{diag}(1,1,\omega)$ and the three-dimensional Fourier transform preserve the four bases and act transitively on their twelve rays. The verifier checks those statements on ray labels. It suffices to take the repeated ray to be $e_0$. Repeating it leaves the support constraints of a four-basis word unchanged.

## Choosing eleven words

The twelve known Bob settings are indexed by Hesse rays. Each consists of its indexing ray and the three Hesse SIC rays orthogonal to it, with the weights checked by the earlier construction. Two different settings on this list share at most one ray. For fixed first outcome $e_0$, the setting indexed by $e_0$ kills no word, since its indexing effect is nonorthogonal to every selected ray. The other eleven therefore cover the 27 words at $I/3$.

The following construction chooses a representative word for each of the eleven indices and gives independently verifiable lower bounds. For each ordered Hesse basis $(a,b,c)$ of equal-length representatives and each cubic root $\gamma$ of unity, form
$$
 H=-aa^*+cc^*-\gamma ab^*-\bar\gamma ba^* .
$$
This traceless Hermitian matrix has two positive eigenvalues. Enumerate words starting with $e_0$ on which $H$ has positive semidefinite compression to all four selected perpendicular planes. For a word excluded at $I/3$, each effect must then be supported on a kernel of one of those compressions, because the pairings sum to zero. Each kernel has dimension at most one by interlacing. The verifier retains words for which it finds four such kernel lines, one per selected ray, constituting the indexed Bob support. It finds all eleven distinct indices. [Exact enumeration](verify.py)

## A quantitative certificate for each pair

Given two retained words and their exposing matrices $H_1,H_2$, a nonzero conditional operator from a putative common excluding measurement must be supported in some $u^\perp\cap v^\perp$, where $u$ and $v$ come from the first and second word. This is a plane when the rays coincide and otherwise a line. For each of the 55 word pairs construct
$$
 M=2^k(H_1+H_2)+D .
$$
If the indexed supports are disjoint, take $D=-I$. For a shared line with unnormalized representative $p$, take $D=2pp^*-\|p\|^2 I$. The verifier increases $k$ until $M$ is nonnegative on every intersection, testing the full complex plane in every coincident case. This is a direct check against all allowable conditional operators, regardless of the ranks or number of Bob's effects. If one measurement excluded both words, summing those nonnegative pairings would require $\operatorname{tr}(MG)\ge0$.

Each of the 55 integer matrices has negative trace. The smallest exact value of $(\operatorname{tr} M)^2/(9\|M\|_F^2)$ is $1/7803$. Cauchy–Schwarz then gives $\operatorname{tr}(MG)<0$ when $\|G-I/3\|_F<1/\sqrt{7803}$, which includes the claimed closed ball. No two retained words can share an excluding measurement there. Mixed shared states obey the same necessary decomposition into positive conditional operators on Alice. Replay with standard-library Python from the project directory using **python3 -B round18/hesse_extension/verify.py**.
