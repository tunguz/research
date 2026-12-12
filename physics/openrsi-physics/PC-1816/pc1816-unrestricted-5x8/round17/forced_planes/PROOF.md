# A neighbourhood of maximal entanglement for four shared-ray types

For every realization of the Alice types in the table, every shared state whose trace-one Alice marginal satisfies $\|G-I/3\|_F\le 1/47$, and every finite collection of Bob POVMs, a deterministic word survives. The norm measures the distance between density matrices. The rotations and phases of the Alice bases can vary arbitrarily within the stated incidence type. The four types account for 3,630,655 projective skeletons in the archived census. [Census](../../round12/shared_ray_exclusions/aa_sharing_census_r11.json)

| Shape | Alice type | Anchor ray label | Bases through anchor | Projective skeletons |
|---|---:|---:|---:|---:|
| $5\times8$ | 11 | 0 | 2 | 694,887 |
| $6\times7$ | 30 | 0 | 2 | 631,614 |
| $6\times7$ | 32 | 2 | 3 | 1,398,846 |
| $6\times7$ | 41 | 1 | 3 | 905,308 |

## Incidence condition

Choose a ray $s$ that occurs in at most three Alice bases. Call these the parent bases. Their other two rays form orthogonal pairs in the plane $W=s^\perp$. Every remaining basis, called a child, must contain at least one member of these pairs. For every choice of one ray from each pair, require that either those rays or their complementary choices meet all but at most one child. This condition uses only incidences. The verifier enumerates all choices, including both signs, for every possible anchor in each of the 48 types left at maximal entanglement after Round 16. [Verifier](verify.py)

Each parent pair is an unoriented Bloch axis $n$ in $W$. A unit Bloch vector $w$ exists with $|w\cdot n|\ge 1/2$ for all parents. Indeed, for $t<1/2$, each closed zone $|w\cdot n|\le t$ has angular width $2\arcsin t$. The combined width of at most three zones is less than $\pi$, so they cannot cover the sphere. Compactness gives the limiting weak inequalities at $t=1/2$. [Jiang and Polyanskii, *Proof of László Fejes Tóth's zone conjecture*](https://arxiv.org/abs/1703.10550)

## Constructing a surviving word

Fix $t=1/2$ and set $K|_W=w\cdot\sigma-tI_W$. Each parent offers one ray with nonnegative expectation. Reverse $w$ if needed so that these rays meet all but at most one child. If a child was missed, let $b$ be one of its parent rays in $W$. The orthogonal partner $a$ of $b$ in $W$ has nonnegative expectation. If all children were hit, take any parent pair in this same order. In the orthonormal coordinates $(a,b,s)$ write $d=|w\cdot n|$, $A=d-1/2$, $B=-A-1$ and $C=A+2$. The completion has the form
$$
 K=\begin{pmatrix}A&\ell&h\\\bar\ell&B&0\\\bar h&0&-C\end{pmatrix},
 \qquad |\ell|^2=1-d^2,\qquad |h|=1 .
$$
The two other rays of the missed child form a basis of $(a,s)$. Choose the ray $u$ with $z=|u_s/u_a|\le1$ and set the phase of $h$ so that its cross term is nonnegative and maximal. Its expectation divided by $|u_a|^2$ is $A-Cz^2+2z=(1-z)(A+Cz)\ge0$. If all children were hit, the phase is arbitrary. Every basis now offers a ray with nonnegative expectation, including at $A=0$.

The compression of $K$ to $(b,s)$ is negative definite. Its compression to $W$ has eigenvalues $1/2,-3/2$, so $K$ has exactly one positive and two negative eigenvalues. Set $H=-\operatorname{adj}K$. For each unit ray $u$ with nonnegative $K$-expectation, the determinant of the compression of $H$ to $u^\perp$ equals $(\det K)u^*Ku\ge0$. Interlacing gives a positive eigenvalue of this compression, hence it is positive semidefinite. A Bob setting excluding the selected word would decompose $G$ into positive operators supported on these perpendicular planes, requiring $\operatorname{tr}(HG)\ge0$. This necessary condition applies to mixed shared states and arbitrary finite Bob POVMs. [Word decomposition](../../round16/planes/PROOF.md)

## A strict bound throughout the ball

The diagonal entries of $H$ are $BC,AC+1,3/4$. Its three off-diagonal magnitudes are $C|\ell|,|B|,|\ell|$. Squaring and summing gives
$$
 \operatorname{tr}H=-A-1/4,\qquad
 \big\|H-(\operatorname{tr}H)I/3\big\|_F^2=(10A+19)^2/24 .
$$
Since $G-I/3$ is traceless, Cauchy–Schwarz gives $\operatorname{tr}(HG)<0$ whenever
$$
 \|G-I/3\|_F<
 \frac{\sqrt{24}\,(A+1/4)}{3(10A+19)} .
$$
The right side increases for $A\ge0$ and its minimum is $\sqrt{24}/228$. This strictly exceeds $1/47$ since $24\cdot47^2>228^2$. The selected word therefore survives on the entire closed ball in the statement. The argument also gives the open ball of radius $\sqrt{24}/228$.
