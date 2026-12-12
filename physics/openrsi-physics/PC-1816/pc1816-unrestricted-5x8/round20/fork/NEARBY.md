# How far apart the two free bases must be

For type 2, let $D=(d_i)$ and $E=(e_i)$ be its two free orthonormal bases. Match them by any permutation and put $d=\max_i\|P_{d_i}-P_{e_i}\|_{\rm op}$ after matching. If **$d\le1/360$, no shared state works**. At the marginal $I/3$, viability requires **$d\ge0.19746515\ldots$**, with an exact expression below. The rays and rotations of all five bases can be complex, and both conclusions apply to any finite Bob POVMs. These bounds impose no unbiasedness assumption. [Exact verifier](nearby.py)

## One displaced ray per word

Label the central basis $(x,y,z)$ with the spokes sharing $x$ and $z$. The four settings consisting of this basis, the two spokes and $D$ form the Round 5 two-shared-ray star. Take any of its words. In the five-setting system, lift the selected outcome $d_i$ by appending $e_i$. A viable trace-one Alice marginal $G$ is positive definite by the five-setting conditioning theorem. Conditional decompositions, conjugated by $G^{-1/2}$, produce a POVM excluding the normalized steered rays proportional to $G^{1/2}u$ for the actual word. This implication holds for mixed states. [Five-setting conditioning](../../round7/t5_step6/REPORT.md) · [Star theorem S1](../../round5/rigidity4/REPORT.md)

Write $D_i,E_i$ for the two unit steered free rays, $g_i=\langle d_i,G d_i\rangle$ and $q_i=\|P_{D_i}-P_{E_i}\|_{\rm op}$. In a Naimark dilation of the excluding POVM let $P$ project onto the bins assigned to $D_i$ or $E_i$. The first kills $D_i$, and the second kills $E_i$. Consequently $\|P D_i\|\le q_i$. If $q_i<1$, replace $D_i$ by the normalized projection of $D_i$ onto $(I-P)$. This gives an exactly excluded four-setting word after merging the two bins. The new free ray is within projector distance $q_i$ of the old one, and all other rays are fixed. The same argument applies to shortened three-ray words. For $q_i=1$, the bounds below still hold directly by $S\le5$ for three rays and $\sum_{i<j}r_{ij}^2\le6$ for four.

The three-ray inequality $S=a^2+b^2+c^2+2abc\le1$, with $a,b,c$ the three absolute overlaps, therefore holds on the original steered three-ray words with additive error at most $4q_i$. The two varying squared overlaps change by at most $q_i$ each. For fixed unit rays $f,g$ the product $abc$ is $|\langle f,g\rangle\langle g,P_{D_i}f\rangle|$, so it changes by at most $q_i$ as well. The four-ray bound on the sum of the six squared overlaps has error at most $3q_i$, since three terms involve the free ray. Its exact bound of three is valid in the dilation space. Indeed a four-bin exclusion gives $\sum_{j=1}^4P_{u_j}\preceq3I$, and this sum has trace four. [Three-ray and frame bounds](../../round19/pairs/ENDPOINT.md)

The free outcome in each S1 calculation is sampled with Born weight $g_i$. Put $T=G^{1/2}$ and $r_i=(I-P_{e_i})d_i$. Projecting $Td_i$ perpendicular to $Te_i$ gives $g_i q_i^2\le\|Tr_i\|^2$. Since $r_i r_i^*\preceq d^2(I-P_{e_i})$, summing gives
\[
 \sum_i g_i q_i^2 \ \le\ \operatorname{tr}\!\left(G\sum_i r_i r_i^*\right)
 \ \le\ 2d^2 .
\]
Thus the average three-ray error is $h_3=4\sqrt2\,d$ at most, and the average four-ray error is at most $h_4=3\sqrt2\,d$.

Write $a=G_{yy}, b=G_{xx}G_{zz}$ and $v=a-1/2$. The S1 three-ray average gives $-v+2v^2\le h_3$, hence $v\ge-h_3$. Its four-ray average over the unshared central outcome, the two complementary spoke pairs and $D$ satisfies
\[
 L\ge \frac{28}{9}
 +\frac{(219/8)v+(85/2)v^2+(27/2)v^3}{9(a+b)} .
\]
For $v\ge0$ this exceeds $3+h_4$ at the stated radius. For $-h_3\le v<0$, use $a+b\ge1/2-h_3$ and bound the negative linear and cubic terms by their values at $-h_3$. Even with $\sqrt2$ replaced by $99/70$ at $d=1/360$, the resulting lower bound exceeds $3+h_4$ by $614171/996660000$. This contradicts the four-ray upper bound. [Derivation of the S1 polynomial with slack](../../round19/pairs/ENDPOINT.md)

## A larger separation at maximal entanglement

Select $x$ in the two settings containing it. In the spoke through $z$, choose its outcome $u$ with larger overlap $s=|\langle x,u\rangle|\ge1/\sqrt2$. For each free index $i$ this gives a word $(x,x,u,d_i,e_i)$. The preceding merged-bin construction (at $G=I/3$) produces an excludable triple $(x,u,d_i')$ after dilation, where $|\langle d_i,d_i'\rangle|\ge\sqrt{1-d^2}$. It suffices to consider $d<1$. The three-ray inequality implies
\[
 \|(P_x+P_u)d_i'\|^2\le1-s^2
\]
because its cross term is twice the real part of the triple product, bounded above by twice its absolute value.

Each $i$ may use a separate dilation. Form an orthogonal direct sum over all three, embedding vectors by their respective Naimark isometries. The normalized vectors composed of $d_i/\sqrt3$ and $d_i'/\sqrt3$ have overlap at least $\sqrt{1-d^2}$ after phasing. In each block apply the binary effect $(P_x+P_u)^2/(1+s)^2$, writing $p,p'$ for the two direct-sum probabilities. Completeness of $D$ gives
\[
 p=\frac{2(1+s^2)}{3(1+s)^2}=\frac{1+q^2}{3},\qquad
 p'\le \frac{1-s}{1+s}=q .
\]
Cauchy–Schwarz for the effect and its complement gives $\sqrt{1-d^2}\le\sqrt{pp'}+\sqrt{(1-p)(1-p')}$. Here $q\le q_0=3-2\sqrt2<1/5$ and $p>q$. Taking angles yields
\[
 d\ \ge\ \sin\left(\arcsin\sqrt{(1+q^2)/3}-\arcsin\sqrt q\right).
\]
On $0<q\le1/5$ the first inverse-sine term has derivative $q/\sqrt{(1+q^2)(2-q^2)}<1$, while the second has derivative $1/(2\sqrt{q(1-q)})\ge1$. Thus the lower bound is smallest at $q_0$, where it equals $\sqrt{p_0(1-q_0)}-\sqrt{q_0(1-p_0)}$ with $p_0=(1+q_0^2)/3$. Integer square-root enclosures certify that the result exceeds $197/1000$.

## A repeated ray near a third setting, for any incidence type

The binary-effect argument also sharpens the Round 18 approximate repetition test. At $I/3$, let $r$ occur in two of the five bases and $t$ in a third, with $s=|\langle r,t\rangle|$. The remaining two bases are unrestricted. Viability requires $s\le0.98158056\ldots$ with the exact cap given below. In particular **$s\ge491/500$ is excluded**. This applies to all three remaining shared-ray types. [Previous amplitude cutoff of $993/1000$](../../round18/overlaps/PROOF.md)

Choose phases and write $r=\alpha z+\beta y$, $t=\alpha z-\beta y$ with $z,y$ orthonormal and $\beta/\alpha=\eta=\sqrt{(1-s)/(1+s)}$. At $s=1$ take $z=r$ and any orthogonal $y$. In the dilation for any choice $u,v$ from the two remaining bases let $P$ be the sum of the bins annihilating $r$ or $t$, including both copies of $r$. Each such bin projects $z$ to plus or minus $\eta$ times the projection of $y$, hence $\|Pz\|\le\eta$. For $s>0$ normalize $(I-P)z$ to $z'$; it lies within projector distance $\eta$ of $z$ and admits an exact three-ray exclusion with $u,v$ after merging the bins.

Write $c=|\langle u,v\rangle|$, $M=P_u+P_v$. Average over the nine equiprobable choices, each in its own dilation. Completeness and independence yield
\[
 A=\mathbb E\|Mz\|^2=8/9,\qquad
 \mathbb E\|Mz'\|^2\le T=\mathbb E(1-c^2)=2/3,\qquad
 \mathbb E(1+c)^2\le L=4/3+2/\sqrt3 .
\]
The last estimate follows from $\mathbb E c^2=1/3$. In the direct sum use the two vectors with components $(1+c)z/(3\sqrt L)$ and $(1+c)z'/(3\sqrt L)$. Pad them with the same auxiliary vector of squared norm $1-\mathbb E(1+c)^2/L$ to make two unit vectors. Their absolute inner product is at least $\sqrt{1-\eta^2}$, with $z'$ phased in each block. The binary effect $M^2/(1+c)^2$ in each block and zero on the auxiliary component has probabilities $A/L$ and at most $T/L$. The same binary fidelity argument requires
\[
 \eta\ge k=\frac{\sqrt{A(L-T)}-\sqrt{T(L-A)}}{L},\qquad
 s\le \frac{1-k^2}{1+k^2}.
\]
The verifier certifies the rational cutoff by outward square-root enclosures.
