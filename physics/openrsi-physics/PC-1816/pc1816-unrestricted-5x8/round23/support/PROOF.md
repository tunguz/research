# When a fifth ray lies in a companion plane

Let the two repeated rays be orthogonal unit vectors $u,v$ and let $w$ span their common perpendicular. Consider a ray $x$ from the fifth basis in $P=u^\perp$, with $0<c=|v^*x|<1$. Fix phases so that $x=cv+sw$, where $s=\sqrt{1-c^2}>0$. On $P$ use the Pauli matrix $J=\left(\begin{smallmatrix}0&-i\\i&0\end{smallmatrix}\right)$ in the basis $(v,w)$ and extend by zero on $u$. Each of the two bases through $u$ gives a qubit pair in $P$. Put $h=\min_e|e^*Je|$, taking one ray $e$ from each pair. Its mate gives the negative expectation. Geometrically $h>0$ means that both Bloch axes have a component normal to the plane of the Bloch vectors of $v$ and $x$. The two bases through $v$ can have any companion rays.

**Necessary marginal equation.** If $h>0$, any viable Alice marginal $G$ must satisfy
$$
                         v^*Gx=0.                                      \tag{1}
$$
Here viability requires all Alice words to be excludable. The obstruction applies to pure and mixed states and any finite number of Bob POVMs. One may interchange $u,v$.

**All states at the exact geometry.** If $h>0$ and $c\ge357/365$, the five bases are excluded for every shared state. For $0<c<1$ and any $h>0$, every marginal with eigenray $v$, $w$, or $x$ is excluded, including eigenvalue multiplicities. For $w$ an eigenray, $v^*Gw=0$, so $v^*Gx=c\,v^*Gv>0$. For $v$ or $x$ an eigenray, the same expression is $c$ times a strictly positive eigenvalue. A candidate perfect strategy for five settings has $\lambda_{\min}>2/327$ and $\kappa=\lambda_{\max}/\lambda_{\min}<361/4$. [Five-setting bounds](../../round7/t5_step6/REPORT.md)

**Stability.** Let the five measured bases differ from a nominal configuration above by maximum matched projector operator distance $\delta$. A viable $G$ would obey
$$
                  |v^*Gx|\le 2\delta(1+1/h).                           \tag{2}
$$
In particular $c\ge99/100$, $h\ge1/2$, $\delta\le1/2000$ exclude all states. The measured fifth ray may leave $P$ and the four occurrences of $u,v$ may split. An explicit nominal fifth ray has $(c,s)=(144/145,17/145)$. In the $(v,w)$ Bloch coordinates use companion axes $(0,1,0)$ and $(0,3/5,4/5)$ through $u$. For an explicit fifth basis complete $x$ by $(u\pm(-sv+cw))/\sqrt2$. Its nearest outcome to $v$ has projector distance $17/145$.

**A test for exceptional eigenbases.** For any ordered eigenbasis $(f_j)$ of $G$, the complex points $(v^* f_j)(f_j^*x)$ must have a normalized strictly positive combination equal to zero at the exact geometry. The coefficients are the eigenvalues, subject also to the five-setting bounds. In particular, put $p=(v+x)/\sqrt{2(1+c)}$, $q=(v-x)/\sqrt{2(1-c)}$. Choose a basis unbiased to $(p,q,u)$, for example its size-three Fourier transform. Every spectrum in this basis fails. More generally, if the individual eigenprojectors are within operator distance $\epsilon$ of those of such a basis, all spectra fail under the joint bound
$$
                 \epsilon+2\delta(1+1/h)<c/3.                          \tag{3}
$$

## A constraint that includes coplanar companion Bloch axes

No lower bound on $h$ is needed for the following test. Set $A=(P G P)|_P$ with $P$ also denoting the projector onto $u^\perp$, and put $y=-sv+cw$. Every viable marginal at the exact geometry satisfies
$$
              A=a I_P+b P_w+d P_y, \qquad a,b,d\ge0.                  \tag{4}
$$
Consequently, even when one or both companion axes have zero normal component, all marginals for which $v$ or $x$ lies in a largest-eigenvalue eigenspace are excluded. So are all marginals for which $w$ lies in a smallest-eigenvalue eigenspace.

To see (4), let $W,Y$ be the Bloch vectors of $w,y$ and let $n$ be any direction. In both $u$-bases choose the companion whose mate has nonpositive Bloch dot product with $n$. In the other bases choose $v,v,x$. Compressing a positive word decomposition to $P$ gives a nonnegative sum of the four allowed qubit projectors. The $n$ component of the Bloch vector of $A/\operatorname{tr}A$ is at most $\max(0,n\cdot W,n\cdot Y)$. This is the support function of the triangle with vertices $0,W,Y$. Separation by a line or plane proves membership and yields (4).

In $(v,w)$ the only off-diagonal entry contributed on the right of (4) is $-dsc$. Thus if $v$ or $w$ is an eigenray, $d=0$ and $g_w\ge g_v$. If $v$ has maximum or $w$ has minimum eigenvalue, equality follows. Every unit vector in $P$ then attains the extremal eigenvalue of $G$. Likewise, if $x$ is a maximal eigenray, the off-diagonal entry of $A$ in $(x,y)$ forces $b=0$, and $y^*Gy\ge x^*Gx$ gives equality. In all three cases $P$ is an eigenspace of $G$, so $G$ is diagonal in $(u,v,w)$ with $g_w=g_v$. This contradicts the bound $g_w>(10/9)\max(g_u,g_v)$ for diagonal viable marginals. [Round 22 population inequality](../../round22/endpoint/PROOF.md)

## Two signed words

A Bob setting excluding an Alice word gives a positive decomposition $G=\sum_i E_i$ with each $E_i$ supported perpendicular to its assigned selected ray. This follows by grouping Bob's positive conditional operators by an Alice slot where their pairing vanishes. Compress an operator to the perpendicular of its nominal selected ray using the projector $Q$. If actual and nominal ray projectors differ by at most $\delta$, then $\|E_i-QE_iQ\|_1\le2\delta\operatorname{tr}E_i$. Indeed, for a unit eigenvector $z$ of $E_i$ in its support, $\|(I-Q)z\|\le\delta$. Expand $zz^*-Qzz^*Q$ as $(I-Q)zz^*+Qzz^*(I-Q)$ and sum its trace-norm bound over the spectral decomposition. Thus each nominal separator $H$ with nonnegative compression on all selected perpendiculars has $\operatorname{tr}(HG)\ge-2\delta\|H\|_{\rm op}$.

For any unit complex phase $\alpha$ put $K=(\alpha x v^*+\bar\alpha v x^*)/2$, so $\|K\|_{\rm op}\le1$. Use the two choices $H_\pm=-K\pm J/h$. Both vanish on $u$ and have zero quadratic form on $w$ and on $y=-sv+cw$. Choose $v$ from each basis through $v$ and $x$ from the fifth. Their perpendiculars have bases $(u,w)$ and $(u,y)$, so their compressions of both separators vanish. In each basis through $u$ choose the companion whose *other* companion $e$ satisfies $\pm e^*Je\ge h$. The expectation of $H_\pm$ on $e$ is nonnegative. Its compression on the perpendicular spanned by $u,e$ is therefore positive semidefinite. Each sign can use a different word and a different excluding Bob setting. Adding the two trace inequalities cancels $J$ and gives $\operatorname{Re}(\alpha v^*Gx)\le2\delta(1+1/h)$. Maximizing in $\alpha$ proves (2) and hence (1).

## Spectral and orientation bounds

For $K$ at phase one, $K=((1+c)P_p-(1-c)P_q)/2$. Therefore
$$
 \operatorname{Re}(v^*Gx)\ge\tfrac12\lambda_{\min}
                      \big((1+c)-\kappa(1-c)\big).
$$
At $c=357/365$ the bracket with $\kappa=361/4$ is zero. The actual strict condition-number bound makes the left side positive. At $c\ge99/100$ the lower bound exceeds $((1+99/100)-(361/4)(1-99/100))/327$, which exceeds $6/2000$. This proves the robust all-state claim. For any ray unbiased to $(p,q,u)$ its $K$ expectation is $c/3$. Since $\|K\|_1=1$, perturbing its projector by distance $\epsilon$ changes this expectation by at most $\epsilon$. Average with the eigenvalue weights and apply (2) to obtain (3).

[Standalone exact replay](verify.py)
