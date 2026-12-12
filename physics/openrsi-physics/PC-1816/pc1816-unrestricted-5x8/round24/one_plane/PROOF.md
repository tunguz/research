# Two aligned bases in just one anchor plane

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. In **each of the two bases through $u$**, suppose one companion has squared overlap at least $9/10$ with $v$. Equivalently it has the form $v+r e^{i\phi} w$ up to normalization, with $r\le 1/3$. Then every shared state admits a surviving Alice word. The two bases through $v$ can be arbitrary, and the fifth Alice measurement can be any finite POVM. The conclusion holds with $u$ and $v$ interchanged.

The proof uses the quadratic and cubic necessary conditions from Round 23 for a word on the four prescribed bases. For its selected rays let $H$ be nonnegative on all four perpendiculars. If $H=U-L$ with $U,L\succeq0$, viability implies $\operatorname{tr}(LG^2)\le\operatorname{tr}(UG)$. Indeed the completed words imply an operator in the old word cone between $G^2$ and $G$. If $H$ has one negative eigenvalue and $\operatorname{tr}(HG)<0$, viability also requires
$$
 \mathcal P_H(G)=\operatorname{tr}(G^2HGH)+\sigma_2(GH)\operatorname{tr}G\le0 .
$$
Here $\sigma_2$ is the second elementary symmetric function. Both implications apply to a mixed shared state, and to a refined fifth measurement with rank-one weights $\omega_i$ by summing against $\sum_i\omega_i P_{x_i}=I$. Different words can use different Bob settings. [Quadratic argument](../../round23/sandwich/PROOF.md) · [Cubic argument](../../round23/fifth/PROOF.md)

## Three available words

Write $\epsilon=1/9$, $t=(1-\epsilon)/2=4/9$, $s=1-2t^2=49/81$, $D=(1+t)/(1-t)=13/5$ and $k=1/D=5/13$. In $v^\perp=(u,w)$ use Bloch coordinates with $+z$ pointing to $u$. There is a unit direction $n$ with $n_z\ge s$ and $|n\cdot m_i|\ge t$ for both unrestricted companion axes $m_i$. Indeed a band $|n\cdot m|\le h$ has spherical width $2\arcsin h$. The three widths for the two axes and the equator sum to $\pi$ because $\arcsin s+2\arcsin t=\pi/2$. Decrease all three widths strictly, apply the spherical zone theorem, orient the result toward $+z$ and take a convergent subsequence. This is the only external geometric theorem used in the verifier's reduction. [Jiang and Polyanskii, *Proof of László Fejes Tóth’s zone conjecture*](https://arxiv.org/abs/1703.10550)

Let $+,-$ be the orthogonal qubit rays of $n$. Write $a,b,q$ for the populations of $+,-,v$, respectively, with $a+b+q=1$. Set $z=w^*Gw$ and $c=|G_{+-}|^2$. These are entries of a general complex Hermitian marginal.

* For $H_A=-D P_+ + P_-$, choose $u$ in its two bases. The $w$ expectation is nonnegative since $n_z\ge t$. In each remaining basis choose the companion with squared $+$ overlap at least $(1+t)/2$; its mate has nonnegative $H_A$ expectation, and $v$ is in the kernel.
* For $H_B=k(I-P_-)-P_-$, select the nearer-to-$w$ ray in the two bases through $u$. Its squared $-$ overlap is at least $(1+s)/(2(1+\epsilon))=(1+t)/2$. In the other two bases select a companion with at least that overlap with $-$. Since $(1+t)/2=1/(1+k)$, all four perpendicular restrictions are nonnegative.
* For $H_C=-P_v+\epsilon P_w$, select the nearer-to-$v$ companion in the first two bases and $v$ in the other two. Each first-pair perpendicular is spanned by $u$ and a vector whose squared $v$ component is at most $\epsilon$ times its squared $w$ component.

## Eliminating the marginal

The quadratic conditions give $Da^2\le b$, $b^2\le k(1-b)$ and $q^2\le\epsilon z$. The middle inequality implies $b<2/3$. If $q>\epsilon$, the cubic for $H_C$ strengthens the lower bound on $z$ to
$$
 z\ge q^2/\epsilon+q^5/\epsilon^2.
$$
In fact $q>\epsilon z$, and the rank-two expansion below gives $q^3+\epsilon^2z^3\le\epsilon qz$. Substitute $z\ge q^2/\epsilon$ into the positive cubic term. In the $(+,-)$ basis every unit-vector expectation of the two-dimensional compression is at most $\max(a,b)+\sqrt c$. In particular a lower bound on $z$ bounds $c$ from below.

If $Da>b$, the rank-two cubic for $H_A$ gives
$$
 D^2a^3+b^3-Dab+\big[(Da-b)(D-1)+Dq\big]c\le0 .
$$
To see this, set $A=G|_{(+,-)}$ (compression) and $h=(G_{+v},G_{-v})^{\mathsf T}$. The full cubic equals the displayed left side plus $h^*H_A A H_Ah\ge0$, with $H_A$ restricted to this plane in the product. Scaling the same identity by $\epsilon^2$ and using the ordered axes $(v,w,u)$ gives the stated test for $H_C$.

If $b>k(1-b)$, the cubic for $H_B$ gives
$$
 b^3+k^2(a^3+q^3+aq)-kb(1-b)\le0.
$$
For the pinching step let $A'$ be the two-dimensional positive-eigenvalue block of $G$ on $(+,v)$, and $h'$ its coupling to $-$. The full cubic exceeds its value on the diagonal by
$$
 k^2(2(1-b)-b)|G_{+v}|^2+(k^2-2k)h'^*A'h'
       +\big[(1-k)b+k(1-b)\big]\|h'\|^2.
$$
The first term is nonnegative. Since $0\preceq A'\preceq(1-b)I$, the last two terms together are at least $(1-k)(b-k(1-b))\|h'\|^2\ge0$. Thus dropping coherence terms in this step is justified for every complex marginal.

The [exact verifier](verify.py) checks both cubic expansions on all 165 polarizing triples of the nine real Hermitian coordinates, including the second coefficient ratio used for $H_C$. It bisects $(a,q)\in[0,1]^2$, sets $b=1-a-q$, and propagates rational upper and lower bounds for the displayed inequalities. All **1,455** closed leaves have a strict contradiction. The angular existence statement above is applied analytically.
