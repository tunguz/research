# Two free inputs force a sharp bound on a repeated ray

Take any number $m\ge3$ of inputs on one side and any finite number on the other. Allow arbitrary finite POVMs and any shared two-qutrit state. Suppose the positive joint support contains no deterministic response. Use a pure vector in the support and refine to rank one as in the [four-input reduction](../../round66/README.md#from-an-arbitrary-strategy-to-four-lists). The [rank argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) excludes singular vectors, so the original state is pure by the matrix pencil argument. Work in Schmidt coordinates with Alice conjugated. Both marginals are $G>0$ of trace one.

**Theorem.** Prescribe answers on all but two Alice inputs. In the physical Bob space take the span of all ranges of effects hit by at least one prescribed answer, meaning that its joint probability vanishes. This span has dimension at least two. If it is a plane with unit normal $p$, put
$$
 e=\frac{G^{-1/2}p}{\|G^{-1/2}p\|}.
$$
Then
$$
 e^*Ge\le\frac15,\qquad p^*Gp < \frac{1029}{5029}<0.204614 .
$$
Equality in the first bound requires $e=p$ up to phase and
$G=(2I-pp^*)/5$. Even the measurements on the two free inputs are restricted at equality, as described below.

In particular the first bound applies to a physical Alice direction occurring on $m-2$ inputs. A nonzero vector in each of the corresponding effect ranges can always be included as a small rank-one subeffect. The common steered ray is then $p$ and every hit range lies in $p^\perp$. This covers **three occurrences at five inputs and four at six** regardless of the weights. More generally, if $\lambda_{\min}(G)>1/5$, every prescription with two free inputs must hit ranges spanning three dimensions. This also holds at equality of that spectral threshold except at the spectrum $(1,2,2)/5$.

## Why two dimensions and a triple test are necessary

Let $r,s$ be choices of unit steered rays on the two remaining inputs, each with mean projector $G$ when sampled with its Born probabilities. Some Bob measurement blocks each completion. If all hit ranges of the prescription lie on a single line $n$, the sum of the effects hit by the prescription at this measurement equals $\lambda nn^*$ for a unit representative $n$ and some $0\le\lambda\le1$. Every remaining effect annihilates $r$ or $s$, so
$$
 |r^*s|^2=\lambda^2|r^*n|^2 |n^*s|^2 .
$$
Averaging over independent $r,s$ gives $\operatorname{tr}(G^2)\le(n^*Gn)^2$, impossible by full rank. This also rules out an empty hit set.

In the plane case all completions by the three rays $p,r,s$ are blockable. Each effect hit at a prescribed position annihilates $p$. Neither list contains $p$ since the opposite free list has a ray nonorthogonal to $p$, and two nonorthogonal rays cannot be blocked. Write a steered ray up to scale as $(x,2u)$ in coordinates $p\oplus p^\perp$, with $x\ge0$ and $u\in\mathbb C^2$ a unit vector. Use $(y,2v)$ for the other ray.

The [three-ray inequality](../../round51/geometry/PROOF.md#the-word-test) gives
$$
 \big|u^*v+xy/4\big|+xy/4\le1 .
$$
Indeed for squared overlaps $a,b$ with the pin and $c$ between the two other rays, it gives $\sqrt c+\sqrt{ab}\le\sqrt{(1-a)(1-b)}$. Let $n(u)$ be the unit Bloch vector of $u$, so $n(u)\cdot n(v)=2|u^*v|^2-1$. Use real inner products, taking the real part on complex vectors. Put $z=(n(u),xu)$ and $z'=(n(v),yv)$. Taking the real part inside the absolute value, and separately squaring after moving $xy/4$ to the right, yields
$$
 xy\le2(1-\operatorname{Re}u^*v),\qquad
 \Delta=1-z\cdot z'-xy\ge0 . \tag{1}
$$

## Reweighting the two lists

Multiply each Born probability by $4/(x^2+4)$ and normalize. This is weighting by squared projection to the plane, with common normalizing mass $1-p^*Gp$. Let $\mathbb E_i$ denote expectation in list $i$ with these new positive probabilities, using $x,u,z$ as generic names on either list. Both lists have the same quantities
$$
 S=\mathbb E_i x^2,\qquad h=\mathbb E_i xu,\qquad
 M=\mathbb E_i uu^*,\qquad f=\mathbb E_i z=(m_0,h).
$$
Thus $\operatorname{tr}M=1$ and
$$
 G=\frac{1}{S+4}\begin{pmatrix}S&2h^*\\2h&4M\end{pmatrix},
 \qquad e^*Ge=\frac{S-h^*M^{-1}h}{S+4}. \tag{2}
$$
Write $H=\|h\|^2$, $R=\|f\|^2$. Denote the means of $x$ by $a_1=a+b,a_2=a-b$, and those of $xz$ by $P_1=P+D,P_2=P-D$.

In (1) average the first inequality multiplied by $xy$, and the second multiplied by $1,x,y,xy$ separately. The lists are independent. This gives
$$
 \begin{aligned}
 S^2/2+H&\le a^2-b^2\le 1-R,\\
 0\le J&=\tfrac12\mathbb E[(x+y)\Delta]=-(S-1)a-P\cdot f,\\
 S^2&\le a^2-b^2-\|P\|^2+\|D\|^2 .
 \end{aligned}\tag{3}
$$
In particular $a>0$. We only have to consider $S\ge1$ in proving the theorem. Put $d=S-1$ and $V=S-a^2\le1/2$.

## A covariance bound on the plane

For $w\in\mathbb R^3$ use the traceless Hermitian matrix $Q(w)=w\cdot\sigma$ in the Pauli basis. Then $Q(w)^2=\|w\|^2I$ and $u^*Q(w)u=w\cdot n(u)$. Define a real-linear map $Kw=Q(w)h$ of norm $\sqrt H$. For $c\in\mathbb C^2$,
$$
 \mathbb E_i(z\cdot(w,c))^2
 \le\mathbb E_i\|Q(w)u+xc\|^2
 =\|w\|^2+2c\cdot Kw+S\|c\|^2 .
$$
Consequently the real second-moment operators satisfy
$$
 0\preceq C_i=\mathbb E_i zz^T\preceq
 B=\begin{pmatrix}I&K^T\\K&SI\end{pmatrix}\preceq L I,\qquad
 L=1+k,\quad k=\frac{d+\sqrt{d^2+4H}}{2}.
$$
Here $B$ is positive definite since $H\le 1/4$ by (3). Below, a subscript $n$ or $h$ denotes the first or second component of a real vector in this direct sum.

Put $U=P-af$. The two moments $\mathbb E_i(x-a)z$ are $U+D,U-D$. Cauchy–Schwarz against any fixed vector followed by $C_i\preceq B$ bounds the squared $B^{-1}$-norm of each by $\mathbb E_i(x-a)^2$. Averaging gives
$$
 U^TB^{-1}U+D^TB^{-1}D\le V. \tag{4}
$$
The same argument restricted to one block gives $\|D_n\|^2\le V$ and $\|D_h\|^2\le SV$.

## A first bound on the steered population

Using $B\preceq LI$ in (4) and then (3),
$$
 S d+b^2+\|P\|^2+\|U\|^2 \le k V.
$$
Since $P\cdot f\le-ad$, we have
$$
 \|P\|^2+\|U\|^2
 = 2\|P\|^2-2aP\cdot f+a^2R
 \ge a^2\big((2+4t)d+(1-2t^2)R\big)
$$
by $0\le\|P+ta f\|^2$, for $t=2/5$. Put $C=S^2/2+H$. Thus
$$
 Sd+C\big((2+4t)d+(1-2t^2)H\big)\le k(S-C). \tag{5}
$$
For fixed $H\ge0$ the left side minus the right side is strictly increasing in $d\ge0$ on $S-C\ge0$. Indeed $k$ increases by at most the increment in $d$, $S-C$ is nonincreasing and at most $1/2$, and $Sd$ increases at least as fast as $d$. The [rational check](verify.py) at $d=29/1000$ substitutes $H=k(k-d)$ and divides $0\le k\le1$ into 4096 intervals. This range suffices at that $d$ since $H\le1/4$. It uses a lower bound on $H$ at the left endpoint, clipped at zero, and the upper endpoint for the multiplier $k$ on the right. The left side exceeds the right by more than $7/10000$ throughout. Hence $S<1029/1000$ as claimed.

## Recovering the physical population

We prove $d\le 2H/3$. It suffices to treat $H\le87/2000$ by the preceding bound on $d$. Then $L\le49/40$. Retain the off-diagonal part of (4) by using $B^{-1}\succeq 2I-B$ on $D$ and $B^{-1}\succeq I/L$ on $U$. Combining with (3) gives
$$
 d(S-\|D_h\|^2)+b^2+\|P\|^2+\|U\|^2/L
 \le 2\sqrt H\|D_n\|\|D_h\|. \tag{6}
$$

For list one the conditional mean of $\Delta$ is $1-z\cdot f-a_2x$. Multiply by $xu$ and integrate. Interchanging the lists too and subtracting gives
$$
 aD_h-bP_h=-\tfrac12((C_1-C_2)f)_h-E,\qquad \|E\|\le J .
$$
Indeed the two residual vectors are the means of $xu\Delta$ and $yv\Delta$, whose half-difference has norm at most $J$ by $\Delta\ge0$. Since $-B\preceq C_1-C_2\preceq B$, the $h$ block of $(C_1-C_2)f$ has norm at most $\sqrt{SLR}$ by testing against vectors supported in that block and applying the operator norm bound after conjugating by $B^{-1/2}$. We get
$$
 a\|D_h\|\le |b|\|P\|+\tfrac12\sqrt{SLR}+\|P\|\sqrt R. \tag{7}
$$

Use $\|D_n\|\le\sqrt V\le a$, $S-\|D_h\|^2\ge S(1-V)\ge1/2$ and $\|U\|^2\ge a^2(R+2d)\ge R/2+d$. Insert (7) into (6). Minimizing $b^2+\|P\|^2-2\sqrt H\|P\|(|b|+\sqrt R)$ first over $|b|$ and then over $\|P\|$ gives the lower bound $-HR/(1-H)$. Consequently
$$
 \left(\tfrac12+\tfrac1L\right)d+
 \left(\tfrac1{2L}-\tfrac{H}{1-H}\right)R
 \le\sqrt{SLHR}.
$$
The coefficient of $R$ is positive. Completing the square in $\sqrt R$ and inserting the rational upper endpoints of $L,H,S$ bounds $d$ by a coefficient below $2/3$ times $H$. The checker tests this comparison exactly. Since $M\preceq I$, equation (2) now gives $e^*Ge\le1/5$ with strict inequality if $H>0$.

## Equality and a positive control

If $e^*Ge=1/5$, we must have $S=1$, $H=0$. Thus $k=0$ and the first inequality following (4) forces $b=0$, $P=U=0$, hence $f=0$ and $M=I/2$. This gives precisely the stated marginal. Also $J=0$, so whenever $x>0$ the conditional mean $1-a x$ of $\Delta$ must vanish. Each list therefore has only values $0,1/a$ for $x$. In particular each second component $\mathbb E_i x^2u$ vanishes since $x^2=x/a$.

If $a=1$, every free ray has squared overlap $1/5$ with the pin and $\Delta=0$ on each pair. Otherwise the first components of $\mathbb E_i(x-a)z$ have squared norm $1-a^2$ by (3)–(4), exactly the scalar variance. Equality in Cauchy–Schwarz forces $n(u)$ to have opposite unit values on $x=0$ and $x=1/a$. The mean is zero, so these events are equiprobable and $a^2=1/2$. The high-$x$ Bloch directions on the two lists are opposite by $P=0$.

The constant $1/5$ is sharp for the **two-free-input condition**. Use $e$ as the first axis and $G=\operatorname{diag}(1,2,2)/5$. The two physical bases are proportional to
$$
 \{(1,\pm1,0),(0,0,1)\},\qquad
 \{(1,0,\pm1),(0,1,0)\}.
$$
The [checker](verify.py) verifies both bases and five explicit Bob measurements blocking all nine completions with the pin fixed. This does not assert a game when all answers on every input are allowed.

Run here with standard-library Python and assertions enabled.

~~~sh
python3 -B verify.py
~~~

## At five projective inputs the endpoint is excluded

Suppose the repeated ray occurs at three of five projective qutrit inputs. Allow projective measurements with degeneracies, refining to orthonormal bases while retaining the prescribed ray. We claim that the marginal weight of this physical ray must be **strictly less** than $1/5$. Thus $\lambda_{\min}(G)\ge1/5$ rules out a triple occurrence. The opposite measurements are still arbitrary.

At equality the steering on $p^\perp$ is scalar. In each of the three bases through $p$, the two other choices give a pair of antipodal Bloch vectors on that plane. We will choose these other answers simultaneously.

First consider the case $a=1$. Both free physical bases have the form $(1,\sqrt2\,u_i)/\sqrt3$ or $(1,\sqrt2\,v_j)/\sqrt3$ for $1\le i,j\le 3$. Within each triple the two-dimensional vectors have pairwise inner products $-1/2$ and sum to zero. For $c=u_i^*v_j$ we have $2|c|^2+\operatorname{Re}c=1$ by $\Delta=0$, hence $c=-1/4+3\zeta/4$ for a unit complex number $\zeta$. In each row and column the three values of $\zeta$ sum to one, so some entry equals one. Indeed, including $-1$ gives four unit numbers summing to zero, which split into opposite pairs. To see this, the sum of any two that are not opposites determines that unordered pair uniquely on the unit circle, and the other pair has the negative sum.

Thus each row and column of the matrix of $c$ has an entry $1/2$. A row or column with two such entries has a third equal to $-1$, as desired. Otherwise relabel to place all the $1/2$ entries on the diagonal. Choose coordinates with the $u_i$ a real equilateral triple, possible by their Gram matrix. Write $v_i=Uu_i$ for a unitary $U$ by equality of Gram matrices. Since the three real projectors span the real symmetric two-by-two matrices, $u_i^*Uu_i=1/2$ forces
$$
 U=\tfrac12 I + z\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Unitarity gives $z=\pm\sqrt3/2$, so each $v_i$ is the negative of one $u_j$. In every case some pair of steered choices has the **same projected ray** on the plane, with outside masses both $1/5$.

In the other equality case each free list offers a planar direction and a high-$x$ direction. The high-$x$ direction from one and the planar direction from the other have the same projected ray by the opposite Bloch vectors proved above. Their outside masses are $1/3$ and zero.

Let $v$ now denote the unit Bloch vector of the common projected ray. There exists a unit Bloch vector $t$ such that
$$
 t\cdot v>23/32,\qquad |t\cdot b_i|>1/4
$$
for all three companion axes $b_i$. Indeed a closed band $|t\cdot b|\le h$ on the sphere has angular width $2\arcsin h$. The three bands about the companion equators and the band $|t\cdot v|\le23/32$ have total width below $\pi$, since $\cos(3\arcsin(1/4))=3\sqrt{15}/16>23/32$. By [Jiang and Polyanskii, Theorem 1](https://arxiv.org/pdf/1703.10550#page=2), such bands cannot cover the sphere. Reverse the sign of $t$ if necessary and choose the positive companion on each axis.

Every mixture of this word now has purity above $1/2$. To check, let $\beta$ be the normal mass, $w$ the unnormalized planar Bloch vector and $c$ the off-diagonal block coupling the plane to its normal. Twice the purity minus one equals
$$
 \|w\|^2-2\beta+3\beta^2+4\|c\|^2 .
$$
In the first case let $\lambda$ be the total coefficient of both free rays. Then $\beta=\lambda/5$, and
$$
 t\cdot w>(1-\lambda)/4+23\lambda/40.
$$
Dropping the last term and using this strict bound gives twice the purity minus one strictly greater than $(10-19\lambda)^2/1600$. In the second case let $\lambda$ be the coefficient of the one nonplanar ray. Then $\beta=\lambda/3$, $\|c\|^2=2\lambda^2/9$ and $t\cdot w>(1-\lambda)/4+23\lambda/48$. The resulting quadratic lower bound has positive leading coefficient and negative discriminant. Both cases contradict the [word purity test](../../round38/strong/PURITY.md). The checker tests the width comparison and both quadratic calculations exactly.
