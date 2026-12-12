# A joint ellipsoid bound independent of the companion bases

Let $u,v$ be the two perpendicular repeated rays and $w$ their common perpendicular. In the type 3 profile each repeated ray occurs in two of Alice's first four bases. Allow arbitrary complex companion bases, any finite fifth Alice POVM, pure or mixed states and any finite family of finite Bob POVMs.

A necessary condition for a perfect quantum strategy with no perfect classical strategy is that Alice's marginal be nonsingular. See the [positive decomposition argument](../../round16/planes/PROOF.md). Scale the marginal so $G_{ww}=1$ and choose phases so $G_{uw}=h\ge0$ and $G_{vw}=g\ge0$. Write
$$
 G=\begin{pmatrix}A&b\\ b^*&1\end{pmatrix},\quad
 A=\begin{pmatrix}x&c\\\bar c&y\end{pmatrix},\quad
 b=\binom{h}{g},\quad B=\operatorname{adj} A,\quad
 s=x+y,\quad P=xy-|c|^2 .
$$
Let $\gamma$ be the unique positive root of
$$
 64s\gamma^3+48P\gamma^2=P^2 .
$$
Then every such strategy must satisfy the **strict** condition
$$
 \boxed{\displaystyle \lambda_{\max}(G)<s+\gamma}\quad\Longleftrightarrow\quad s+\gamma-1>b^*(B+\gamma I)^{-1}b . \tag{1}
$$
The equivalence follows by taking the Schur complement of the positive definite anchor block $B+\gamma I$ in $(s+\gamma)I-G$, since $B=sI-A$. The same inequality holds in arbitrary units on replacing $1$ on the left by $G_{ww}$, since $\gamma$ scales linearly with $G$. In scalar form with $G_{ww}=1$ this requires
$$
 (s+\gamma-1)(P+s\gamma+\gamma^2)>
 (x+\gamma)h^2+(y+\gamma)g^2+2hg\Re c .
$$
Since $\gamma\le\sqrt P/8\le s/16$, this proves $x+y>16/17$. In trace-one units the population of $w$ is **strictly below $17/33$**. The earlier [population bound](../../round23/planar/PROOF.md#an-arbitrary-eigenbasis-upper-bound-on-the-common-perpendicular) was $4/(3+\sqrt{17})$. A second direct consequence of (1) is $h^2+g^2<(\lambda_{\max}(A)+\gamma)(s+\gamma-1)$.

## Joint forms with zero trace against the marginal

Assume no perfect classical strategy exists. Refine the fifth measurement into rank-one effects $p_f ff^*$ with unit vectors $f$, positive weights and $\sum p_f ff^*=I$. Every Alice word requires a decomposition of $G$ into positive summands, one supported on the perpendicular to each selected ray. For a mixed state this follows by grouping the conditional Bob outcomes. Refinement preserves necessity since the support of each refined effect lies in that of its original effect.

For $z=(\zeta,\eta)^T\in\mathbb C^2$ use the [joint construction](../../round34/moment/PROOF.md#coupling-the-two-forms) with both local diagonals equal to one. Put
$$
 H(z)=\begin{pmatrix}
 1+|\eta|^2&-\zeta\bar\eta&\zeta\\
 -\bar\zeta\eta&1+|\zeta|^2&\eta\\
 \bar\zeta&\bar\eta&-1
 \end{pmatrix},\qquad D=1+z^*z .
$$
The anchor block is positive definite with determinant $D$, and $\det H=-D^2$. Thus $H$ has two positive and one negative eigenvalue. We have
$$
 \operatorname{adj}H=D\begin{pmatrix}-I_2&-z\\-z^*&1\end{pmatrix},\qquad
 T(z)=\operatorname{tr}(GH)=s-1+z^*Bz+2\Re z^* b .
$$
For $i=u,v$ let $j$ be the other anchor, and consider one old basis through $j$. On $(i,w)$ use the traceless form
$$
 L_i=\begin{pmatrix}1&z_i\\ \bar z_i&-1\end{pmatrix}.
$$
Choose a unit companion $e$ with $e^*L_i e\ge0$ and select its orthogonal mate in the word. The compression of $H$ to the selected perpendicular $\operatorname{span}(j,e)$ has determinant $D e^*L_i e$ and positive $jj$ entry. These four selections are always possible.

Put $\ell=B^{-1}b$, $r^2=1-s+b^*B^{-1}b$. For $r^2>0$, the set $T(z)=0$ is the ellipsoid
$$
 (z+\ell)^* B(z+\ell)=r^2 .
$$
Take any fifth ray $f=(f_A,f_w)^T$ with $f_w\ne0$ and define $u_f=f_A/f_w$. **For every $z$ on this ellipsoid** we claim
$$
 f^*\operatorname{adj}(H(z))f
 =D|f_w|^2(1-\|u_f\|^2-2\Re u_f^* z)<0 . \tag{2}
$$

### Why equality cannot survive

Suppose instead that the expression in (2) is nonnegative. It is the determinant of the compression of $H$ to $f^\perp$. That compression has a positive eigenvalue by interlacing, so is positive semidefinite. The five compressed forms are now all positive semidefinite. Since $T(z)=0$, every positive summand of the selected word decomposition must be supported on the kernel of its compression. Each such kernel has dimension at most one.

Consider the real tangent hyperplane
$$
 \mathcal V=\{\dot z:\Re (Bz+b)^*\dot z=0\}
$$
where $\operatorname{tr}(\dot H G)=0$. At any rank-one positive semidefinite compression the derivative of its determinant is its positive eigenvalue times the variation evaluated on a unit kernel vector. The selected perpendicular stays fixed in this calculation.

For any old companion pair with both $L_i$ expectations zero, the two possible compressed determinants have opposite derivatives on $\mathcal V$. They are
$$
 \pm 2D\Re(\bar e_i e_w\,\dot z_i)
$$
for one choice of companion $e$. Both components of $e$ are nonzero because the two diagonal entries of $L_i$ are $1,-1$. Choose a single tangent vector avoiding the zero hyperplanes of every one of these functionals that is nonzero on $\mathcal V$. This is possible because a finite union of proper linear subspaces cannot cover $\mathcal V$. If the fifth determinant vanishes, reverse the tangent vector if necessary so the fifth determinant derivative is nonnegative. Its kernel contribution to $\operatorname{tr}(\dot H G)$ is then nonnegative. If the fifth determinant is positive its summand already vanishes. For each old pair with a nonzero derivative, select the mate giving the positive derivative. Pairs with a strictly positive expectation already give zero summands by selecting the corresponding mate.

It remains to treat pairs with zero expectations and identically zero derivative on $\mathcal V$. Their nonzero real derivative functionals are proportional to the normal functional $\Re (Bz+b)^*\dot z$, which is nonzero since $r>0$. As each depends on just one complex coordinate $\dot z_i$, these pairs can occur in only one of the two companion planes. All such pairs there coincide. In fact their complex products $\bar e_i e_w$ are real multiples of one another, and the condition
$$
 |e_i|^2-|e_w|^2=-2\Re(\bar e_i e_w z_i)
$$
then makes the corresponding unit Bloch vectors equal up to sign. Choose the same mate for every such pair. Their allowed kernels are a single common line.

Take a decomposition of the word with the choices just made. Its summands are fixed when evaluating $\operatorname{tr}(\dot H G)=0$. The positive derivatives force the corresponding kernel weights to vanish, since all remaining contributions are nonnegative. Thus at most one old kernel line and one fifth kernel line can contribute, contradicting $\operatorname{rank}G=3$. This proves (2).

## From individual rays to the marginal

Divide (2) by $D|f_w|^2$ and maximize over the ellipsoid. For $p=u_f$ this gives
$$
 \|p\|^2-2\Re p^*\ell-1> 2r\sqrt{p^*B^{-1}p}. \tag{3}
$$
The right side follows by Cauchy–Schwarz, with equality attained in the maximization. To use fifth completeness, define
$$
 Q=\frac{B^{1/3}}{\operatorname{tr}(B^{1/3})},\qquad
 \gamma=\frac{P^{2/3}}{4\operatorname{tr}(B^{1/3})},\qquad
 m=2Q(I+Q)^{-1}\ell .
$$
If the eigenvalues of $B$ are $\alpha^3,\beta^3$, then $\alpha^3+\beta^3=s$ and $(\alpha\beta)^3=P$. Substitution gives the cubic above and $\gamma\le\sqrt P/8$ by $\alpha+\beta\ge2\sqrt{\alpha\beta}$. We also obtain
$$
 0<Q<I,\quad \operatorname{tr}Q=1,\quad
 B(I-Q)^2=4\gamma Q,\quad 4Q(I+Q)^{-2}=B(B+\gamma I)^{-1}.
$$
Consequently
$$
 r^2-\gamma(1+m^*Q^{-1}m)=1-s-\gamma+b^*(B+\gamma I)^{-1}b .
$$
If (1) fails, then $r^2\ge\gamma(1+m^*Q^{-1}m)>0$, so the ellipsoid and (3) apply.

Suppose $p^*Qp\le1+2\Re p^*m$. Set
$$
 v_0=(I-Q)p-2(\ell-m)=(I-Q)(p-Q^{-1}m).
$$
Completing the square gives
$$
 v_0^*Bv_0=4\gamma(p-Q^{-1}m)^*Q(p-Q^{-1}m)
 \le4\gamma(1+m^*Q^{-1}m)\le4r^2 .
$$
But then
$$
 \|p\|^2-2\Re p^*\ell-1\le\Re p^*v_0\le2r\sqrt{p^*B^{-1}p},
$$
contradicting (3). Thus every fifth ray obeys
$$
 f_A^*Qf_A>|f_w|^2+2\Re(f_A^*m f_w).
$$
The inequality is automatic when $f_w=0$ since $Q$ is positive definite. Summing with weights $p_f$ gives $\operatorname{tr}Q>1$, a contradiction. This proves (1).

## A two-real-parameter strengthening

There is a family of strict tests that includes (1). Choose **any** complex number $\rho$ with $|\rho|<1$ and write
$$
 T=\begin{pmatrix}1&\rho\\\bar\rho&1\end{pmatrix},\quad
 \Gamma=\operatorname{diag}(T,1),\quad
 G'=\Gamma^{-1/2}G\Gamma^{-1/2}=
 \begin{pmatrix}A'&b'\\ b'^*&1\end{pmatrix},\qquad C=\operatorname{adj}A'.
$$
In particular
$$
 d=1-|\rho|^2,\qquad a=\operatorname{tr}A'=\frac{s-2\Re(\bar\rho c)}{d},\qquad
 p=\det A'=P/d.
$$
For $t>0$ let
$$
 Q_t=(\sqrt{C+tI}-\sqrt{t}I)(\sqrt{C+tI}+\sqrt{t}I)^{-1}.
$$
Let $\gamma_T$ be the unique positive number satisfying $\operatorname{tr}(T Q_{\gamma_T})=1$. Indeed both eigenvalues of $Q_t$ decrease strictly from one to zero in a fixed eigenbasis, and $\operatorname{tr}T=2$. Then
$$
 \boxed{\displaystyle \lambda_{\max}(G')<a+\gamma_T .} \tag{4}
$$
Equivalently $G\prec (a+\gamma_T)\Gamma$. This is a test of the original marginal and keeps Alice's actual bases fixed.

### Why the same proof works

Replace $H(z)$ in the word argument by $H_T=\Gamma^{-1/2}H(z)\Gamma^{-1/2}$. It has the same inertia, $\operatorname{tr}(G H_T)=\operatorname{tr}(G'H)$ and
$$
 \operatorname{adj} H_T=\frac{D}{d}\begin{pmatrix}-T&-Z\\-Z^*&1\end{pmatrix},\qquad Z=T^{1/2}z .
$$
For an old basis through either $j$, use $L_i$ with $Z_i$ in place of $z_i$. If the selected outcome is the mate $e'$ of $e$ on $(i,w)$, its compression determinant is
$$
 e'^*\operatorname{adj}H_T e'=-(D/d)e'^*L_i e'=(D/d)e^*L_i e.
$$
This checks both signs and either plane because $T_{ii}=1$ and $L_i$ is traceless. Interlacing still supplies the positive eigenvalue. The two coordinates $\dot Z_i$ are independent complex coordinates on the space of variations before imposing tangency. Thus the tangent argument applies unchanged, with the single real normal taken from $G'$ and the two old functionals evaluated at $\dot Z_i$. The fifth determinant is computed on $f'=\Gamma^{1/2}f$ with the original adjugate divided by $d$, and $\sum_f p_f f'f'^*=\Gamma$.

Apply the ellipsoid and centering argument with $G',C,f'$ in place of $G,B,f$ and set $Q=Q_{\gamma_T}$. The two identities
$$
 C(I-Q)^2=4\gamma_T Q,\qquad 4Q(I+Q)^{-2}=C(C+\gamma_T I)^{-1}
$$
hold eigenvalue by eigenvalue. The contradiction at the final sum is now $\operatorname{tr}(TQ)>1$. This proves (4).

### Simple bounds with a favorable choice of $T$

When $a\le s$, one has
$$
 \gamma_T\le\gamma(a,p)\le\frac{\sqrt p}{8}\le \frac{a}{16},
$$
where $\gamma(a,p)$ denotes the positive cubic root used in (1) with $a,p$ in place of $s,P$. Indeed $\operatorname{tr}(TC)=2a-s\le a=\operatorname{tr} C$. In an eigenbasis of $C$, the larger eigenvalue therefore receives a diagonal weight of $T$ at most one if the two eigenvalues are unequal. Since $Q_t$ increases with the eigenvalue of $C$, $\operatorname{tr}(TQ_t)\le\operatorname{tr}Q_t$ also in the equal case. The latter trace is one at $t=\gamma(a,p)$.

In particular set $a_0=(s+\sqrt{s^2-4|c|^2})/2$. This satisfies $a_0>|c|$ because $s>2|c|$. The choice $\rho=c/a_0$ minimizes $a$ with $a=a_0$, by
$$
 d(a-a_0)=a_0|\rho-c/a_0|^2 .
$$
As $G'_{ww}=1$, (4) yields $a_0>16/17$. Thus
$$
 \boxed{\displaystyle |c|^2<\frac{16}{17}\left(s-\frac{16}{17}\right)\qquad\text{if }s\le\frac{32}{17}.}
$$
At $s=32/17$ the inequality also follows from $P>0$.

### Evaluating the full bound exactly

For $t\ge0$ define $R=\sqrt{p+at+t^2}$ and $U=\sqrt{a+2t+2R}$. The square root of $C+tI$ equals $(C+(t+R)I)/U$ by its characteristic equation. Since $\operatorname{tr}(TC^{-1})=s/p$,
$$
 \operatorname{tr}(TQ_t)-1
 =1+2ts/p-\frac{2\sqrt t}{U}\left(2+(t+R)s/p\right).
$$
Multiplying by $pU$ and comparing squares of two nonnegative terms shows that its sign is the sign of
$$
 J(t)=ap-14pt+4s(a-s)t-8st^2+2(p-4st)R .
$$
On the other hand, by the Schur complement $\lambda_{\max}(G')<a+t$ is equivalent to positivity of
$$
 F(t)=(a+t-1)(p+at+t^2)-b'^*(A'+tI)b' .
$$
Here $\|b'\|^2=b^*T^{-1}b$ and $b'^*A'b'=b^*T^{-1}A T^{-1}b$, both rational on rational input. As $F(t)/(p+at+t^2)$ increases strictly for $t\ge0$, (4) holds automatically if $F(0)\ge0$. Otherwise $F$ has a unique positive zero $t_0$, simple, and (4) requires $J(t_0)>0$. The sign of a sum $L+M R$ at $t_0$ follows from the signs of $L,M,L^2-M^2R^2$ there. Each sign can be tested by polynomial greatest common divisor for equality, followed when needed by rational bisection and interval evaluation. The test terminates since a polynomial nonzero at $t_0$ has strictly signed interval evaluation for sufficiently small brackets.

## Exact checks

Run `python3 -B verify.py` from this directory. The [standalone checker](verify.py) expands the matrix, compression and scalar identities in integer polynomials and tests the strict boundary. The geometric and averaging arguments above are analytic.

To test a rational matrix, append the six entries $x,y,h,g,\Re c,\Im c$ in this order. Optionally append $\Re\rho,\Im\rho$ to test (4) for a particular $T$ instead of (1). Examples with $G_{ww}=1$ are

- `python3 -B verify.py 8/17 8/17 0 0 0 0` checks the diagonal equality case $x=y=8/17$.
- `python3 -B verify.py 1/2 1/2 0 0 1/4 0 1/4 0` excludes a marginal passing (1).

The program checks positive definiteness. Passing any one of these necessary conditions does not establish viability.
