# An explicit all-state exclusion when the fifth basis nearly contains the common perpendicular

Use axes $(a,b,c)$ with $a,c$ the repeated perpendicular rays and $b$ their common perpendicular. Consider two bases through $a$, two through $c$ and one through $b$, with arbitrary complex rotations. Every configuration within maximum matched projector operator distance $\delta\le1/10000$ of these five nominal bases is excluded at **every** shared state, for every finite set of Bob POVMs. This allows the repeated occurrences to split. In particular, with the first four actual bases exactly through perpendicular anchors, a fifth ray at distance at most $1/10000$ from $b$ suffices. Rotate that ray to $b$ by the least-angle unitary in their span, fixing its perpendicular. The convex hull of the rotation eigenvalues $1,e^{i\theta},e^{-i\theta}$ lies in $\operatorname{Re}z\ge\cos\theta$, so every ray in the fifth basis moves by projector distance at most $\sin\theta$.

At the exact centre one may append the basis $(a,b,c)$ to obtain Round 17 type 39. Its word obstruction already excludes all states, including for degenerate choices of the rotations by its geometric proof. The following estimates quantify how far that obstruction persists in the space of the original five bases. [Type 39 separators](../../round17/type39/PROOF.md) · [Recorded nominal and perturbed word estimates](../../round19/pairs/PROOF.md)

## Cost of moving the projectors

Suppose all measured words admit positive decompositions at a single trace-one $G$. For any nominal word, compress each positive summand to the nominal perpendicular plane corresponding to its assigned slot. For a positive summand $F$ on an actual perpendicular, the operator error is at most $2\delta\operatorname{tr}F$ by expanding $F-PFP=(I-P)F+PF(I-P)$. The compressed sum thus differs from $G$ by at most $2\delta$ in operator norm. If a Hermitian $H$ is nonnegative on the relevant nominal perpendicular planes, this gives $\operatorname{tr}(HG)\ge-2\delta\|H\|_1$. The extra central basis used to construct the type 39 separators can be deleted from each nominal word.

Write $p_a,p_b,p_c$ for the diagonal of $G$. For either choice of two distinct coordinate axes consider a traceless Hermitian $J$ supported on their plane, with zero diagonal and one off-diagonal entry of modulus one. In every nominal basis through the remaining axis, select a companion with nonpositive $J$ expectation. In bases through the other two axes select the appropriate axis, of expectation zero. Each selected perpendicular plane has nonnegative compression of $J$. As $\|J\|_1=2$, varying its phase gives $|G_{ij}|\le2\delta$ for each pair. Consequently $\|G-G_0\|_{\rm op}\le4\delta$ for $G_0=\operatorname{diag}(p_a,p_b,p_c)$, by its maximum absolute row sum. Each word separator therefore obeys
$$
 \operatorname{tr}(HG_0)\ge -6\delta\|H\|_1. \tag{3}
$$
The matrix norm $\|H\|_1$ denotes the trace norm. In the constructions $H=-\operatorname{adj}K$, so $\|H\|_1\le\|K\|_F^2$ by bounding the sum of absolute eigenvalue products.

## Stable population and tilt inequalities

Interchange $a,c$ so $p_a\ge p_c$. All three populations are positive by full rank. We first show $p_b>p_a$. In the $(a,b)$ plane use the Round 17 block $n\cdot\sigma-tI$ with $0<t<1/2$. The three-zone argument allows a direction with $n_z=d>t$ (toward $a$) and absolute dot products bigger than $t$ on both rotating axes. Put $A=d-t$, $T=-p_a(d+t)+p_b(d-t)$. The full $K$ has $K_{cc}=-C$, $K_{bc}=0$, and coupling $|K_{ac}|=(C-A)/2$. For $C\ge A$ its phase can always be chosen to admit a selected outcome from the basis through $b$, while the two other pairs admit their Bloch selections or $a$. Its dual has nominal trace
$$
  CT+p_b(C-A)^2/4+p_c(1-t^2).
$$
These constructions, including the negative $(b,c)$ block, are those in the type 39 proof. If $p_a\ge p_b$, take $C=A+4t$, so $T\le-2t p_a$ and this trace is at most $(1-5t^2)p_a$. As $t\uparrow1/2$ the upper limit is at most $-p_a/4\le-1/12$. But $\|K\|_F^2=2(1+t^2)+C^2+2(2t)^2\le15$ and $6\delta\cdot15<1/12$, contrary to (3).

Now set $x=p_a/p_b$ and $y=p_c/p_b$, so $0<y\le x<1$ and $p_b=1/(1+x+y)>1/3$. Use $\eta=1/28$ as a common allowance in the following necessary inequalities. Let $u$ and $v$ be the smaller absolute axial Bloch components among the two rotating pairs in $(a,b)$ and $(c,b)$ respectively. These tilt parameters lie in $[0,1]$.
$$
\begin{aligned}
 x+y &\ge 32/25-\eta,\\
 3y/4 +\eta &\ge \min\{x^2,(9x^2-3x)/4\},\\
 y+\eta &\ge 2(1-u)x^2,\qquad x+\eta\ge 2(1-v)y^2,\\
 1 &\le x(1-u)/(1+u)+y(1-v)/(1+v)+\eta .
\end{aligned} \tag{4}
$$

For the first bound, the phase choice in Round 17 gives a separator with $K_{bb}=1$, $K_{aa}=K_{cc}=-2$, two couplings of modulus $3/(2\sqrt2)$, and $K_{ac}=0$. Its dual trace is $-4p_b+(25/8)(p_a+p_c)$. Its squared Frobenius norm for $K$ is $27/2$. Inequality (3) limits the error after scaling by $8/(25p_b)$ to less than $\eta$.

For the next two bounds take $C=A-2T/p_b$ whenever $T<0$. The nominal dual trace is $AT-T^2/p_b+p_c(1-t^2)$. Throughout these constructions $0<t\le1/\sqrt3$ and $d\ge t$. Since $x<1$, $-T/p_b=x(d+t)-(d-t)\le2t$ and $C\le d+3t$. Hence $\|K\|_F^2\le 2(1+t^2)+(d+3t)^2+2(2t)^2<13$. Write $E=6\delta\cdot13$. The resulting inequality can be expressed as
$$
 y(1-t^2)+E/p_b\ \ge\ x(d+t)\big[(x+1)t-(1-x)d\big].
$$
When $T\ge0$ the right side is nonpositive and this inequality is automatic. For the zone bound take $t\uparrow1/2$. The right side is concave in $d$ since $x<1$. Its endpoint values at $d=t,1$ tend to $x^2$ and $(9x^2-3x)/4$. For the tilt bound the sign construction in Round 17 gives $d=\sqrt{(1-u)/(3-u)}$, all three absolute dot products at least $d$, and one may take $t\uparrow d$. Then $4d^2/(1-d^2)=2(1-u)$. At $u=1$ the bound is automatic. Exchange $a,c$ for the second tilt bound. All these errors fit within $3E/(2p_b)<\eta$.

For the last bound use a diagonal $H$ with entries $((1-u)/(1+u),-1,(1-v)/(1+v))$ in axis order $(a,b,c)$, where the first entry corresponds to the tilt in the $(a,b)$ plane. Its compression is nonnegative on the perpendicular of $b$. In each rotating basis in $(a,b)$ there is an outcome whose squared $b$ component is at least $(1+u)/2$. The perpendicular qubit line has nonnegative expectation of $H$, and the remaining coordinate direction has nonnegative expectation too. The other plane obeys the same argument. This includes unit tilts exactly and $\|H\|_1\le3$. Apply (3) and $18\delta/p_b<\eta$.

## Rational replay

On a closed rectangle $x\in[A,B]$, $y\in[C,D]$, the program discards violations of ordering, the population sum, or the zone inequality by interval bounds. Otherwise put $q=\min(1,(D+\eta)/(2A^2))$, taking $q=1$ at $A=0$. The first tilt inequality gives $(1-u)/(1+u)\le q/(2-q)$. Exchange the two coordinate intervals for the corresponding bound on $v$. If the upper bound for the final right side is below one the entire rectangle is excluded. Bisect each remaining rectangle and verify both closed children. Starting from the entire unit square, all 227 leaves close. [Exact verifier](verify.py)

## When the fifth outcome approaches a repeated ray

There is a second all-state neighbourhood when the fifth basis contains either repeated ray. Let $u$ be that ray and let $v$ be the orthogonal repeated ray, with $w$ perpendicular to both. At the nominal geometry three bases contain $u$ and two contain $v$. Allow the five actual bases to move by maximum matched projector distance $\delta\le1/20000$ from these. As above it suffices that a fifth actual ray be that close to $u$ if the other four bases already satisfy the nominations.

In $v^\perp$ consider any zero-diagonal Hermitian $J$ with off-diagonal entry of modulus one. Select $u$ from each of its three bases. In either basis through $v$, select a companion whose perpendicular line in the qubit plane gives nonnegative $J$ expectation. Then every selected full perpendicular plane has nonnegative compression of $J$. Applying the transfer bound for every phase again gives $|u^*Gw|\le 2\delta$.

Now take $H$ supported in $(u,w)$ with diagonal $(-1,e)$ for $e=1/400$ and off-diagonal modulus $h=10$. Its compression on $u^\perp$ is positive semidefinite. We can choose the phase of its off-diagonal entry so **both** rotating qubit bases in this plane have an outcome with nonnegative $H$ expectation. Select the *other* companion in each so that its perpendicular plane has positive semidefinite compression. Indeed orient the rotating Bloch axes toward $w$, with axial coordinate $s\ge0$. For each rotating pair and its azimuth $\phi$ the phase condition is
$$
 |(1+e)s+2h\sqrt{1-s^2}\cos(\theta-\phi)|\ \ge 1-e .
$$
If $(1+e)s\ge1-e$, the half circle giving a nonnegative cosine suffices. Otherwise set $r=2h\sqrt{1-s^2}$ and $A=(1-e-(1+e)s)/r$, $B=(1-e+(1+e)s)/r$. Both are nonnegative. Their squared sum is at most one because
$$
 2[(1-e)^2+(1+e)^2s^2]\le4h^2(1-s^2)
$$
holds even at the larger endpoint $s=(1-e)/(1+e)$. Hence the open failing set of phases has length $2(\arcsin A+\arcsin B)\le\pi$. Two such open failing sets cannot cover the circle, since a cover would require zero overlap in length yet disjoint open sets cannot cover a connected circle. This includes coincident or coordinate companion pairs.

A viable marginal for five qutrit bases has $\lambda_{\min}>2/327$ and $\lambda_{\max}<2/3$. Thus
$$
 \operatorname{tr}(HG)<-2/327+(2/3)e+4h\delta .
$$
On the other hand, the compression transfer requires $\operatorname{tr}(HG)\ge-2\delta\|H\|_1\ge-2\delta(1+e+2h)$. The two bounds contradict one another already at $\delta=1/20000$. [Five-setting eigenvalue bounds](../../round7/t5_step6/REPORT.md) · [Exact phase and transfer margins](verify.py)
