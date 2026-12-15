# A repeated eigenray with three Fourier bases

**Five against eight.** Suppose two Alice inputs have a common weight-one rank-one effect $ee^*$, and their remaining effects are arbitrary. In coordinates with $e$ the first axis, let the three other inputs be the three bases of unit vectors proportional to
$$
 (1,t_{ij}),\qquad
 t_{ij}=(\omega^{i+j},\omega^{i-j})=\sqrt2\,\omega^i u_j,
 \quad \omega=\exp(2\pi i/3),\quad i,j=0,1,2 .
$$
Here $i$ specifies the input and $j$ the answer. Allow parallel splitting and relabelings. Suppose $e$ is a marginal eigenray. Then **at most eight arbitrary opposing POVMs admit a deterministic response** in the positive support. The two non-pinned eigenvalues and the eigenvectors on the plane are free.

In any putative obstruction the state is pure. Indeed every vector in its support preserves all zeros and singular vectors give a response by the [rank argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover). Two independent invertible coefficient matrices would have a nonzero singular linear combination over the complex numbers. Use conditional coordinates on Alice. Each Bob input resolves her marginal $G=\operatorname{diag}(g,A)>0$ into positive matrices, which we may split into rank-one slots. A word picks one ray per Alice input. A blocker has each slot perpendicular to some ray in the word. All words must have blockers. Equivalently we may use steered rays $G^{1/2}a/\|G^{1/2}a\|$ with the slots whitened by $G^{-1/2}$ to resolve $I$.

The proof uses both choices on the two special inputs. Taking $e$ twice forces a large trine value $u_j^*Au_j$. Then selecting two answers in the plane instead yields an unblocked word for **any number** of opposing inputs.

## The eighteen pinned words

With $e$ chosen twice consider the 18 words in which exactly two of the three Fourier labels are equal. Some Bob input must block at least three of them. Its slots with nonzero first coordinate can be written as $(1,z)$ with weights summing to $g$. Use those weights divided by $g$ as probabilities. The first column of the resolution and positivity of the remaining slots give
$$
 \mathbb E z=0,\qquad A\succeq g\,\mathbb E zz^* .
$$
Each such $z$ must satisfy $t_{ij}^* z=-1$ for at least one position of each word blocked.

The [integer check](verify.py) runs through the 816 triples of words. For each one it either rules out a mean of zero or proves
$$
 \mathbb E zz^*\succeq 2u_j u_j^*\quad\text{for some } j. \tag{1}
$$
All computations are on pairs of integer coefficients in the basis $1,\omega$. Any two different equations have either no solution or one joint solution among the fifteen vectors
$$
 \{t_{ij}\}\ \cup\ \{(0,-\omega^i),(-\omega^i,0)\}.
$$
The checker verifies this for every pair by a determinant and substitution. It keeps only vectors hitting all three words.

* If no position is common to all three words, every possible $z$ solves two different equations. In 594 cases a real linear functional on the four integer coordinates, with coefficients from $-2$ to $2$, is strictly positive on the retained vectors. In 42 cases there are three vectors on one complex line, with squared norms two and sum zero. They form a nondegenerate real triangle. An optional fourth vector off the complex line must have weight zero by taking the mean modulo that line. The other three have equal weights, giving (1).
* Otherwise exactly one position is common. Write $t$ for its tail. Allow the entire affine line $t^*z=-1$ and the finite solutions outside it. In 162 cases the latter have $t^*z$ with imaginary parts strictly of one sign, or there are none. Mean zero is impossible. In the other 18 cases there are two outside solutions $z_1,z_2$ with $t^*z$ taking values $-\omega,-\omega^2$. These two points and the affine line must each have mass $1/3$. The conditional mean on the line equals $-z_1-z_2$. Replacing that group by its mean can only decrease $\mathbb E zz^*$ in the matrix order. The three resulting vectors lie on one trine line and all have squared norm two, again giving (1).

Thus $\max_j u_j^*Au_j\ge 2g$. The argument needs no bound on the number of slots or assumptions about the unpinned effects.

## A qubit selection lemma

Let two finite lists of unit Bloch vectors have positive probabilities and the same mean $m$. Let $v$ be unit with $m\cdot v\ge0$. There exist choices $a,b$ from the two lists such that **every** $n$ on their closed segment satisfies
$$
 |n|+\beta v\cdot n>c,\qquad c=1/3,\quad\beta=4/3 . \tag{2}
$$

Choose $a$ maximizing $(v+m)\cdot a$. For $x=v\cdot a$ and $y=m\cdot a$ this gives $x+y\ge v\cdot m+|m|^2\ge0$ and $x\ge |m|^2-|m|\ge-1/4$. Thus $r=c-\beta x$ satisfies $-1\le r<1$. If for some unit $k$ with $k\cdot a>r$ and some $b$ we have $(k+\beta v)\cdot b>c$, the same strict inequality holds on the segment by linearity, proving (2).

Otherwise for each $b$ the supremum of $k\cdot b$ over the indicated cap is at most $c-\beta v\cdot b$. Writing $t=a\cdot b$, the supremum equals
$$
 F(t)=
 \begin{cases}
 rt+\sqrt{(1-r^2)(1-t^2)}& t<r,\\
 1& t\ge r .
 \end{cases}
$$
This follows by resolving the component perpendicular to $a$ along that of $b$ and using the closure of the cap. The function is concave and lies above the chord $\big(1-r+(1+r)t\big)/2$. Averaging over $b$ therefore gives
$$
 2c\ge 1-c+\beta(x+y-xy+2v\cdot m).
$$
Here $2c=1-c$ and $x+y-xy\ge0$, with equality only for $x=y=0$. Indeed if $xy\le0$ use $x+y\ge0$, and otherwise both are positive and at most one in value. Equality forces $m=0$, $r=1/3$ and all $t$ equal to $1$ or $-1$, since the chord lies strictly below $F$ in the interior for that $r$. The zero mean then requires $b=a$ among the choices. Taking $k=a$ gives the forbidden strict inequality since $x=0$. This proves (2).

## Using the other answers

More generally, suppose two steered lists each contain a selection of rays in the same complex plane with a common Bloch mean $m$ under some positive probabilities. On **all** other inputs suppose one can pick rays whose projections to this plane have the same direction, with Bloch vector $v$ satisfying $v\cdot m\ge0$, each with squared norm outside the plane at most $1/5$. Then a deterministic response exists for any number of Bob settings.

To prove this, take the two choices from (2) and use the indicated rays at the other inputs. Any convex mixture of the selected projectors, after dropping off-diagonal blocks between the plane and its normal, has normal mass $\gamma t/(1+t)$ and plane Bloch numerator
$$
 \frac{n+t(1-\gamma)v}{1+t}.
$$
Here $1:t$ are the masses from the two planar choices and all the others, $n$ belongs to the segment in (2) and $\gamma\le1/5$ is the average normal mass among the other choices. For a two-by-two block $(sI+w\cdot\sigma)/2$ the purity contribution is $(s^2+|w|^2)/2$. Thus twice the excess of the full purity above $1/2$, times $(1+t)^2$, is at least
$$
 |n|^2+2t((1-\gamma)v\cdot n-\gamma)+(1-2\gamma)^2t^2 .
$$
By (2), $(1-2\gamma)|n|+(1-\gamma)v\cdot n-\gamma>0$ at $\gamma=1/5$ and hence throughout $[0,1/5]$ since it decreases with $\gamma$. The displayed quadratic therefore exceeds or equals $(|n|-(1-2\gamma)t)^2$, strictly for $t>0$. At $t=0$ use $n\ne0$ and for zero planar-choice mass use the positive leading coefficient. All mixtures have purity above $1/2$, ruling out any blocker by the [word test](../../round51/geometry/PROOF.md#the-word-test), whose necessity holds for every finite length.

In our five-input problem the two residual physical POVMs resolve the identity on the plane perpendicular to $e$. Refine them into rank-one terms. Their steered planar lists have mean state $\rho=A/\operatorname{tr} A$ after normalizing the weights. Pick $j$ maximizing $B=u_j^*Au_j$. By (1) and the trine average, $B\ge2g$ and $B\ge\operatorname{tr} A/2$. Take that same label on all three Fourier inputs. Their steered rays have common planar direction $v$ represented by $A^{1/2}u_j/\sqrt B$, with outside mass $g/(g+2B)\le1/5$. The expectation of $\rho$ on this direction equals
$$
 \frac{u_j^* A^2u_j}{B\operatorname{tr} A}\ge\frac{B}{\operatorname{tr} A}\ge\frac12 .
$$
This says exactly $m\cdot v\ge0$ for the Bloch vector $m$ of $\rho$. The general argument applies and gives the contradiction.

## Why the other choices matter

For $G=\operatorname{diag}(g,(1-g)/2,(1-g)/2)$ with $0<g\le1/5$, **five** Bob inputs can indeed block all 27 words having $e$ on both special inputs. Use the following triples of tails $z$, one triple per Bob input.

* For each of the three $j$, use $t_{0j},t_{1j},t_{2j}$.
* Use the three $(0,-\omega^i)$ at one input and the three $(-\omega^i,0)$ at another.

Each triple sums to zero and all tails have squared norm at most two. Take the slots $(1,z)$ with weights $g/3$ and put the remaining positive matrix on the plane. This realizes $G$ since $A\succeq2gI$. The planar remainder is hit by the pin. The finite check verifies that the other slots give word counts $8,8,8,6,6$ covering all 27, and that deleting any one of these inputs spoils this particular cover. This is only a cover after prescribing the two pins, and the preceding argument proves it cannot cover every choice of companion answers.

Run the finite check here with standard-library Python and assertions enabled.

~~~sh
python3 -B verify.py
~~~

This excludes a family of arbitrary companion POVMs and marginals with a prescribed eigenray. The three Fourier measurements and the weight-one assumption on both occurrences are essential hypotheses of this result. It leaves general repeated rays open.
