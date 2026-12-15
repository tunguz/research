# A purity bound by maximizing over words

**Theorem.** Suppose one party has $m$ inputs in a two-qutrit strategy with no deterministic response in its positive support. Allow any finite POVMs on both sides, any number of opposite inputs and any shared state. Write $G$ for the reduced density matrix of a unit vector in the support of that state. With $g=\operatorname{tr}(G^2)$ and Schmidt amplitudes $s_1\ge s_2\ge s_3$, the following strict bounds hold.

| $m$ | Upper bound on $g$ | Lower bound on $\lambda_{\min}(G)$ | Upper bound on $\lambda_{\max}(G)$ | Lower bound on $s_3/s_1$ |
|---:|---:|---:|---:|---:|
| 5 | 0.4551 | 0.0484 | 0.6183 | 0.3156 |
| 6 | 0.4731 | 0.0280 | 0.6386 | 0.2388 |
| 7 | 0.4822 | 0.0183 | 0.6484 | 0.1922 |
| 8 | 0.4874 | 0.0128 | 0.6539 | 0.1608 |

In particular use the first row for 5×8 and the second for 6×7. For comparison the [earlier general amplitude bound](../../round2/reports/K.md) was $2/(4m-1)$, which gives $2/19$ and $2/23$ respectively. The new argument only needs the purity test for one word at a time. It also gives an inequality for any partial assignment, below.

## The common mean

As in [Round 66](../../round66/README.md#from-an-arbitrary-strategy-to-four-lists), use a vector in the support, refine the $m$ measurements to rank-one effects and drop answers of probability zero. Each input supplies a list of pure conditional projectors with the same mean $G$ on the other side. A word selects one $P_i$ per list. Each word is blocked by some POVM, which may depend on the entire word. This has two consequences.

1. There is a convex combination $R$ of its $P_i$ with $\operatorname{tr}R^2\le1/2$, by the [purity criterion](../../round38/strong/PURITY.md). Here we use only necessity, valid for any word length.
2. For $K=\sum_iP_i$ we have $K\preceq(m-1)I$. Assign each blocking effect to one projector it annihilates. Each group sums to at most $I-P_i$, and the totals sum to $I$. Thus for $m\ge2$ the eigenvalues of $K$ lie in $[0,m-1]$ and sum to $m$. Their squared sum is at most $(m-1)^2+1$, by shifting mass from a smaller positive eigenvalue to a larger one until a bound is reached.

In fact $g<1/2$ from the argument below, so every vector in the shared state's support has full Schmidt rank. This forces the shared state to be pure. Two independent invertible coefficient matrices in the support would have a nonzero singular linear combination by the fundamental theorem of algebra.

## One maximization

Center $X=K-mI/3$ and $D=G-I/3$, put $a=\|D\|^2=g-1/3$, and use the trace inner product and Frobenius norm throughout. For $s\ge0$ define
$$
 F(s)=\max_{\rm words}(\|X\|^2+2s\langle X,D\rangle).
$$
In particular $F(0)\le B=(m-1)^2+1-m^2/3$. The maximum exists since all lists are finite. The average under independent draws gives a lower bound at every $s$,
$$
 F(s)\ge L(s)=m(1-g)+m(m+2s)a. \tag{1}
$$
Indeed the mean of $X$ is $mD$ and the sum of the variances is $m(1-g)$.

Fix a maximizing word at $s$. Equivalently it maximizes $\|K+sG\|^2$. Replace $P_i$ by any outcome $P$ in its own list. Since the two projectors have the same norm,
$$
 \langle K-P_i+sG,P_i-P\rangle\ge0.
$$
Average **only the replacement** with the original probabilities, whose mean projector is $G$. Rearranging gives, for every $i$,
$$
 \langle K+(s+1)G,P_i\rangle\ge 1+\langle K,G\rangle+sg.
$$
Here the left side has the same matrix at every position. Average the inequalities with the coefficients of the low-purity mixture $R$ for this maximizing word. Put $b=\langle X,D\rangle$. Subtracting the scalar part now gives
$$
 \frac23+sa+b
 \le \langle X+(s+1)D,R-I/3\rangle
 \le \frac{\|X+(s+1)D\|}{\sqrt6}. \tag{2}
$$
The argument does not assert that the maximizing word is distributed like independent draws. The independent word appears only in (1).

## A closed formula for all input counts

For every real $t>0$, the final quantity in (2) is at most
$$
 \frac{F(s)+2b+(s+1)^2a}{2t}+\frac{t}{12}
$$
by a squared difference. Equivalently
$$
 2(t-1)b \le F(s)+C(g,s,t),\qquad
 C(g,s,t)=((s+1)^2-2ts)a+\frac{t^2}{6}-\frac{4t}{3}. \tag{3}
$$
Take $t=s+1\ge1$. Then $F(s)-2sb=\|X\|^2\le B$, so
$$
 2t(1-g)\le B+t^2(1/2-g). \tag{4}
$$
Letting $t$ grow rules out $g\ge1/2$. For $m\ge3$, taking $t=\sqrt{B/(1/2-g)}\ge1$ gives
$$
 \boxed{(1-g)^2\le B(1/2-g).}
$$
This already gives $g<0.468$ for five inputs and $g<0.481$ for six. The next step uses the fact that all these maxima concern the same lists.

## Comparing several maxima

Let $0\le s_0<s$ and $d=s-s_0$. Evaluate $F(s_0)$ at the maximizing word for $s$. Thus $F(s)\le F(s_0)+2db$. Substitute (3) with **any** rational $t>1+d$ to obtain
$$
 F(s)\le U+\frac{d}{t-1-d}\big[U+C(g,s,t)\big]\quad
 \text{whenever } F(s_0)\le U. \tag{5}
$$
The coefficient of $U$ is positive. Start at $F(0)\le B$ and iterate. At fixed rational choices of $s,t$ every upper bound remains affine in $g$. The last one must be at least $L(s)$ by (1).

[The checker](verify.py) uses 81 successive values of $s$ equally spaced over $[7,17]$, $[13,30]$, $[22,48]$ and $[32,69]$ respectively. The first step starts at zero in each case. To select $t$ it sets $g$ to the proposed ceiling, puts $t_0=1+d$ and adds the square root of $6(U+C(g,s,t_0))$ rounded down to a multiple of $1/10000$. Integer square root suffices. These choices need satisfy only $t>1+d$. The checker then uses the **same** choices at the ceiling and at the ceiling plus one to obtain the exact slope of the affine difference between the final upper bound and (1). Evaluating an affine expression outside the physical range is only a way to extract its coefficient. The slope is negative and the difference is already negative at the ceiling. Thus every $g$ at or above it is impossible.

As a second arithmetic check the program starts with the final maximum minus the independent mean, then adds nonnegative multiples of the squared-difference and comparison inequalities in reverse order. It tests cancellation of the coefficients of $\|X\|^2$ and $b$ separately at each step. The single affine inequality left after bounding $F(0)$ has exactly the same root as the forward calculation.

For any eigenvalue $x$ we have $g\ge x^2+(1-x)^2/2$. For the squared Schmidt ratio $r=s_3^2/s_1^2\le1$ write the spectrum as $p,1-(1+r)p,rp$. Completing the square in $p$ gives
$$
 g\ge \frac{1+r^2}{2(1+r+r^2)}.
$$
The right side decreases on $[0,1]$. The checker verifies all endpoint comparisons by rational arithmetic. Run here with assertions enabled using standard-library Python.

~~~sh
python3 -B verify.py
~~~

## A bound on every partial word

Prescribe any $k$ positions and draw the other $m-k$ independently. The mean of the objective differs from $L(s)$ only through the chosen positions and their cross terms. Hence for every upper bound $U(s)$ obtained above,
$$
 2\sum_{i<j\ \mathrm{fixed}}(\operatorname{tr}(P_iP_j)-g)
 +2(s+m-k)\sum_{i\ \mathrm{fixed}}(\operatorname{tr}(GP_i)-g)
 \le U(s)-L(s). \tag{6}
$$
This keeps the directional information that would be lost by using only the spectrum. The theorem and (6) are necessary conditions, and allow $G=I/3$. They do not prove impossibility for all five- or six-input strategies.
