# Nearly parallel answers at four or more inputs

Fix answers at all but two of Alice's inputs. Use unit **steered**
rays as in the [four-input argument](../geometry/PROOF.md), so each
input's projector distribution has mean $G$, the same trace-one
matrix. We work at full rank after refinement. No assumption about
the number of Bob inputs or the outcome counts is needed.

A fixed partial word satisfying either test below has a deterministic
completion, even if Bob has arbitrary finite POVMs. All overlaps here
are squared.

* **Four inputs.** For the two fixed rays $p,q$, choose phases with
  $p^*q\ge0$ and put $v=(p+q)/\|p+q\|$. Use the pair column.
* **Any number of inputs.** Choose a unit $v$. Use the cap column if
  every fixed ray has overlap at least the listed value with $v$.

In either test the first column must hold on the same row. At maximal
entanglement the first row always applies as far as this column is
concerned. At other states the least eigenvalue of $G$ suffices as a
lower bound on $g$.

| $g=v^*Gv$ at least | Pair overlap at least | Cap at least | $a$ | $b$ |
|---:|---:|---:|---:|---:|
| $1/3$ | $24/25$ | $1748/1757$ | $27/200$ | $15/14$ |
| $8/25$ | $39/40$ | $37800/37921$ | $11/100$ | $211/200$ |
| $3/10$ | $989/1000$ | $4850/4857$ | $7/100$ | $26/25$ |
| $7/25$ | $499/500$ | $3300/3301$ | $3/100$ | $51/50$ |
| $27/100$ | $4999/5000$ | $39800/39801$ | $1/100$ | $201/200$ |

Thus a counterexample below 45 at maximal entanglement with four
inputs on Alice would have to satisfy $1/2<U<24/25$ by the
[complementary theorem](../geometry/PROOF.md). At five or six inputs
the cap test applies to any three or four selected settings respectively.

## A common upper bound on the effects already hit

Suppose the fixed answers have no completion. At Bob setting $y$ let
$D_y$ be the sum of the POVM terms annihilating at least one fixed ray.
Count each term once, so $0\le D_y\le I$. Suppose $v^*D_yv\le k$ for
all $y$. Set
$$
 P=vv^*,\qquad H=aP+b(I-P),\qquad k=\frac{a(b-1)}{b-a},
 \qquad 0<a<1<b<2 .
$$
Then $D_y\le H$. Indeed
$$
 D_y^{1/2} H^{-1}D_y^{1/2}
 = D_y/b+(1/a-1/b)D_y^{1/2}P D_y^{1/2}
 \le [1/b+(1/a-1/b)k]I=I.
$$
The reversed product has the same operator norm.

For the pair test write $p,q=\cos(\theta/2)v\pm
\sin(\theta/2)w$ with $w$ a unit vector perpendicular to $v$ and
$\cos\theta=p^*q$. Every hit term contributes in the ratio
$\tan^2(\theta/2)$ between expectations along $v$ and $w$, including
the case where both vanish. Thus
$$
 v^*D_yv=\frac{1-p^*q}{1+p^*q}w^*D_yw\le k
$$
whenever $|p^*q|^2\ge ((1-k)/(1+k))^2$. This also works for $p=q$
by taking any $w$.

For the cap test let $c$ bound the squared overlap from below. A
rank-one hit term has at most a fraction $1-c$ of its trace along
$v$, by orthogonality to a fixed ray. Thus $v^*D_yv\le
(1-c)\operatorname{tr}((I-P)D_y)/c\le2(1-c)/c$. Take
$c=2/(2+k)$.

## Two free inputs

For every pair of unit answers $r,s$ on the free inputs, some Bob
setting blocks the word. Its remaining effects annihilate $r$ or $s$,
hence $r^*(I-D_y)s=0$. Since $-H\le2D_y-H\le H$,
$$
 |r^*(2I-H)s|^2=|r^*(2D_y-H)s|^2\le(r^*Hr)(s^*Hs).
$$
The right hand side no longer depends on the setting. Average first
over $s$ to obtain the necessary test for **each** remaining answer
$$
 r^*[(2I-H)G(2I-H)-H\operatorname{tr}(HG)]r\le0.
$$
Averaging over $r$ as well gives
$$
 (2-a)^2 g^2+\tfrac12(2-b)^2(1-g)^2
 \le\operatorname{tr}((2I-H)G(2I-H)G)
 \le[ag+b(1-g)]^2 .
$$
The first inequality drops nonnegative off-diagonal terms in a basis
starting with $v$ and uses the squared-norm bound for the two other
diagonal entries. Dividing by $(1-g)^2$ gives a quadratic in
$g/(1-g)$. [verify.py](verify.py) checks with rational arithmetic that
each row makes this quadratic strictly positive and increasing on the
specified range, contradicting the last inequality.

At exact coincidence one may take $H=I-P$ directly, since $D_yv=0$.
The bilinear estimate then holds on the range of $H$ and both sides
of the form with $2D_y-H$ vanish on its kernel. This yields
$8g^2\le(1-g)^2$, recovering the repeated-direction threshold
$g\le1/(1+2\sqrt2)$ even for a virtual direction perpendicular to
every hit effect.
