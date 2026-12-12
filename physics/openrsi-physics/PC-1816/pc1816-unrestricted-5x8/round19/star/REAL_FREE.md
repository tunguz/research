# Arbitrary spoke angles and an arbitrary real fifth basis at every state

In the central coordinates take the fifth basis to be any real orthonormal basis. Let each spoke pair in its coordinate plane have rays proportional to $(1,it)$ and $(t,-i)$, with its own arbitrary $t>0$. This includes either choice of orientation or signs, since exchanging the outcomes changes the slope to its signed reciprocal. Equivalently the spoke phases are in quadrature with the real axes. A common unitary may be applied to all five bases. **There is no viable Alice marginal for any configuration in this family.** This is a six-real-parameter sector of type 5, allowing arbitrary complex states and all finite Bob POVMs. [Type 5 incidence and the word obstruction](PROOF.md)

## A word for each of four endpoint choices

Fix a coordinate $i$ and write the coordinates in order $(i,j,k)$. For each real free-basis ray $(x,y,z)$ with $x\ne0$, put $g=y/(2x)$ and $h=z/(2x)$. Form
$$
 K=\begin{pmatrix}
  0&g+i a&h+i b\\ g-i a&-1&0\\ h-i b&0&-1
 \end{pmatrix}.
$$
Here $a$ takes the two values $-t/2,1/(2t)$ for the spoke pair in $(i,j)$; $b$ independently takes the analogous two values in $(i,k)$. Each endpoint gives one zero-expectation outcome of its spoke, since the two unnormalized expectations are $-t^2-2ta$ and $-1+2ta$. A spoke with the opposite phase sign uses the negated endpoints. The central basis and the spoke through $i$ select $e_i$. The free ray has zero expectation because $2x(gy+hz)=y^2+z^2$. The $(j,k)$ block is negative definite and $g+ia\ne0$, so $K$ has signature $(+,-,-)$. Every selected perpendicular plane has positive semidefinite compression of $H=-\operatorname{adj}K$. Viability thus requires $\operatorname{tr}(HG)\ge0$ for all four endpoint choices.

Give the two endpoints $l<0<u$ the weights $u/(u-l)$ and $-l/(u-l)$; their mean is zero and second moment $-lu=1/4$ for every spoke angle. In the written coordinate order, the diagonal of $H$ is $(-1,h^2+b^2,g^2+a^2)$ and its upper off-diagonal entries are $-(g+ia),-(h+ib),-(g-ia)(h+ib)$. Its weighted mean multiplied by $x^2$ is
$$
 M(x,y,z)=
 \begin{pmatrix}
 -x^2&-xy/2&-xz/2\\
 -xy/2&(z^2+x^2)/4&-yz/4\\
 -xz/2&-yz/4&(y^2+x^2)/4
 \end{pmatrix}.
$$
For $x=0$ the same expression is positive semidefinite, so it also pairs nonnegatively with $G$. Summing $M$ over the three real orthonormal free outcomes gives $\operatorname{diag}(-1,1/2,1/2)$, since distinct rows of the basis are orthogonal. Summing again over the three choices of central coordinate gives zero. It follows that $G_{ii}=1/3$ for each $i$. For every $x\ne0$ the four original endpoint pairings must **all vanish**, since all four weights are positive.

## Consequences of equality

The mixed difference of the endpoint pairings isolates the term $-2ab\operatorname{Re}G_{jk}$. Both endpoints vary, and for each $i$ some free ray has $x\ne0$. Hence $\operatorname{Re}G_{jk}=0$ for every coordinate pair.

If a free ray had $x=0$, the additional positive matrix $M$ would pair to $(y^2+z^2)/12>0$ since its only off-diagonal entry is real. This contradicts equality. All entries of the real free basis are therefore nonzero.

After writing $J_{lm}=\operatorname{Im}G_{lm}$, the difference in the two $a$ endpoint pairings, divided by $a_+-a_-$, reads
$$
 (a_++a_-)/3-2J_{ij}+2hJ_{jk}=0 .
$$
This equation uses the displayed cofactor entries and $G_{kk}=1/3$. The constants $a_+,a_-$ depend only on the spoke. As the free column varies, the ratio $h=z/(2x)$ takes at least two different values: otherwise the $k$-th and $i$-th rows of the real orthogonal basis matrix would be proportional. Thus $J_{jk}=0$. Applying this to all three choices of $i$ proves $G=I/3$ without any reality assumption on the state.

At this marginal each individual pairing equality is $g^2+h^2+a^2+b^2=1$. Varying one endpoint at a time gives $a_-^2=a_+^2$ and $b_-^2=b_+^2$. Their products are $-1/4$, so all their squares equal $1/4$. This forces $y^2+z^2=2x^2$ for every normalized free column and every coordinate order. Each free entry would have squared magnitude $1/3$. Two real columns of this form cannot be orthogonal: their dot product is a sum of three signed terms of magnitude $1/3$. This final contradiction proves the all-state exclusion. [Exact cofactor and endpoint checks](real_free.py)
