# Type 5 with an arbitrary fifth basis and freely phased spokes

Let the central basis be the three coordinate axes. There is a spoke basis through each axis and an arbitrary fifth basis. The other two rays of each spoke rotate the coordinate pair in the perpendicular plane. Let $p_\ell\in[1/2,1]$ be the larger squared coordinate overlap of the rotated pair, and $R_\ell=p_\ell/(1-p_\ell)$ when finite. The phases of the three rotations and the directions of the fifth basis are unrestricted.

If the sum of the two largest $R_\ell$ is strictly less than $8/3$, every realization excludes a perfect game at maximal entanglement, for any finite collection of Bob POVMs. The exclusion holds on a closed Frobenius ball about the Alice marginal $I/3$ of radius **1/39** for three balanced rotations ($p_\ell=1/2$), and **1/300** for all $p_\ell\le9/16$. This is a region inside the parameter range left by the earlier necessary condition on pairs of rotations. [Round 18 angle test](../../round18/overlaps/PROOF.md)

In fact, pick **any prescribed ray** in the fifth basis. The construction below produces a word with that outcome which no Bob setting can exclude on the stated marginal ball.

## Choosing a Hermitian form

Rephase and reorder the coordinates to write the prescribed ray as $r=(x,y,z)$ with $x\ge y\ge z\ge0$. Use the Hermitian matrix $K$ with diagonal $(0,-1,-1)$ and upper off-diagonal entries $h=(h_1,h_2,h_3)$ in order $(01,02,12)$. The central basis and the spoke through coordinate zero both select $e_0$ with zero expectation. The two remaining spokes each have a pair in a plane containing $e_0$.

Consider the pair in $(e_0,e_1)$. After choosing the individual ray phases, its unnormalized vectors have the form $(1,t e^{i\phi})$ and $(t,-e^{i\phi})$ for $t>0$. The condition that at least one has nonnegative $K$-expectation is
$$
 L_1(h)=\operatorname{Re}(e^{i\phi}h_1)\ \ge t/2
 \qquad\hbox{or}\qquad L_1(h)\le-1/(2t).
$$
Either sign is therefore admissible at magnitude $\ell_1=\max(t,1/t)/2=\sqrt{R_1}/2$, with $R_1$ belonging to this rotated pair. The second pair analogously imposes $L_2(h)=\pm\ell_2$ on $h_2$. Both $\ell_i\ge1/2$. Coordinate pairs at the exact degeneracy $p_\ell=1$ are outside the stated angle range.

Regard $\mathbb C^3$ as a real Euclidean space. The two functionals $L_1,L_2$ have orthonormal unit normals, supported on separate coordinates. For the free outcome define
$$
 F(h)=\operatorname{Re}(xy h_1+xz h_2+yz h_3),\quad
 V=y^2+z^2,\quad S=x^2(y^2+z^2)+y^2z^2 .
$$
The requirement on $r$ is $F(h)\ge V/2$. The squared norm of this functional is $S$, and its projections onto the first and second normals have absolute magnitudes $a\le xy$ and $b\le xz$. Choose the signs of $\ell_1,\ell_2$ to make each contribution to $F$ nonnegative. The component orthogonal to both normals has squared norm $D=S-a^2-b^2$. If $D>0$, adding the minimum-length vector along this component gives
$$
 \|h\|^2=\ell_1^2+\ell_2^2+
       \frac{(V/2-\ell_1 a-\ell_2 b)_+^2}{D}.
$$
Here $t_+=\max(0,t)$. The following bound controls the full complex phase range:
$$
 3(V-a-b)_+^2 \le 4(S-a^2-b^2).
$$
Indeed $3(V-a-b)_+^2+4(a^2+b^2)$ is convex on the rectangle $[0,xy]\times[0,xz]$. Its maximum occurs at a corner. At $(0,0)$ the difference $4S-3V^2$ is
$$
 4(x^2-y^2)V+(y^2-z^2)(y^2+3z^2)\ge0 .
$$
At $(xy,0)$ the positive part is at most $z^2$, whereas $D=z^2(x^2+y^2)$. At $(0,xz)$ the corresponding bounds are $y^2$ and $y^2(x^2+z^2)$. At the last corner $V\le xy+xz$. If $D=0$, the same inequality shows that no correction to $h$ is needed. Hence in all cases
$$
 \|h\|^2\le (R_1+R_2)/4+1/3=:s .
$$

## Excluding the word

When $s<1$, the $(1,2)$ compression of $K$ has diagonal $(-1,-1)$ with $|h_3|<1$, so it is negative definite. The $(0,1)$ compression has negative determinant $-|h_1|^2$ since $\ell_1>0$. Thus $K$ has one positive and two negative eigenvalues. Its second elementary symmetric polynomial equals $1-\|h\|^2$. Put $H=-\operatorname{adj}K$. Its trace is at most $-(1-s)$.

For each selected unit ray $u$, the compression of $H$ to $u^\perp$ has a positive eigenvalue by interlacing and determinant $u^*\operatorname{adj}(H)u=(\det K)u^*Ku\ge0$. This makes the compression positive semidefinite on the full complex plane. If Bob could exclude the word, the conditional Alice operators would decompose $G$ into positive summands supported on such planes and give $\operatorname{tr}(HG)\ge0$. This applies to mixed states as well. [Word obstruction](../../round16/planes/PROOF.md)

The eigenvalue squares of $K$ give $\|H\|_F\le\|K\|_F^2/\sqrt3\le(2+2s)/\sqrt3$, using $\sum_{i<j}\lambda_i^2\lambda_j^2\le (\sum_i\lambda_i^2)^2/3$. Consequently the word survives whenever
$$
 \|G-I/3\|_F < \frac{\sqrt3(1-s)}{6(1+s)}.
$$
For a bound uniform in $r$, use the largest two $R_\ell$ in $s$. At balanced rotations $s=5/6$ and the right side is $\sqrt3/66>1/39$. If every $p_\ell\le9/16$, then $s\le41/42$ and the right side is at least $\sqrt3/498>1/300$. The standard-library verifier pins the type and tests the polynomial identities and strict rational thresholds. [Exact verifier](verify.py)
