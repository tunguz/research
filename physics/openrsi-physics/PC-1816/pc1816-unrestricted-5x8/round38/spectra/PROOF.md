# Projecting the marginal constraints to ordered spectra

Write $\lambda_1\le\lambda_2\le\lambda_3$ for the eigenvalues of Alice's trace-one qutrit marginal. In perpendicular type 3, a perfect quantum strategy with no perfect classical strategy must satisfy **all** of the following strict inequalities.
$$
\begin{gathered}
 3/25<\lambda_1<3/10,\qquad 7/30<\lambda_2<5/12,\qquad
 2/5<\lambda_3<27/50,\\
 \lambda_2-\lambda_1<1/4,\qquad \lambda_3-\lambda_2<3/10.
\end{gathered}
$$
This covers all eigenbases, including spectral degeneracies. The hypotheses on the four companion bases, the fifth measurement and Bob's measurements are as in the [plane proof](../plane/PROOF.md).

## Three real variables suffice for the cover

Use units $G_{ww}=1$. Rephase the two repeated rays so that $G_{uw}=h$ and $G_{vw}=g$ are real and nonnegative. Relabel so $x\ge y$ and write
$$
 G=\begin{pmatrix}A&b\\b^*&1\end{pmatrix},\qquad
 A=\begin{pmatrix}x&c\\\bar c&y\end{pmatrix},\quad b=\binom h g,\qquad
 s=x+y,\quad d=(x-y)/2,\quad r=|c|.
$$
In these units the eigenvalues are $(1+s)\lambda_i$. Define
$$
 t=\sqrt{d^2+r^2},\quad v=s/2-t,\quad z=s/2+t,\quad
 P=\det A=vz,\quad Q=h^2+g^2,\quad F=b^*\operatorname{adj}(A)b .
$$
Then $v,z$ are the eigenvalues of $A$, $vQ\le F\le zQ$ and $\det G=P-F$.

The [ellipsoid](../single/PROOF.md) and [plane](../plane/PROOF.md) proofs imply
$$
 16/17<s<3/2,\quad x,y<3/4,\quad
 4sr^2\le P,\quad x^2+5h^2+(2/5)r^2<(21/25)y .
$$
The last bound holds also after swapping $x,h$ with $y,g$. Its coefficient 5 can be replaced by 9 when $x\ge11/25$ and $h\ge x/5$, and likewise in the other orientation. Since $2d<x-25x^2/21\le21/100$ and $r^2\le xy/(1+4s)$, the following box in $(s,d,r)$ contains every candidate.
$$
 [15/16,3/2]\times[0,1/8]\times[0,3/8] .
$$
In particular $v/(1+s)\le s/(2(1+s))<3/10$ and $1/(1+s)>2/5$. The minimum and maximum eigenvalues of $G$ bound these two Rayleigh quotients in the required directions.

## Bounding the two couplings

Obtain an upper bound $H$ on $h^2$ by setting
$$
 f=(21/25)y-x^2-(2/5)r^2,\qquad
 H=\min\left(\frac f5,\frac{xy}{4(1+x)+y}\right).
$$
Discard $f\le0$. The second expression follows from the off-diagonal pair test. For $x\ge11/25$ intersect the bound with $\max(x^2/25,f/9)$, since either $h<x/5$ or the stronger coefficient applies. Let $J$ bound $g^2$ by the exchanged formulas.

For a second bound use the [weighted ellipsoid inequality](../single/PROOF.md) with
$$
 L=\frac{17s+\sqrt{289s^2-1152r^2}}{32},\qquad
 \rho=c/L,\qquad T=\begin{pmatrix}1&\rho\\\bar\rho&1\end{pmatrix}.
$$
As $r<s/2$, we have $L>9s/16>s/2$. Thus $|\rho|<1$ and
$$
 a=\frac{s-2r^2/L}{1-r^2/L^2}\le s,\qquad 17a/16=L
$$
by the quadratic for $L$. The weighted inequality gives $G\prec L\operatorname{diag}(T,1)$. The upper off-diagonal of the difference vanishes by construction. Hence $L>1$ and
$$
 \frac{h^2}{L-x}+\frac{g^2}{L-y}<L-1 .
$$
For an upper endpoint $L_+$ we can first increase $L$ to $L_+$, giving
$$
 Q\le \min\left(H+J,\ (L_+-1)(L_+-y),\
         (L_+-1)(L_+-x)+\frac{2d J}{L_+-y}\right).
$$
For the last quotient the denominator uses the **upper** endpoint of $y$.

Two further estimates follow from the equatorial tests on the three coordinate pairs. For every pair $i,j$, the zero-diagonal trace test in the [plane proof](../plane/PROOF.md) gives
$$
 4\Re\big(\overline{G_{ij}}(G^2)_{ij}\big)\le P-F.
$$
The zero coupling case is automatic. Adding the tests on $uw,vw$ gives $(2+2s)Q-F\le P$. The test on $uv$ reads $4sr^2+4hg\Re c\le P-F$. Since $F=yh^2+xg^2-2hg\Re c$, these imply
$$
 (2+2s-z)Q\le P,\qquad (2y-z)Q\le P-4sr^2 .
$$
Only divide by positive lower endpoints. These estimates permit arbitrary complex phase for $c$.

## Extreme eigenvalues and the two gaps

Let $B$ be the final upper bound on $Q$. Bounding the anchor block by $vI$ and $zI$ and rotating $b$ into one direction gives
$$
 \ell_0=\frac{1+v-\sqrt{(1-v)^2+4B}}2\le (1+s)\lambda_1,\qquad
 (1+s)\lambda_3\le U=\min\left(s+\frac{\sqrt P}8,\
                \frac{1+z+\sqrt{(1-z)^2+4B}}2\right).
$$
The first upper estimate for $\lambda_3$ uses the unweighted ellipsoid. By interlacing $(1+s)\lambda_1\le v$ and $(1+s)\lambda_2\le z$.

On each box write $s_-,s_+$ for the endpoints and use $z_+,v_+$ and an upper enclosure $U_+$. The verifier checks $U_+<(27/50)(1+s_-)$ and $z_+<(5/12)(1+s_-)$. If $\lambda_3<8/15$, ordering already implies $\lambda_2\ge(1-\lambda_3)/2>7/30$ and $\lambda_3-\lambda_2\le(3\lambda_3-1)/2<3/10$. When this shortcut is unavailable require
$$
 v_++U_+<(23/30)(1+s_-),\qquad v_++2U_+<(13/10)(1+s_-).
$$
These suffice because $\lambda_2=1-\lambda_1-\lambda_3$.

To bound the smallest eigenvalue and the lower gap together, use a target
$$
 \ell=\max\left(\frac{3(1+s_+)}{25},\
   \min\left(z_+-\frac{1+s_-}4,\ \frac{3(1+s_+)-4}8\right)\right)
$$
rounded upwards. It suffices to prove $(1+s)\lambda_1>\ell$. The first term in the minimum suffices by interlacing. The second suffices since $(1+s)(\lambda_2-\lambda_1)\le (1+s)-1-2(1+s)\lambda_1$.

When the lower enclosure of $\ell_0$ is insufficient, require $v_->\ell$ and test the Schur complement of $A-\ell I$ directly. We need
$$
 (v-\ell)(z-\ell)(1-\ell)>F-\ell Q .
$$
Use the lower endpoints on the left. The right side is at most
$$
 (y-\ell)H+(x-\ell)J+2r\sqrt{HJ}.
$$
For each positive trial $a$ also use $2rhg\le ar h^2/4+(4r/a)g^2$. With $r_+$ the upper endpoint and $b_0\ge4r_+/a$, this yields
$$
 F-\ell Q\le (x_+-\ell+b_0)B
       +\max(0,ar_+/4-b_0-2d_-)\,H.
$$
The checker uses the best of these bounds. No division by a coupling, an eigengap or a coordinate of an eigenvector is required.

## Replay

Run `python3 -B round38/spectra/verify.py` from the project directory after verifying the plane and ellipsoid lemmas. [The verifier](verify.py) uses integers with coordinates in units $1/N$, $N=2^{32}$. The code's `c,C` are endpoints of $r$. Coupling squares and $P$ use units $1/N^2$. Integer square roots are rounded down for lower endpoints and increased by one unit for upper endpoints. All divisions round outwards. Sum endpoints are even and the code checks this before halving. A failed box is bisected on a longest side into two closed children. Any unresolved leaf at the cutoff fails the replay.

The run closed 22,329 boxes. Of these, 551 failed the population tests, 374 failed the pair bound and four failed the weighted ellipsoid bound. The other 21,400 certified every spectral inequality. The finest side was $3/32768$. The boxes are in marginal coordinates, so their counts do not measure spectral area.
