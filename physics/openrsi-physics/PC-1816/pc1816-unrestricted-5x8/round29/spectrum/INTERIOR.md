# An interior marginal and a spectral neighbourhood with a continuous range of eigenvectors

Suppose $v$ is a repeated eigenray and rescale so that $G_{vv}=85$. The marginal proportional to
$$
        \begin{pmatrix}106&0&16\\0&85&0\\16&0&166\end{pmatrix}
$$
is excluded for **every companion geometry**, every finite fifth Alice POVM and any finite number of finite Bob POVMs. Two closed neighbourhood results apply.

- Allow $G_{uu}$, $G_{ww}$ and $|G_{uw}|$ to vary independently by up to $1/10$ about $106,166,16$. The phase of $G_{uw}$ is unrestricted.
- Allow the smaller and larger eigenvalues of the $(u,w)$ block to vary independently by up to $1/10$ about $102$ and $170$. All these spectra are excluded whenever $p=|u^*s|^2\ge9801/169801$, where $s$ is the unit eigenvector for the larger block eigenvalue.

At the center the trace-one spectrum is $(5,6,10)/21$ and $p=1/17$. This point satisfies the broader shape inequalities $7/30<r<8/9$ and $p<1/4$. Its exclusion uses witnesses fitted directly to the two complex companion axes. [Broader shape theorem](PROOF.md) · [Exact replay](interior.py) · [Integer witness directions](interior_witnesses.json)

## Marginal inequalities

Rephase so that $G_{uw}=h\ge0$. Use the planar Hermitian $H=N\cdot\sigma-tI$ on $(u,w)$, zero on $v$, with north pole at $w$. As long as $0\le t\le N_z$, the two selections of $u$ admit $H$. In each basis through $v$, a companion selection is admissible when its unoriented qubit axis $A$ satisfies $|N\cdot A|\ge t$. In that case the perpendicular companion has nonnegative expectation. Define $T=\operatorname{tr}(GH)$ and $S=\operatorname{tr}(G^2H)$. A surviving strategy would require $TS\le\det(G)(\|N\|^2-t^2)$ for $T<0$. We use strict violations with $T,S<0$. [Fifth-outcome trace test](../../round28/ceiling/PROOF.md)

With $x=G_{uu}$, $w_0=G_{ww}$ and $y=85$, put $c=2hN_x+(w_0-x)N_z$. Direct multiplication gives
$$
 -T=(x+w_0)t-c,\qquad
 -S=(x^2+w_0^2+2h^2)t-(x+w_0)c,\qquad
 \det G=y(xw_0-h^2).
$$
To cover the coordinate box, use its lower diagonal endpoints in the positive $t$ terms, an upper bound on $c$ in each subtraction and its upper determinant bound $y(x_+w_+-h_-^2)$. The upper bound on $(x+w_0)c$ uses the lower population sum whenever the upper bound on $c$ is negative.

For block eigenvalues $a\le b$ the corresponding two identities are
$$
 -T=(a+b)t-(b-a)N\cdot e,\qquad
 -S=(a^2+b^2)t-(b^2-a^2)N\cdot e ,
$$
where $e=(2\beta,0,1-\beta^2)/(1+\beta^2)$ and $p=\beta^2/(1+\beta^2)$. The determinant is $yab$. On an interval in $\beta$ the largest dot product is attained at an endpoint or equals $\sqrt{N_x^2+N_z^2}$. The derivative has the sign of $(1-\beta^2)N_x-2\beta N_z$. When $N_x<0$ it is negative throughout the tested range. When $N_x\ge0$ it can change sign only from positive to negative. The checker rounds the upper dot product outward to a multiple of $1/256$ before applying the eigenvalue endpoints. The six closed $\beta$ intervals have endpoints $99/400,1/4,53/200,29/100,17/50,43/100,3/5$. These span $9801/169801\le p\le9/34$. The global exclusion for $p\ge1/4$ covers the rest of the tilt range. [Shape theorem](PROOF.md)

## Adaptive cover of complex companion axes

The archive contains 889 integer directions. On each marginal box the verifier finds the smallest threshold in units of $1/4096$ for which both negative trace bounds are positive and their product exceeds the determinant upper bound times $\|N\|^2-t^2$. Directions without such a threshold below or at $N_z$ are skipped. These tests use integer and rational arithmetic, including the square-root rounding.

Represent each unoriented companion axis by a ray meeting one of the three positive faces of a cube. Begin with all six unordered face pairs. A direction certifies a pair of closed patches when both have $|N\cdot A|\ge t$ throughout. For $t>0$ this follows by checking a common sign on the four corners of each patch and squaring the inequalities there. Linearity of the signed dot product and convexity of the Euclidean norm extend the inequalities inside each patch. For $t=0$ every patch passes. If no direction passes both patches, the replay subdivides the larger patch into four closed squares and keeps all four resulting pairs. The two faces may coincide. This covers arbitrary relative azimuths, identical axes and face boundaries. [Verifier](interior.py)

The discovery step maximized the signed trace violation at sampled axis pairs with $T=-1$. In the coordinates $(H_{ww},\Re H_{uw},\Im H_{uw})$ this is a concave quadratic with three linear constraints for each choice of companion signs. Its solutions supplied additional integer directions at hard pairs. The replay uses only the resulting integer directions and recomputes the thresholds and subdivisions.

The exact replay covers 42,999 closed axis-patch pairs for the coordinate box and 111,021 across the six spectral tilt intervals, totaling 154,020.
