# The larger block eigenray lies within 30 degrees of the common perpendicular

In the perpendicular type-3 profile, let the repeated ray $v$ be a marginal eigenvector. Scale its eigenvalue to one and let $br\le b$ be the eigenvalues of the marginal on $C=\operatorname{span}(u,w)$, where $u$ is the other repeated ray and $w$ is the common perpendicular. Every viable marginal has distinct block eigenvalues. If $s$ is a unit eigenvector for the larger one and $p=|u^*s|^2$, viability requires
$$
                      p<\tfrac14,\qquad \tfrac7{30}<r<\tfrac89 .
$$
If $v$ carries the smallest eigenvalue, the stronger lower bound $r>3/8$ holds. In particular, with a double smallest eigenvalue a viable spectrum must have largest-to-smallest ratio less than $8/3$. If $v$ carries the simple largest eigenvalue in this last case, the block is scalar and is already excluded. Every finite fifth Alice POVM and every finite collection of Bob POVMs are allowed. Singular marginals already have a surviving word. [Singular case and word decompositions](../../round16/planes/PROOF.md) · [Exact verifier](verify.py)

For the coordinate populations this gives
$$
 \frac{G_{ww}}{G_{uu}}>\frac{3+r}{1+3r}>\frac{35}{33},\qquad
 |G_{uw}|<\frac{\sqrt3}{2}(G_{ww}-G_{uu}).
$$
Indeed the populations in the $s$ direction are $1-p$ at $w$ and $p$ at $u$. The ratio of coherence to their difference is $\sqrt{p(1-p)}/(1-2p)$.

## Two scale ranges on the same shape

For any Hermitian $H$ with one negative eigenvalue and nonnegative compressions on four selected old perpendiculars, write $T=\operatorname{tr}(GH)$ and $S=\operatorname{tr}(G^2H)$. Viability requires $TS\le-\det(G)\sigma_2(H)$ whenever $T<0$. Here $\det G=b^2r$ and $\sigma_2$ is the sum of pairwise eigenvalue products. This follows by summing the necessary fifth-outcome determinant inequalities with the positive weights of a rank-one refinement. [Trace identity](../../round28/ceiling/PROOF.md)

First use the previous two-slope alternative in the $(v,w)$ plane. Put $D=b^2r$, $q=D/4$, $w_1=b[1-(1-r)p]$ and $w_2=b^2[1-(1-r^2)p]$. The plane excludes the marginal if
$$
 D<2,\quad qw_1<1,\quad qw_2<1,\quad (1-qw_1)(1-qw_2)>Dq .
$$
This uses the actual $w$ entries of $G$ and $G^2$ in the two diagonal factors. On a shape cell $(r,p)\in[r_-,r_+]\times[p_-,p_+]$, all three positive quantities $D,w_1,w_2$ are bounded above at $(r_+,p_-)$. Their upper bounds increase with $b$. The checker picks a dyadic $b_0\ge1$ satisfying the displayed strict test throughout $0<b\le b_0$. It remains to cover every $b\ge b_0$. If $v$ carries the least eigenvalue then $br\ge1$, so the lower endpoint of this second range can also be raised to $1/r_+$. [Clean-plane test](../../round28/disks/ANCHOR.md)

## A witness on the plane with coherence

Rephase $u$ so that in the qubit Bloch sphere of $(u,w)$ the eigenray $s$ has vector
$$
                   e=(2\sqrt{p(1-p)},0,1-2p),
$$
with the north pole at $w$. Use $H=N\cdot\sigma-tI$ on this plane and zero on $v$, where $N$ is a real three-vector, $0\le t\le N_z$. Its compression on $u^\perp$ is nonnegative, so select $u$ twice. A companion pair with unoriented Bloch axis $A$ has one perpendicular mate with nonnegative expectation exactly when $|N\cdot A|\ge t$. This criterion must hold for both pairs in the plane. Define
$$
 m=(1+r)t-(1-r)N\cdot e,\qquad n=(1+r^2)t-(1-r^2)N\cdot e.
$$
The two negative traces are $bm$ and $b^2n$, and $-\sigma_2(H)=\|N\|^2-t^2$. Thus positive lower bounds on $m,n$ with
$$
                b_0 m n>r(\|N\|^2-t^2)
$$
exclude every $b\ge b_0$ for every pair of axes admitting this witness.

To check all orientations, represent each unoriented axis by a ray through a square face of the cube. Its largest absolute Cartesian component can be made positive, so the three positive faces cover all axes, including ties. Subdivide a face into equal closed squares. For an integer vector $N$ and an oriented corner vector $a$, the axis threshold at that corner is $|N\cdot a|/\|a\|$. If the four corner dot products have the same strict sign, use their minimum, rounded down to a multiple of $1/64$. Otherwise use zero. This is valid throughout the square. After a single choice of sign, the dot product is linear and the norm is convex, so all inequalities $\pm N\cdot a\ge t\|a\|$ propagate from the four corners to their convex hull.

The coarser test uses 12 subdivisions per face and every integer direction with $\max |N_i|=6$, $N_z\ge0$. A finer test uses 20 subdivisions and $\max |N_i|=10$. For each direction the verifier bounds $N\cdot e$ from above on the entire $(r,p)$ cell. It rounds bounds on the transverse component by integer square root in units of $2^{-20}$. For each multiple of $1/64$ between zero and $N_z$, the product test above can be evaluated in integers. Once both lower trace bounds are positive, their product increases with $t$ and the right side decreases. Binary search finds the smallest usable threshold. This gives the set of closed axis squares on which the direction works. For each possible first square the verifier takes the union of all these sets containing it. The union must cover every possible second square, so the witness may depend on the pair.

## Additional analytic tests

Three simple tests reduce the number of axis checks.

- The known spectral bounds imply $r>5/59$ and $41b<59(1+br)$. These follow by comparing the block eigenvalues to $\lambda_{\min}/\lambda_{\max}$ and $b/\operatorname{tr}G$ to $59/100$. [Spectral bounds](../../round28/README.md)
- In the coherent plane the three-zone theorem supplies a unit direction with $N_z\ge1/2$, $|N\cdot A_i|\ge1/2$ for both axes. For $t=1/2$ one may bound $N\cdot e\le1$. Twice the two resulting lower trace factors are $3r-1$ and $3r^2-1$. Alternatively take $t=0$ and minimize $N\cdot e$ on the northern unit hemisphere. Its negative minimum is $1$ when $p\ge1/2$, and $2\sqrt{p(1-p)}$ otherwise. Every pair admits every such traceless form. [Three-zone argument](../../round22/endpoint/PROOF.md) · [Traceless witnesses](../../round28/anchor/PROOF.md)
- Use $H_{uw}=-h$ real and the other couplings zero. Both diagonals $(1,1,-1+h^2)$ and $(1,1+h^2,-1)$ in $(u,v,w)$ order admit all four old slots. For each old basis eliminate the positive diagonal through its anchor. The remaining qubit Schur complement has nonnegative trace. A companion can therefore be selected by the mate with nonnegative expectation. Write $H_{vv}=c$, and let $A_1=-\operatorname{tr}[(G/b)|_C H|_C]$, $A_2=-\operatorname{tr}[(G^2/b^2)|_C H|_C]$. The product to test after dividing by $b^2$ is $(b A_1-c)(A_2-c/b^2)$. With both factors positive it increases with $b$. For the first diagonal, setting $V=1-2p$ and $U=2\sqrt{p(1-p)}$ gives $A_j=(1-r^j)(V+hU)-h^2[1-(1-r^j)p]$. For the second diagonal omit the last term. The right-hand sides are respectively $r(1-h^2)$ and $r(1+h^2)$. The value $h=0$ gives the diagonal test. [Schur-complement construction](../../round28/ceiling/PROOF.md)

Each initial rectangle is bisected along a longest side until one exclusion holds everywhere on a closed leaf. The $p\ge1/4$ replay starts with the entire spectral-shape interval $0\le r\le1$. The two remaining ratio replays cover $0\le p\le1/4$. The last replay extends the lower ratio bound under the least-eigenvalue hypothesis. The procedure recomputes the full partitions and all axis incidences using standard-library Python. [Exact replay](verify.py)
