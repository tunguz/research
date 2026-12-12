# Two-copy exclusions with independent, possibly large companion tilts

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. A basis through the anchor $a$ has its companion pair in $(h,w)$, where $h$ is the other repeated ray. Choose the companion nearer to $h$, and write the two companions before normalization as
$$
 n=h+r e^{i\phi}w,\qquad f=r h-e^{i\phi} w,\qquad 0\le r\le1.
$$
The squared overlap of $n$ with $h$ is $1/(1+r^2)$. The absolute axial Bloch component is $(1-r^2)/(1+r^2)$. At a tie either ray may be designated nearer. For a coordinate pair, whose nearer ray has $r=0$, the phase may be assigned arbitrarily.

All exclusions below allow **every complex marginal, every finite fifth Alice POVM and any finite collection of Bob POVMs**. The four slopes can vary independently within the specified ranges. In each companion plane write $\alpha\in[0,\pi]$ for the smaller separation of the **oriented transverse directions of the chosen nearer rays**. These phases are fixed by the nearer-ray choice for $0<r<1$. Rephasing $h$ relative to $w$ centers them at $\pm\alpha/2$. The midpoint rephasings in the two planes can be chosen independently. Put $t=100\tan(\alpha/4)$.

## All four slopes at small projected separations

If both oriented separations satisfy $\alpha\le4\arctan(1/10)$ (about $22.84^\circ$), **every four-tuple of slopes in $[0,1]^4$ is excluded**. Each slope can range continuously from a coordinate companion to an equatorial companion. The first four nominal bases may also move independently by matched projector operator distance at most $1/8000$.

Fifteen certificates cover the four-dimensional slope cube. Their words may choose the nearer ray of one setting and the farther ray of the other setting through the same anchor. Their range tests permit either order of the two slopes in a plane. Swapping the plane labels is also free for the concluded theorem. The verifier covers all $4^4=256$ closed cells with quarter-interval sides, testing the appropriate permutations. The azimuth parameter still runs continuously throughout each cell.

## A slope disk with arbitrary azimuths

Let $p$ and $q$ be the larger of the two slopes in the respective companion planes. The entire region
$$
                       p^2+q^2\le 4/9
$$
is excluded, for arbitrary azimuths. For example, it contains $p=1/5$, $q=5/8$, outside the Round 23 square with $\max(p,q)^2\le29/100$. Its exclusion also extends to every point of the archived solid rectangles, including $p\le1/5$, $q\le13/20$ and $p\le1/10$, $q\le17/25$ and their transposes. [Round 23 square](../../round23/fifth/PROOF.md)

Seventeen certificates use forms individually invariant under the full torus of diagonal rephasings of $u,v$. They admit distinct rotations of each companion pair. To check the disk, sort $p\le q$. On each slice $k/100\le p\le(k+1)/100$, either $2(k/100)^2>4/9$ so the sorted disk is empty there, or some certified rectangle has respective upper bounds at least $(k+1)/100$ and $\sqrt{4/9-(k/100)^2}$. These integer tests cover the whole disk, including its boundary. The result permits independent perturbations of the first four projectors by matched operator distance at most $1/12000$.

## Further tilted sectors with bounded angular separations

Each row is an exclusion with the two independent values of $t$ both in the angular interval and all four slopes independently in the slope interval.

| Interval for $t$ | Interval for each $r$ |
|---|---|
| $[0,15]$ | $[1/4,3/4]$ |
| $[0,20]$ | $[1/5,3/5]$ |
| $[0,20]$ | $[11/20,17/20]$ |
| $[0,20]$ | $[13/20,1]$ |
| $[20,30]$ | $[3/5,4/5]$ |
| $[35,45]$ | $[13/20,7/10]$ |

The last row allows both projected separations to straddle $90^\circ$ while all four axial components are between $51/149$ and $231/569$. The larger cells with smaller separations include independent positive tilts on both sides.

Two further sectors cover opposed transverse directions. Both allow a first-four projector perturbation of $1/8000$:

- For every slope in $[3/5,3/4]$, one separation may be at most $4\arctan(1/10)$ and the other at least $\pi-4\arctan(1/10)$. Either ordering of the planes is allowed.
- For every slope in $[13/20,7/10]$, both separations may be anywhere in $[\pi-4\arctan(1/20),\pi]$.

In an opposed plane put $\beta=\pi-\alpha$. The nearer-ray azimuths may be centered at $-\beta/2,\pi+\beta/2$, or their conjugates. In the second slot the verifier negates the $w$ component of the moving support vector to account for this phase. It applies the same continuous Bernstein test in $\tan(\beta/4)$ and $r$.

## Moment test without a marginal symmetry assumption

Let $G$ be a trace-one marginal. Refine the fifth measurement into positive multiples $\omega_b P_{x_b}$ of unit ray projectors. Take the common second moment $T=\sum_b\omega_b P_{\bar x_b}^{\otimes 2}\otimes G$. It has first marginal $I\otimes G$. Write $T=EVE^*$ using the full-column-rank embedding that sends a sorted index pair $i\le j$ to $|ij\rangle+|ji\rangle$ for distinct indices and $|ii\rangle$ otherwise, tensored with the identity on the last factor. Thus $V\succeq0$ on 18 coordinates.

For an old word, exclusion of its completion by every $x_b$ forces a decomposition of this same $V$ into positive terms. An old slot selecting ray $y$ contributes a term on $\mathbb C^6\otimes y^\perp$. The fifth slot contributes a term on $\ker CE$, with $C|ijk\rangle=\mathbf1_{i=k}|j\rangle$. These follow by inserting the positive decomposition of $G$ for each completed word into the weighted sum. [Second-moment construction](../../round23/pauli/PROOF.md)

The archived $H_W$ are real symmetric matrices, verifying nonnegative compressions on all allowed old slots and on the fifth kernel. Hence $\operatorname{tr}(H_W V)\ge0$ for each old word. The integer checker verifies the two strict matrix signs
$$
 E^*(I\otimes M)E-\sum_W H_W\succ0,
 \qquad -\operatorname{Tr}_1 M\succ0.
$$
The latter is a full $3\times3$ test. Taking the trace of the first inequality against $V$ gives a strictly negative upper bound for the sum of the nonnegative pairings, since $\operatorname{tr}(M(I\otimes G))=\operatorname{tr}((\operatorname{Tr}_1 M)G)<0$. This argument imposes no invariance or reality on $G$ or $V$ and uses no averaging of the configuration.

For a unit vector on an actual old-slot support, projection onto the nominal support changes it by at most the matched projector distance $\delta$. Expanding its quadratic form then gives the lower bound $-2\delta\lVert H_W\rVert$ on that support. The fifth-slot constraint stays exact for every actual fifth measurement. For each word, its positive terms have total trace $\operatorname{tr} V$, so its possible negative pairing is at most $2\delta\lVert H_W\rVert\operatorname{tr} V$ in magnitude. The checker uses each absolute row-sum bound $B_W$ and proves $E^*(I\otimes M)E-\sum_WH_W\succ 2\delta(\sum_W B_W)I$. This retains the contradiction for all perturbations stated here. A uniform radius $1/15000$ also applies to the additional bounded-angle rows.

## Checking all tilts and angles in a certified cell

In each of the four old slots a word may select the anchor, the nearer companion, or its orthogonal mate. For a companion slot at centered azimuth $2\arctan s$, use $a$ and one of the following as columns spanning the selected perpendicular:
$$
 r(1-is)h-(1+is)w \quad\text{for } n,\qquad
 (1-is)h+r(1+is)w \quad\text{for } f.
$$
Both formulas remain valid at $r=0$. Real coefficients of $H_W$ mean that the compression at $-s$ is the conjugate of that at $s$. Either ordering of the two centered azimuths in a plane is therefore covered by the same form. Write $Q(s,r)$ for these columns tensored with $I_6$. It is affine separately in $s$ and $r$. Write $Q$ as the bilinear interpolation of its four corner matrices. In $Q^*H_WQ$, group the ordered corner-pair coefficients according to the coordinatewise sums of their corner indices. This gives the nine matrix coefficients of the bidegree-$(2,2)$ Bernstein expansion, up to positive scalar binomial factors. The checker proves them all positive definite using integer compression matrices and fraction-free elimination. This covers both intervals jointly. [Bernstein implementation](../../round23/arcs/latitude/verify.py)

For an all-azimuth certificate the checker tests the exact character identity for every $H_W$: a matrix entry between $|ij,k\rangle$ and $|lm,n\rangle$ vanishes unless the two torus characters $\theta_k-\theta_i-\theta_j$ and $\theta_n-\theta_l-\theta_m$ are equal for all independent $\theta_u,\theta_v$, $\theta_w=0$. Every ray of a particular slope is a diagonal rephasing of its zero-phase version, so its restriction has the same positivity. The rephasing can be chosen afresh for each old slot because the identity is verified on the individual form.

The standalone replay loads only archived integer certificates and shared exact arithmetic routines. Floating-point semidefinite optimization was used to find real symmetric duals. [Verifier](verify.py) · [Certificate directory](certificates/)
