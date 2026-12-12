# Eight real measurements and a sharp spherical bound

**Theorem.** Let $P$ be any finite list of unit real three-vectors with positive weights satisfying $\sum_i w_i u_i u_i^T=I$. Put $\tau=17/24$. For $x$ uniform on the unit sphere,
$$
 F(P)=\Pr\{\max_i |x^Tu_i|\le\tau\}\le 1/8.
$$
An orthonormal basis attains equality. Its three pairs of antipodal open caps are disjoint and each has normalized area $q=1-\tau=7/24$.

## Simultaneous selection

Take eight such lists. If their closed failure sets cover the sphere, each has measure exactly $1/8$ and the interiors are pairwise disjoint. All boundaries lie on finitely many small circles $u^T x=\pm\tau$. Discard duplicate circles and remove the finite set of intersections between different circles from the sphere. The remainder is path connected.

On this remainder, any boundary point of a failure set lies on just one circle. Nearby the set fills one closed side of that circle. All active inequalities there, even from different lists, require the same side, since $|x^T u|\le\tau$ always chooses the side containing the equator. No other failure set can contain the point without overlapping the first one on an open region. By closedness and finiteness the other side is then uncovered nearby. Thus under the covering assumption there can be no boundary point in the remainder, contrary to connectedness and the measures of the sets.

Consequently some $x$ allows a choice with $|u^Tx|>\tau$ in every list. Change signs toward $x$. Any two choices satisfy
$$
 u^T v \ \ge\ (u^T x)(v^T x)-\sqrt{1-(u^T x)^2}\sqrt{1-(v^T x)^2}
 \ >\ 2\tau^2-1=1/288 .
$$
This also works for fewer lists by repetition.

## Reduction to at most five rays

A dependence among the projectors lets us change the weights while keeping the sum fixed, until at least one weight vanishes. A nontrivial dependence has coefficients of both signs by taking traces. Deleting rays can only increase $F$. Real symmetric $3\times3$ matrices have dimension six. Thus six independent projectors are the only remaining obstacle once the five-ray bound has been proved.

There is a maximum over all tight frames with up to six rays. Pad shorter lists with duplicates and zero weights, and take a compact set of six unit vectors and six nonnegative weights summing to three under the frame identity. Count all six rays in the definition of $F$ even at zero weight. The integral is continuous by bounded convergence, since a finite set of cap boundaries has area zero. At a maximizer with a zero weight or dependence we can delete down to five and apply the finite bound below.

Suppose therefore that a maximizer consists of six independent projectors with all weights positive. Write $H=L^TL>0$ and replace each $u_i$ by $Lu_i/\|Lu_i\|$. The value $F(H)$ on the new list is independent of the choice of $L$ by rotation invariance. These lists admit positive weights exactly on the open connected set
$$
 H^{-1}=\sum_i v_i u_i u_i^T,\qquad v_i>0 .
$$
Indeed the new weights are $v_i\|Lu_i\|^2$. Openness follows from independence, and the positive cone before inversion is convex. We show $F(H)$ is constant on this set if it attains its maximum there.

For clarity, let $u_i$ now denote the **current** transformed vectors. Smooth the failure indicator to $\prod_i\phi(t_i)$ with $t_i=x^Tu_i$. Here $\phi$ is smooth, even, nonincreasing on the positive half-line, one up to $\tau-\epsilon$ and zero from $\tau+\epsilon$ onwards. The integrals $F_\epsilon$ converge uniformly since $|t_i|$ is uniform on $[0,1]$.

Use the operator $\mathcal L$ given by summing the second derivatives at $s=0$ along
$$
 H(s)=L^T e^{2sS} L,\qquad
 S\in\{\sqrt2 E_{aa},\ E_{ab}+E_{ba}\ (a<b)\}.
$$
Take the positive square root for $L$ at each starting point. The operator has smooth coefficients, no zero-order term and a positive definite second-order part because the tangents $2L^TSL$ span the symmetric matrices. Along a curve use $e^{sS}L$ as factor. Thus $\dot u_i=(I-u_iu_i^T)Su_i$. The covariance identity
$$
 \sum_S S_{ab}S_{cd}=\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}
$$
gives $\sum_S\dot u_i\dot u_i^T=I-u_i u_i^T$ and $\sum_S\ddot u_i=-2u_i$. The latter sum is parallel to $u_i$ by orthogonal invariance of the covariance, and its component along $u_i$ follows by differentiating unit length twice.

In $\mathcal L$ applied to the product, terms with derivatives at just one index therefore match those of the spherical Laplacian in $x$. Its integral vanishes. For two indices put $a=t_i,b=t_j,c=u_i^Tu_j$. The covariance difference from the spherical Laplacian is
$$
 \sum_S \dot t_i\dot t_j-(c-ab)=2(a-cb)(b-ca).
$$
Indeed the covariance before subtraction is $c(1-a^2-b^2+abc)+(b-ac)(a-bc)$. This difference is multiplied by $2\phi'(a)\phi'(b)$ and the remaining nonnegative factors. On any compact subset of the domain $|c|$ stays uniformly below one for each distinct pair. For small enough $\epsilon$ we have $\tau-\epsilon>|c|(\tau+\epsilon)$. When both derivatives are active the factors $a-cb,b-ca$ have the signs of $a,b$ respectively. The product is nonnegative, so $\mathcal L F_\epsilon\ge0$ there.

Here is the maximum argument for the uniform limit. If the set of maxima is nonempty and proper, choose a center $H_0$ outside it sufficiently near a relative boundary point that the ball of radius $3r/2$ is compactly inside the domain, where $r>0$ is the distance to the maximum set. In Euclidean matrix coordinates the function
$$
 h(H)=\exp(-A\|H-H_0\|^2)-\exp(-Ar^2)
$$
has $\mathcal L h>0$ on the closed annulus of radii $r/2,3r/2$ for large $A$. After factoring out the exponential the positive quadratic term in $A$ dominates the bounded linear terms by uniform ellipticity there. For small $\delta>0$, $F+\delta h$ at a nearest maximum strictly beats both boundary spheres. The inner sphere has a strict gap for $F$ by compactness and the outer sphere has $h<0$. Uniform convergence gives an interior maximum of $F_\epsilon+\delta h$ on the annulus, contradicting its strictly positive $\mathcal L$ there. This proves constancy.

Finally retain three linearly independent underlying vectors and send the other three $v_i$ to zero along a segment. The endpoint matrix stays positive definite, the three retained transformed vectors give a tight frame and hence an orthonormal basis. The limiting six-ray failure probability is at most that of this basis. This proves the reduction.

## The finite five-ray bound

Pad to five as above. Write $1\ge w_0\ge\cdots\ge w_4\ge0$, $s_{ij}=|u_i^Tu_j|^2$, and let $p_{ij}$ denote the intersection probability of the two antipodal cap pairs. The basic constraints are
$$
 \sum_i w_i=3,\qquad w_i+\sum_{j\ne i} w_j s_{ij}=1,\qquad
 w_i+w_j\le 1+(1-s_{ij})w_iw_j .
$$
The middle identity tests the frame at $u_i$. The last follows from a two-by-two principal minor of the complement of the Gram projection of the columns $\sqrt{w_i}u_i$. The complement also gives $w_i\le1$.

Suppose $F>1/8$. Every three cap pairs contain an intersecting pair, since three disjoint pairs already cover $7/8$. Intersecting pairs require $|u_i^Tu_j|>1/288$ by the selection inequality. For four and five pairs the two-term inclusion-exclusion lower bound must be less than $7/8$. The checker relaxes these to
$$
 \sum_{\{i,j\}\subset J}s_{ij}\ge 1/288^2\quad (|J|=3),\qquad
 \sum_{\{i,j\}\subset J}p_{ij}\ge(|J|-3)\,7/24\quad (|J|=4,5).
$$

The [lens estimates](LENS.md) give upper bounds on $p_{ij}$ by affine functions of $s_{ij}$ within each box. For any product $w s$ the linear expression $z s+v w-zv$ is a lower bound when $z,v$ are both lower endpoints or both upper endpoints and an upper bound at opposite endpoints. This follows from $(w-z)(s-v)$. Apply both choices to the middle identity in each direction. For the complement inequality first replace one factor $w_j$ on the right by its upper endpoint and then use a lower bound for $w_i s_{ij}$, and also exchange $i,j$.

The [checker](verify.py) starts all fifteen weights and squared overlaps together in the unit cube, with ten more variables for lens probabilities. It tightens weights by order and trace three times at each node. The [certificate](cap.gz) is a tree in preorder. A B line gives a coordinate to bisect exactly, retaining both closed children. An X line requires an empty interval. A D line gives increasing row indices and positive integer multipliers for the indicated inequalities $c\cdot x\le b$. After summing them, the checker minimizes the combined left side over the current box, allowing the full unit interval for every lens probability. It requires this minimum to be strictly greater than the combined right side. This proves impossibility even when rounding the search multipliers has left some small nonzero coefficients.

There are 20,858 splits, 10 interval contradictions and 20,849 linear contradictions, of maximum depth 79. The entire replay uses integers. It imposes only necessary conditions and covers all boxes. This proves the five-ray bound and completes the theorem.
