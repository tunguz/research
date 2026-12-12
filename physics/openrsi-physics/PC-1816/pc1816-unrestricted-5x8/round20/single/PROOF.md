# Three free bases in an order-three orbit

**For two arbitrary complex bases sharing a ray $r$, suppose the three other bases are $E,RE,R^2E$, where $E$ is a real orthonormal basis and $R$ a real rotation by $120^\circ$ fixing $r$ in the same coordinates. Every viable trace-one Alice marginal satisfies $r^*G r<3/10$.** The conclusion still holds if each of the fifteen aligned Alice projectors moves by operator-norm distance at most $1/5000$, including independent movements of the repeated occurrences. The inequality refers to the reference axis $r$. The proof applies to arbitrary finite Bob POVMs, mixed states and complex perturbations. The two bases containing $r$ need not be real or have any symmetry. In particular all exact type-1 realizations in this family are excluded at $G=I/3$. [Integer verifier](verify.py) · [Certificate](cells.json)

## Repeated-ray words and rotation averaging

Use $r$ in both of its bases and select one outcome from each of $E,RE,R^2E$. If a setting excludes this word, its conditional Alice operators decompose $G$ as a sum of positive operators, each supported on the perpendicular plane of one selected ray. A real symmetric $H$ with positive semidefinite compressions to all those planes implies $\operatorname{tr}(HG)\ge0$. The same construction works with any positive number of bases containing $r$. [Conditional-operator criterion](../../round16/planes/PROOF.md)

The four selected rays remain a valid word after applying $R$ or $R^2$ because the free bases cycle and $r$ stays fixed. The expectations against $G$ of the three conjugates of $H$ must all be nonnegative. Their mean is a real symmetric matrix commuting with the rotation, hence equals $A P_r+B(I-P_r)$ where $A=r^T H r$ and $B=(\operatorname{tr}H-A)/2$. In particular this average acts as a scalar on the real rotation plane and on its complexification. No invariance assumption on $G$ or on either basis through $r$ is needed.

Let $D=2\max_i\sum_j|H_{ij}|$, an upper bound on the spectral diameter. The certificate establishes $B\ge0$ and
$$
 \tfrac{3}{10}A+\tfrac{7}{10}B
 =\frac{7\operatorname{tr}H-A}{20}<-\frac{D}{5000}.
$$
Thus $A<B$ and the same strict upper bound holds for $gA+(1-g)B$ whenever $g=r^*G r\ge3/10$.

For a projector perturbation of norm $\delta<1$, a unit vector perpendicular to the actual ray is at projector distance at most $\delta$ from its normalized projection into the reference perpendicular plane. Expectations of $H$ on the two unit vectors differ by at most $D\delta$, by splitting their projector difference into its positive and negative parts. Consequently each of the three reference matrices has expectation at least $-D\delta$ if its *actual* word has a decomposition. The rotated words may have different decompositions. Averaging gives a contradiction even at $\delta=1/5000$.

## Exact chamber certificate

Take $E$ to be the coordinate basis. Signed coordinate permutations preserve it as a set of rays. Reversing orientation only exchanges $R$ and $R^2$, so take $r_0\ge r_1\ge r_2\ge0$. Stereographic coordinates give
$$
 r=\frac{(1-s^2-t^2,2s,2t)}{1+s^2+t^2},\qquad
 0\le t\le s\le1/2,\qquad s^2+t^2+2s\le1.
$$
Indeed $s=r_1/(1+r_0)$, $t=r_2/(1+r_0)$, and the quadratic inequality implies $s\le\sqrt2-1<1/2$. Rodrigues' formula gives $R=(3rr^T-I+\sqrt3\,[r]_\times)/2$. The projective representatives of $RE$ and $R^2E$ are its columns and rows.

The archive encodes a quadtree of the closed square $[0,1/2]^2$ and 209 real symmetric integer matrices $H$. A discarded cell must be disjoint from the ordered chamber by strict interval tests; touching its boundary does not suffice. On each certified cell the verifier finds a positive definite coordinate-plane compression of $H$ from its trace and determinant. Hence $H$ has at least two positive eigenvalues. For a unit ray $v$, its perpendicular compression has determinant $v^*\operatorname{adj}(H)v$ and, by interlacing, a positive larger eigenvalue. Strict positivity of this quadratic form proves the compression positive definite. It is tested on $r$ and on one ray from each of $RE,R^2E$. The coordinate-plane check already supplied the outcome from $E$. This gives $B\ge0$ as well. Finally the verifier checks the strict averaged trace inequality on the whole cell.

All variable interval endpoints use units of $2^{-26}$, with outward rounding. The square root in Rodrigues' formula is enclosed by consecutive scaled integers using the integer square root. The verifier traverses all four children of every subdivision and checks the end of the tree. There are 8,981 certified leaves and 446 leaves strictly outside the chamber. Replay takes only standard-library Python.

The complementary case of an arbitrary complex order-three unitary with a seed unbiased to $r$ also has a full exact exclusion near $I/3$. [Unbiased-axis theorem](UNBIASED.md)

## A test for complex seed bases

For an arbitrary complex seed and any order-three unitary with distinct eigenvalues, an additional exact test applies to the three words that use $r$ and one entire orbit $v,Rv,R^2v$. Take an eigenbasis of $R$ with first ray $r$. Write $(p_i,m_i,n_i)$ for the three squared coordinates of seed ray $v_i$, and $(g,g_+,g_-)$ for the diagonal of the marginal in this basis. Every viable state must satisfy, for each $i$,
$$
 \sqrt{p_i g}\le\sqrt{m_i g_+}+\sqrt{n_i g_-}.
$$
For a diagonal marginal these three inequalities characterize whether these three words each admit an excluding POVM on a purification.

To see this, average a word decomposition under the cyclic group. It gives a diagonal positive operator supported on $r^\perp$, plus $X,RXR^*,R^2X(R^*)^2$ with $X\succeq0$ and $Xv_i=0$. Thus $X_{00}=g/3$, $X_{11}\le g_+/3$ and $X_{22}\le g_-/3$. Writing $X$ as a Gram matrix and applying the triangle inequality to its three columns weighted by the coordinates of $v_i$ proves necessity. For sufficiency, take three collinear Gram vectors. Fix the first length at $\sqrt{g/3}$, vary the other lengths between zero and their upper bounds, and choose the phases to cancel the first weighted vector. This realizes $Xv_i=0$, including when one or more coordinates vanish. Cyclic averaging removes the off-diagonal entries. The nonnegative residual diagonal is supported on $r^\perp$ and completes the word decomposition. Apply this argument separately to each $i$.

For example, at $G=I/3$ any seed entry with $p_i>2/3$ rules out the entire configuration, since $(\sqrt{m_i}+\sqrt{n_i})^2\le2(1-p_i)$. These three analytic tests leave some complex orbits unresolved.
