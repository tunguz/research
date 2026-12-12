# Exact clique numbers on the regular H51 chart

Each certificate fixes one seed unitary $U$ and one trace-one marginal $G$. It proves viability for all $3^6=729$ words and gives matching lower and upper bounds on the maximum clique of their incompatibility graph. The regular-chart replay covers 102 parameter rows and 154 marginal choices, including 52 additional diagonal comparisons. [Parameters and marginals](../points/inputs.json) · [Sample results](../points/README.md)

## Geometry of a pair of words

Alice's bases are the coordinate axes and the five column bases of $D_5^kU$, where $D_5=\operatorname{diag}(1,\zeta_5,\zeta_5^2)$ and $0\le k<5$. A word selects one ray per basis. A rank-one effect covers the word if its vector is orthogonal to at least one selected ray. To cover two words, the vector must therefore lie in the orthogonal complements of a selected ray from each word. Two distinct rays give the line spanned by their conjugated cross product. A ray selected by both words gives its entire two-dimensional orthogonal plane. Positive semidefinite effects supported on a plane are sums of rank-one effects in that plane. Thus two words are compatible exactly when $G$ belongs to the sum of these line and plane cones. Taking both words equal gives the single-word viability test.

The implementation represents a Hermitian matrix by its three diagonal entries followed by the real and imaginary parts of its three upper-triangular entries. For rational half-angle $t$, cosine and sine are $(1-t^2)/(1+t^2)$ and $2t/(1+t^2)$. The chart includes the archived H51 row interchange and phase sign. The Fourier-modulus slices use exact radicals and, at 80° and 100°, a bisection enclosure of the unique root of $3x-4x^3=1/2$ in $[0,1/2]$. Projector construction uses integer intervals with denominator $2^{100}$. Every cross product is checked to have strictly positive squared norm before normalization. The exported vector of coordinate centers and its common error radius has denominator $D=2^{40}$, with outward rounding. A regenerated complex marginal uses the stored exact binary components and exact trace normalization. [Coordinate construction](supports.py) · [Interval operations](../geometry/f3_geometry.py)

## Certifying incompatibility

An integer covector $h$ separates a pair if $h(G)<0$ and $h$ is nonnegative on every eligible effect. For a line the verifier evaluates $h$ on its normalized projector. For a plane, let $u,v$ be its two orthonormal columns, and let $P_w=ww^*/\lVert w\rVert^2$. The verifier evaluates $h$ on $P_u,P_v,P_{u+v},P_{u+iv}$, obtaining $a,b,r,t$. The compression of $h$ to the plane is positive semidefinite exactly when

$$a\ge 0,\qquad b\ge 0,\qquad 4ab\ge(2r-a-b)^2+(2t-a-b)^2.$$

This follows by writing the two-by-two Hermitian compression in the basis $u,v$. The last two evaluations determine its complex off-diagonal entry. Interval lower bounds on the left and upper bounds on the right certify the inequality for every direction in the plane. [Dual check](pair_certificates.py)

## Certifying compatibility

The fast checker selects eligible line projectors and finitely many rank-one projectors inside each eligible plane. A positive decomposition on these columns is a valid witness. The supplementary primal check also accepts a complete plane block with integer coefficients $A,B,X,Y$ satisfying $A,B\ge0$ and $AB\ge X^2+Y^2$. Its Hermitian matrix in the plane basis has diagonal $A,B$ and lower off-diagonal entry $X+iY$. In the four normalized projectors used above, its coefficients are $A-X-Y$, $B-X-Y$, $2X$, and $2Y$. The verifier checks positive semidefiniteness before working with this signed representation.

Both primal checks reserve a positive coefficient $s/D$ on each of nine eligible rank-one projectors. Let $C$ be the real $9\times9$ matrix of these exact projector columns. An approximate inverse is rounded to an integer matrix divided by a power of two, giving a rational matrix $Q$. The integer interval checks establish

$$\lVert I-QC\rVert_\infty<1/2,\qquad 2\lVert Q\rVert_\infty\lVert G-G_{\rm proposed}\rVert_\infty<s/D.$$

The first inequality gives $\lVert C^{-1}\rVert_\infty\le2\lVert Q\rVert_\infty$ by the geometric series. Adding $C^{-1}(G-G_{\rm proposed})$ to the nine reserve coefficients makes the decomposition exact and leaves every reserve coefficient positive. The other line weights and plane blocks retain their proved positivity. The floating-point LP and inverse calculations only propose inputs for these integer inequalities. [Fast primal check](positive.cpp) · [Block primal check](pair_certificates.py)

The fast check uses 128-bit signed integer products. Every input center has magnitude at most $D+1$ and every radius is at most $D$. The checker bounds the approximate inverse entries by $10^7$, scales them by $2^{23}$ and rounds to integers. Each scaled inverse row consequently has absolute sum below $2^{50}$. The inverse-check row error is below $2^{96}$. The proposed decomposition uses nine reserve weights of $2^{20}$ and at most nine further integer weights of at most $2D$ apiece. With these limits, the final scaled residual after rounding up is below $2^{46}$, and twice its product with the largest inverse row sum is below $2^{97}$. These bounds also cover every intermediate product and sum in the integer certificate checks. The Python checks use arbitrary-precision integers.

## From pair certificates to the maximum

An integer dual for each pair in a stored clique proves the lower bound. For the upper bound, every pair starts as a possible edge. The numerical graph proposal selects pairs on which to attempt positive decompositions. The verifier removes a pair only after a compatibility proof. Any unresolved pair remains available to the upper graph. For diagonal $G$, cyclic rotation of the five orbit bases is implemented by $D_5$, which preserves $G$. A proved pair can then be transferred to its entire five-cycle orbit. Full-state calculations check pairs individually. Two diagonal comparison rows also use sparse algebraic compatibility witnesses tied to their recorded coordinates and weights. [Rows 547 and 659](../geometry/secondary/secondary_proof.py)

The clique search colors the remaining candidate vertices into independent sets at each branch. Any extension can use at most one vertex of each color. Branching in reverse color order and removing each visited vertex gives an exhaustive search with a valid upper bound on each remaining prefix. If a certified clique has size $k$ and the search exhausts the upper graph without finding size $k+1$, the true maximum equals $k$. The verifier also requires a positive cone certificate for every word. These conclusions apply at the recorded marginal for each row. [Point verification](certify_point.py) · [Clique search](../points/maximum_clique.cpp)

## Replay

From the `pc1816-unrestricted-5x8` directory, run the following with stock Python 3.9+ and a C++17 compiler supporting `__int128` and the GCC/Clang bit-count intrinsics. `--jobs` controls the number of concurrent workers. The second command replays one row including its diagonal comparison.

```sh
python3 -B round13/order5_h51/grid/verify_grid.py --jobs 4
python3 -B round13/order5_h51/grid/verify_grid.py --index 547
```

The replay checks the graph archive fingerprints, reconstructs the interval geometry, recomputes the positive witnesses selected by the graph proposal, verifies the saved pair certificates and repeats the clique search. Separate verifiers treat the named algebraic seeds. [Fourier and H0](../geometry/PROOF.md) · [Icosahedral and Peres seeds](../points/algebraic/PROOF.md)
