# Type 5 with any three spoke rotations and any free basis

**Theorem.** Type 5 at \(5\times8\) has a word surviving every finite collection of Bob POVMs at maximal entanglement, uniformly over its complex realizations. Let \(G\) be the trace-one Alice marginal. If every labeled Alice projector is within operator distance \(\delta\) of the corresponding projector of a type-5 realization, the conclusion holds throughout the closed region
\[
                   \|G-I/3\|_{\rm op}+2\delta\le 1/4608 .
\]
The perturbed measurements may split the repeated rays. Mixed states are included. The census multiplicity is 219,016. [Census and exact replay](verify.py)

## The geometry and the error budget

The central basis is the coordinate basis. The three further bases, called spokes, each keep one different coordinate ray and rotate the orthogonal coordinate pair. The fifth basis is free. Each coordinate plane \(ij\) has a spoke mixing parameter \(p_{ij}\), the larger squared overlap of a coordinate axis with an outcome of its rotated pair. Relabel so the largest \(p_{ij}\) is \(p_{12}\). There is an outcome of the free basis whose normalized zeroth coordinate has squared magnitude at least \(1/3\), since all three add to one. Choose that outcome. Rephase the coordinates, rescale it and interchange coordinates 1 and 2 if necessary to write it as \((1,y,z)\), where \(y\ge z\ge0\) and \(y^2+z^2\le2\). This choice of the free outcome is used throughout the search.

Suppose a perturbed word can be excluded. On Alice's side write its positive conditional decomposition as \(G=\sum_l X_l\), where \(X_l\) annihilates the actual selected ray in slot \(l\). With \(Q_l\) the projector perpendicular to the nominal ray in that slot, take \(G_w=\sum_l Q_lX_lQ_l\). Each summand annihilates the nominal ray. Expanding the difference and using \(\sum_l\operatorname{tr}X_l=1\) gives \(\|G_w-G\|_{\rm op}\le2\delta\). Thus, even if an actual repeated ray has split, the nominal *shortened* word has a positive decomposition of \(T=3G_w\) with \(\|T-I\|_{\rm op}\le\eta=1/1536\). Different words may use different \(T\). [Conditional decomposition and projection estimate](../pairs/PROOF.md)

Conjugating the summands by \(T^{-1/2}\) gives a POVM excluding the normalized nominal rays steered by \(T^{1/2}\). Each absolute overlap differs from its nominal value by at most \(2\eta\). The four-state inequality consists of six products of four absolute overlaps, all in \([0,1]\), so its value on the nominal rays is at most \(1+q\), where \(q=48\eta=1/32\). [Exact four-state theorem](../../round6/rigidity_c2/REPORT.md)

The two Round 18 averages consequently give
\[
 c_i\le(3+4q)/5=5/8,\qquad
 p_{ij}+p_{ik}+4p_{ij}p_{ik}\le 3+3q .
\]
Here \(c_i\) is any squared coordinate of a normalized free outcome, and the second bound applies to any two spoke rotations. In the first average, the nominal four-state expression has mean at least \((1+5c_i)/4\). In the second, summing the expression over the three possible outcomes of the free basis gives at least the left-hand side. The same additive error works for each word before either sum is taken. [Free-basis average](../../round18/transversals/PROOF.md) · [Rotation-pair sum](../../round18/overlaps/PROOF.md)

## A word separator chosen from three central outcomes

In plane \(ij\), in index order \(i<j\), write the two rays up to normalization as \((1,t e^{i\phi})\), \((t,-e^{i\phi})\). Exchange the two outcomes to achieve \(c=\cos\phi\ge0\); this exchange sends \(t\) to \(1/t\) and \(\phi\) to \(\phi+\pi\). Reversing the coordinate order sends \(t\) to \(1/t\) and \(\phi\) to \(-\phi\), keeping the cosine. With \(R=\max(t,1/t)^2\), \(p=R/(1+R)\). The pair bound and \(p'\ge1/2\) imply \(p\le5/6+q=83/96\), so \(3/8\le t\le21/8\). This also disposes of the cases of unmixed spokes. The necessary pair bound in odds \(R,S\) is \(93RS\le67(R+S)+99\).

Choose any coordinate \(i\) as the central word outcome. Write the other coordinates as \(j,k\), and write the chosen free ray in that order as \((X,Y,Z)\). We seek a Hermitian matrix \(K\) with diagonal \((0,-r,-1)\), \(r>0\), and upper entries \(h=(h_{ij},h_{ik},h_{jk})\) in this order. The central basis and the spoke fixing \(i\) can both select \(i\). The two remaining spokes have rotated pairs in \(ij,ik\). In the first plane impose
\[
         2\operatorname{Re}(h_{ij}e^{i\phi})=r u .
\]
An outcome has nonnegative expectation if \(u\ge t\) or \(u\le-1/t\), by direct evaluation on the two rays. Likewise set \(2\operatorname{Re}(h_{ik}e^{i\psi})=v\) with \(v\ge t'\) or \(v\le-1/t'\) for the other spoke. The numbers \(u,v\) can exceed the positive threshold. This is important when a free coordinate vanishes.

Consider \(2h\) as a vector in a real six-dimensional Euclidean space. The two imposed components have independent unit normals, squared norm cost \(r^2u^2+v^2\), and contributions \(ru\,XYc+v\,XZd\) to the free-ray cross term, where \(d=\cos\psi\). The squared norm of the remaining part of the free-ray functional is
\[
       D=(XY)^2(1-c^2)+(XZ)^2(1-d^2)+(YZ)^2 .
\]
Define
\[
 L=rY^2+Z^2-ru\,XYc-v\,XZd,\qquad
 B=4r-r^2u^2-v^2-(1+r)^2/256 .
\]
It suffices to find \(B>0\) and \(L\le\sqrt{BD}\). Indeed a remaining vector of norm at most \(\sqrt B\) can then give the free outcome nonnegative expectation. If \(D=0\), the condition is simply \(L\le0\). In either case
\[
   \|h\|^2\le r-(1+r)^2/1024 .
\]
For fixed angles \(t,t'\), amplitudes, projected values and \(r\), the function \(L-\sqrt{BD}\) is convex in \((c,d)\) on the unit square. The square root is concave since \(D\) is concave and nonnegative. A single choice of the two projection rules and \(r\) valid at the four corners therefore works throughout a closed cosine rectangle.

The \(jk\) block is negative definite since \(|h_{jk}|^2<r\). The \(ij\) block has a positive eigenvalue since the imposed projection is nonzero. Hence \(K\) has signature \((+,-,-)\). The matrix \(H=-\operatorname{adj}K\) is positive semidefinite on the plane perpendicular to each selected ray: the planar determinant is \((\det K)u_0^*Ku_0\ge0\) for unit ray \(u_0\), and interlacing gives a positive eigenvalue. Its trace is \(-r+\|h\|^2\le-(1+r)^2/1024\). Its trace norm is at most \(\|K\|_F^2\le(1+r)^2\), by summing the eigenvalue pair products in absolute value. It follows that \(\operatorname{tr}(HT)<0\) since \(\eta<1/1024\). A positive decomposition of the nominal word would require \(\operatorname{tr}(HT)\ge0\). [Adjugate separator](../../round16/planes/PROOF.md)

## Exact finite check

Divide each free amplitude in \([0,3/2]\) into 16 equal closed intervals. Of the 136 ordered cells, 62 violate the amplitude or probability bounds everywhere. On the other 74 cells the checker divides each spoke's tilt and cosine intervals into \(16\times4\) boxes. For each triple of spoke boxes obeying the largest-tilt rule and the necessary pair bounds, at least one central coordinate must pass the separator test. The test for a given center uses only the two incident spokes, allowing the result to be reused across choices of the third. Sixty-nine amplitude cells pass on the first grid. All five remaining cells pass on a \(32\times8\) spoke grid. Every box is closed.

The checker uses units of \(2^{-16}\). It rounds available norm budgets down and required contributions up, including signs when multiplying a negative deficit. Finitely many positive diagonal ratios and positive-threshold increases are sufficient. The projection rules can depend on the actual tilt inside a box, for example \(u=\max(t,5/4)\); the interval bounds cover their entire range and the same rule works at all four phase corners. The verifier regenerates every cell. [Integer interval checker](verify_boxes.cpp) · [Python entry point](verify.py)
