# A positive lower bound on the squared overlap of the repeated rays

Let the distinct rays $u,v$ each occur in two disjoint pairs of Alice bases and let the fifth basis be arbitrary. Write $p=|\langle u,v\rangle|^2$. At maximal entanglement, viability now requires
\[
              \frac{729}{10729}<p<\frac18 .
\]
The lower bound holds independently throughout $\|G-I/3\|_{\rm op}+2\delta\le1/150000$, where $G$ is the trace-one Alice marginal and $\delta$ is the maximum matched projector displacement. The repeated occurrences may split. The Round 20 upper bound holds on the larger corresponding region of radius $1/120000$. Both results allow mixed shared states and arbitrary finite Bob POVMs. [Previous upper bound](../../round20/disjoint/PROOF.md) · [Integer verifier](verify.py) · [Chart certificate](low_overlap.json)

## A measurement constraint summed over the fifth basis

Fix one ray $a$ from one companion pair in $v^\perp$ and one ray $b$ from the other. Choose $u$ on both settings through it. Each fifth outcome $x$ now gives a four-ray word $(u,a,b,x)$. Let $H$ be Hermitian with positive semidefinite compressions to the three planes perpendicular to $u,a,b$. Suppose it satisfies
\[
          h=\operatorname{tr}H<0,\qquad 3h^2>\frac{1001}{1000}\|H\|_F^2 .
\]
We show that some fifth outcome makes this word impossible.

At the reference geometry, a conditional decomposition of $I$ for the word has a positive term $F$ on $x^\perp$ with $F\preceq I$. All remaining summands have nonnegative trace pairing with $H$, so $\operatorname{tr}(HF)\le h$. The compression of $H$ to $x^\perp$ has at most one negative eigenvalue by interlacing, since $H$ already has a positive semidefinite plane compression. Call the smaller eigenvalue $\lambda_x$. The negative trace pairing implies $\lambda_x<0$, and $F\preceq I$ gives $\lambda_x\le\operatorname{tr}(HF)\le h$. The larger eigenvalue is nonnegative. Thus
\[
 x^*\operatorname{adj}(H-hI)x=\det((H-hI)|_{x^\perp})\le0
\]
for normalized $x$, with the vertical bar denoting compression. Summing this inequality over the three outcomes of the free basis contradicts
\[
  \operatorname{tr}\operatorname{adj}(H-hI)
       =\tfrac12(3h^2-\operatorname{tr}H^2)>0 .
\]
All three words use the same $H$ and may have different excluding measurements. This avoids parameterizing or sampling the free basis.

For a perturbed word, compress every actual positive summand back to its nominal perpendicular plane before merging duplicates. After scaling by three the new sum $T_x$ obeys $\|T_x-I\|_{\rm op}\le\eta=3(\|G-I/3\|_{\rm op}+2\delta)$. The free summand satisfies $F\preceq (1+\eta)I$ and $\operatorname{tr}(HF)\le h+\eta\sqrt3\|H\|_F$. Use $\eta\le1/50000$ and put $t=(h+\eta\sqrt3\|H\|_F)/(1+\eta)<0$. As above $\lambda_x\le t$ for each $x$. The shift $d=t-h$ is nonnegative and at most $2\sqrt3\eta\|H\|_F$. Writing $B(t)=\operatorname{tr}\operatorname{adj}(H-tI)$, the quadratic identity $B(h+d)=B(h)+4hd+3d^2$ gives
\[
 B(t)> (1/2000-24\eta)\|H\|_F^2>0.
\]
The three necessary determinant inequalities would give $B(t)\le0$. [Conditional projection estimate](../../round19/pairs/PROOF.md)

## Generating a witness which stays valid as the overlap decreases

Take coordinates $(e_1,e_2,v)$ with $e_1$ along the component of $u$ perpendicular to $v$. Rephasing makes $u$ proportional to $(1,0,s)$ with $s=\sqrt{p/(1-p)}$. The other two selected rays are columns from the pairs
\[
 (1,A,0),(-A,1,0),\qquad (1,B+iC,0),(-B+iC,1,0).
\]
Pick the nearer outcome to $e_1$ first in each pair, exchange the two bases so the first has the smaller slope magnitude, rephase $e_2$ to make that slope nonnegative, and conjugate if necessary. The resulting chart has $0\le A\le1$, $0\le C\le1$ and $A^2\le B^2+C^2\le1$. This includes either slope zero and all boundary angles.

For each of the four choices of the two outcomes, put the unnormalized column representatives in $U=[u,a,b]$. If a Hermitian $3\times3$ matrix $M$ has all its principal $2\times2$ submatrices positive semidefinite, $H=UMU^*$ meets the three word-compression conditions. Indeed the vector $U^*y$ has the matching coordinate zero whenever $y$ is perpendicular to a column of $U$.

It suffices to build these matrices at $s_0=27/100$. For $0\le s\le s_0$ replace $H$ by $DHD$, where $D=\operatorname{diag}(1,1,s/s_0)$. This is still $U(s)MU(s)^*$, including at $s=0$. Because $v\perp a$, $v^*Hv\ge0$. The negative trace is therefore at least as large in magnitude after shrinking, while every entry's absolute value, and hence the Frobenius norm, can only decrease. All three compressions and the uniform trace margin persist.

## Two restrictions throughout the remaining overlap interval

For each anchor **every squared overlap between a companion ray and the projected other anchor must be below $400/481$**. In the same ordered chart as above, the other necessary condition is **$B<1/4$**, where $B$ is the real part of the second complex slope after phasing the first slope to be real nonnegative. These restrictions apply independently to both pairs of companion settings on the closed joint neighbourhood of radius $1/150000$.

To obtain them, increase the endpoint slope in the preceding argument to $19/50$. All viable $p<1/8$ then satisfy $s<1/\sqrt7<19/50$, so the contraction still applies. The same witness test excludes two closed subcharts at this larger endpoint. When $A\le9/20$, 70 matrices certify 1,899 cells. The largest companion squared overlap with the projected other anchor is $1/(1+A^2)$, since the two slopes are ordered. When $B\ge1/4$, seven matrices suffice for 83 certified cells. Both proofs include the boundaries and allow any fifth basis. [Tilt certificate](tilt.json) · [Phase certificate](phase.json)

## Closed chart replay

The archive contains 18 Gaussian-integer forms $M$ and a binary partition of $(A,B,C)\in[0,1]\times[-1,1]\times[0,1]$. The verifier checks every principal $2\times2$ compression of each $M$ exactly. On any certified parameter box, $U$ is a convex combination of its eight vertex matrices $U_i$ by affine interpolation. Consequently $UMU^*$ is a convex combination, with the products of the interpolation weights, of the Hermitian parts of $U_iMU_j^*$. The cone $-\operatorname{tr}L>\sqrt{1001/3000}\,\|L\|_F$ is convex. The verifier checks its strict inequality on all 36 distinct vertex-pair controls using only Gaussian integers. The common real scaling from clearing the input denominators preserves all tests.

All 807 certified cells and 65 strictly out-of-domain cells pass. The remaining range $729/10729<p<1/8$ is open for unrestricted companion pairs and free basis. When the two pairs through either anchor form a mutually unbiased triple with the projected other-anchor basis, the entire range is excluded for every free basis. [Unbiased companion sector](UNBIASED.md) Run `python3 -B round21/disjoint/verify.py` from the project directory.
