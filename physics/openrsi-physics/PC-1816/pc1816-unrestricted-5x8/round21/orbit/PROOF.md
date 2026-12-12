# The full complex three-basis orbit with distinct eigenvalues

Let $R$ be a qutrit unitary of order three with three distinct eigenvalues, let $r$ be any one of its eigenrays, and let $E$ be an arbitrary complex orthonormal basis. Use $E,RE,R^2E$ along with any two bases containing $r$. All these configurations have a word surviving every finite collection of Bob POVMs at maximal entanglement. More generally, with trace-one Alice marginal $G$ and maximum matched Alice projector distance $\delta$ from the nominal configuration, the same conclusion holds on
$$
                  \|G-I/3\|_{\rm op}+2\delta\le1/9000.
$$
The two other bases need not have any symmetry. The certificate can always select $r$ in both of them, so it also applies to any positive number of bases containing $r$. The projector movements may split the repeated ray. The proof includes complex mixed shared states. Round 20 treated real orbits and complex orbits with an unbiased shared ray. [Earlier real sector](../../round20/single/PROOF.md) · [Earlier unbiased sector](../../round20/single/UNBIASED.md) · [Exact replay](verify.py)

The repeated-eigenvalue families have a separate exact lower bound of eleven settings on the closed joint neighbourhood of radius $2^{-48}$. Together the results exclude eight Bob settings for every order-three orbit on the three free bases fixing the shared ray. [Repeated eigenvalues and Hesse endpoint](DOUBLE.md)

## Chart for all choices of axis and eigenmodes

Work in the seed basis $E$. Rephasing and permuting coordinates gives a unit vector $r_0\ge r_1\ge r_2\ge0$. Put $s=r_1/(1+r_0)$, $t=r_2/(1+r_0)$, $d=1+s^2+t^2$, and form the real orthogonal frame
$$
 r=(2-d,2s,2t)/d,\quad
 a=(-2s,d-2s^2,-2st)/d,\quad b=(-2t,-2st,d-2t^2)/d.
$$
Here $0\le t\le s\le1/2$ and $s^2+t^2+2s\le1$. Scaling $R$ by a cubic root of unity makes its eigenvalue on $r$ equal to one. On the remaining plane its eigenvalues are the two nontrivial cubic roots, so its spectral resolution in this frame has the form
$$
 2R=3rr^T-I+\sqrt3\,y(ab^T-ba^T)
       +i\sqrt3\,[x(ab^T+ba^T)+z(aa^T-bb^T)]
$$
for a real unit vector $(x,y,z)$. This is the expansion of the traceless Hermitian difference of the two eigenprojectors in the three Pauli matrices. Replacing $R$ by its inverse preserves the three settings and negates $(x,y,z)$. Conjugating all the coordinates negates $(x,z)$ and keeps $y$. Together these operations permit $x,y\ge0$ while $z$ may have either sign. Write $(x,y,z)=(2u,1-u^2-v^2,2v)/(1+u^2+v^2)$, so $u\in[0,1],\ v\in[-1,1],\ u^2+v^2\le1$. This covers the boundary, including zero seed-axis overlaps.

## Two sufficient word obstructions

Select $r,e_i,Re_j,R^2e_k$, repeating $r$ when required. At $G=I/3$, exclusion of four slots requires the opposite-pair overlap products $A,B,C$ to satisfy $F=A^2+B^2+C^2+AB+BC+CA\le1$. Here the three products are $r_i|R_{jk}|,r_j|R_{ki}|,r_k|R_{ij}|$. The verifier uses cyclic orderings with $i\le j,k$. For displaced projectors, compress each positive conditional operator back to the perpendicular plane of its nominal slot. This changes the sum from $G$ to a word-dependent $G_w$ with $\|G_w-G\|_{\rm op}\le2\delta$. Normalizing the nominal decomposition gives steered overlaps differing from their nominal values by at most $6(\|G-I/3\|_{\rm op}+2\delta)$. Telescoping the six four-factor monomials therefore requires $F\le1+144/9000=1.016$. This transfer and the four-state inequality hold also for slots selecting coincident rays. [Transfer proof](../../round19/pairs/PROOF.md) · [Exact four-state certificate](../../round6/rigidity_c2/REPORT.md)

The other obstruction supplies a Gaussian-integer Hermitian $H$. A strictly positive trace and determinant on one coordinate plane ensure two positive eigenvalues. For each of $r$, one column of $R$, and one conjugated row of $R$, the verifier proves $w^*\operatorname{adj}(H)w>0$. This is the perpendicular compression determinant for normalized $w$, and interlacing now gives positive compressions on all selected planes. The coordinate plane supplied the seed outcome. Write $N$ for the maximum row sum with each complex modulus bounded by the sum of the absolute real and imaginary parts. Each witness satisfies $1000\operatorname{tr}H<-N$ and $\|H\|_1\le3N$. Any excluding nominal decomposition of $G_w$ would entail $\operatorname{tr}(HG_w)\ge0$, whereas $\operatorname{tr}(HG_w)<-N/3000+3N/9000=0$. [Conditional-operator criterion](../../round16/planes/PROOF.md)

## Verifying a parameter box from its vertices

For a twice differentiable real function on a box, tensor-product linear interpolation at its vertices differs from the function by at most $\sum_j M_j h_j^2/8$, where $h_j$ is the width and $M_j$ bounds its pure second derivative in direction $j$. The one-variable remainder is $M_jh_j^2/8$. The interpolation operators commute and preserve the supremum-norm bound, so telescoping their product gives this estimate without mixed derivatives.

The frame $O=(r,a,b)$ equals $(2nn^T-I)\operatorname{diag}(1,-1,-1)$ for $n=(1,s,t)/\sqrt d$. Vary one parameter while keeping its sibling fixed. Then $n$ moves on a fixed great circle at angle $\theta=\arctan(h/A)$ with $h$ the varying coordinate and $A=\sqrt{1+\text{sibling}^2}\ge1$. Thus $|\theta'|\le1,|\theta''|\le2$. On that circle's plane the reflection $2nn^T-I$ has first-derivative norm $2|\theta'|$ and second-derivative norm at most $4|\theta'|^2+2|\theta''|$. Outside the plane it is constant. The frame derivative norms are therefore bounded by 2 and 8. For the axis parameters, $R=O R_0 O^T$ with constant unitary $R_0$, giving $\|R'\|\le4$, $\|R''\|\le24$. For the mode parameters, the Bloch vector is a permuted column of the same reflection construction in $u,v$. A Pauli combination with real coefficients has operator norm equal to their Euclidean norm. Consequently $\|R'\|\le\sqrt3<2$ and $\|R''\|\le4\sqrt3<7$. These bounds apply on the entire enclosing rectangle, including points outside the ordered chamber.

For a fixed Hermitian $K$, the second derivative of $w^*Kw$ has absolute value at most $2\|K\|_{\rm op}(\|w'\|^2+\|w''\|)$. Applying the preceding bounds gives interpolation errors, with $S=h_s^2+h_t^2$ and $U=h_u^2+h_v^2$, of at most $3S\|K\|_{\rm op}$ for the axis, and $(10S+3U)\|K\|_{\rm op}$ for a rotated outcome. The verifier uses $K=\operatorname{adj}(H)$ and its row-sum norm bound. It requires the **same** ray in each orbit basis to pass at all sixteen vertices of a cell after subtracting the error.

Some four-state leaves pass by direct interval arithmetic. The others use the following linear minorant. Write $A_l=r_i|R_{jk}|$ cyclically. Choose three nonnegative rational numbers $b_l$ and three complex rational directions $c_l$ with $|c_l|\le1$. Convexity of the quadratic $F$ on real triples and its nonnegative gradient at $b$ imply
$$
 F(A)\ge -F(b)+\sum_l( b_l+\textstyle\sum_m b_m)\,r_i\operatorname{Re}(\overline{c_l}R_{jk}).
$$
For each projected product $r_iR_{jk}$ the absolute pure second derivative bounds are $8+2\cdot2\cdot4+24=48$ in either axis variable and 7 in either mode variable. Each interpolation error is thus bounded by $6S+U$. The verifier evaluates the linear minorant at the vertices and subtracts $(6S+U)4\sum_l b_l$. It chooses $b_l,c_l$ from midpoint estimates of the entries. The norm and nonnegativity requirements suffice for validity at every point, independent of the quality of those estimates.

## Replay

The closed search rectangle is bisected along the largest weighted width with axis weights $(3,3,1,1)$. All interval calculations use integers with scale $2^{20}$ and outward rounding. The witness file lists the three diagonals followed by the real and imaginary parts of the three upper entries. The compressed preorder tree encodes a split, a strict outside-domain test, one of two four-state tests, or a witness index. The checker reconstructs every box, verifies its assigned obstruction, and requires end-of-file after the last leaf.

The archive contains **1,615 Hermitians** and **763,225 leaves**. Of these, 57,006 lie outside the chart, 90,188 satisfy the scalar test and 616,031 pass a Hermitian certificate. Run `python3 -B round21/orbit/verify.py` from the project directory. [Integer checker](check.cpp) · [Witness matrices](forms.txt) · [Compressed certificate](tree.bin.gz)
