# A global parameter test for the AdS solutions

Use \(\Lambda=-1,\ c=1\) as in [SOLUTION.md](SOLUTION.md). This note gives an implicit classification, including solutions far from affine data. With one axis distinguished, there are **three input numbers** \(g,p,K\). Each open parameter chart below supplies one real analytic scalar. A triple is accepted when that scalar vanishes in at least one chart. There is no free function or second set of axis parameters to choose. Each accepted triple determines one oriented interval solution, with the remaining identifications and quotients given in [GEOMETRY.md](GEOMETRY.md).

[The uniform shooting construction](UNIFORM_SHOT.md) now replaces the choice of charts by one real analytic lifted phase on an open domain. It fixes the two sections and gives a time bound at each order. The chart proof below remains useful for the Lean result and for local logarithmic coordinates.

[Match.classification](lean/MatchResult.lean) proves the analytic test in Lean, including a single exact chart near each admissible triple. [Catalog.realize and Catalog.describe](lean/NegativeGeometry.lean) connect it to the geometric isometry classes. See [the verification boundary](NEGATIVE.md#5-verification-boundary).

[The Lean endpoint construction](ADS_VERIFICATION.md) proves existence, uniqueness, joint analytic dependence and local inversion in volume coordinates. The reciprocal chart below gives a second derivation and the cover used for the global test. See [the fixed-order and all-order graph results](BRANCH_TOPOLOGY.md) for what is known about these zero sets.

The term “oriented” here only specifies which endpoint is first. The characterization does not determine the topology or the complete list of components of the scalar zero sets. In particular [the local bifurcations](BIFURCATION.md) do not by themselves exhaust the global parameter space.

## 1. Logarithmic variables and necessary bounds

For the negative sign \(P>0\) at both axes and \(K>0\). Indeed if \(P\) vanishes at an axis so does \(K\), by expanding \(GP^2(QP'/P)'\) and using \(P=Q=0\). For \(K=0\) the angles can be diagonalized by a constant shear. The other diagonal entry \(S=Q/(GP)\) obeys \((Q(\log S)')'=2G>0\). At an end \(S\) is positive or has a simple zero, so \(Q(\log S)'\) has limit zero or \(Q'\). Its right limit minus its left limit cannot be positive. This contradiction also excludes \(K=0\) when \(P\) vanishes nowhere.

On the interior put
\[
 F=\log G,\quad B=\log P,\quad L=P/G,\quad J=K/(GP^2),\quad
 C=-2+6G,\quad H_1=-2+2G+L,\quad H_2=2G-L+J .
\]
Here \(C\) denotes the function \(Q''\) only within this note. The reconstruction equations read
\[
 Q''=C,\qquad (QF')'=H_1,\qquad (QB')'=H_2 .\tag{1}
\]
Set \(u=F'\), \(v=B'\), \(D=2H_1+H_2\) and
\[
 e=Q'(2u+v)-Q(u^2+uv+v^2)-D .
\]
Substitution in (1) gives
\[
 (Qe)'=0,\qquad QW'+3Q'W+10G''=-\frac{P}{GQ}e,\quad W=G'''/G .
 \tag{2}
\]
Thus (1) suffices on any trajectory smooth at its first axis. There \(Qe\to0\), so the original equation holds. These algebraic identities are checked in [check_flow.py](check_flow.py).

At a maximum of \(G\), \((QF')'\le0\), including at either endpoint by the inward derivative test. Hence **\(0<G<1\)** everywhere. Write \(m=\langle G\rangle\) for the uniform mean in \(x\). Integration of (1) gives
\[
 m<1/3,\qquad \langle L\rangle=2(1-m),\qquad
 \langle J\rangle=2(1-2m).
\]
Since \(K=G^3L^2J\), Hölder's inequality with weights \(1/2,1/3,1/6\) gives
\[
 0<K\le8m^3(1-m)^2(1-2m)<\frac{32}{729}.
 \tag{3}
\]
Equality in the first upper bound forces \(G,L,J\) proportional, then constant by their product. Conversely, homogeneous solutions saturate it. The last inequality follows by differentiation on \(0<m<1/3\). Another constraint from \(e=0\) is
\[
 \left((GP^2)^{1/3}(2F+B)'\right)'
   =-\tfrac13(GP^2)^{1/3}(B'-F')^2 .
\]
Thus the weighted derivative on the left is nonincreasing.

## 2. Initial data without a coordinate scale

Take \(g=G_-,\ p=P_-\) and the constant \(K\), with \(0<g<1,\ p>0,\ 0<K<32/729\). Fix the arbitrary origin and scale of \(x\) temporarily by \(x_-=0,\ Q'_-=1\). For example (1) forces the initial derivatives
\[
 G'_-=p-2g(1-g),\qquad
 G''_-=\frac K{2gp}-2(1-g)(p-g),\qquad W_-=-10G''_-/3 .
\]
The entire germ is unique as shown next.

Remove the scale of \(x\) by using \(ds=dx/\sqrt Q\), and write
\[
 r=(\log Q)_s,\qquad Z=(F,B),\qquad z=Z_s=(f,b),\qquad H=(H_1,H_2).
\]
The scalar \(r\) here is unrelated to a spacetime radius. Equations (1)–(2) become
\[
 Z_s=z,\qquad r_s=C-r^2/2,\qquad z_s=H-rz/2,\qquad
 \mathcal E=r(2f+b)-f^2-fb-b^2-D=0 .\tag{4}
\]
Indeed \(\mathcal E=e\) and \(\mathcal E_s=-r\mathcal E\) under the differential equations. Reversing the direction of \(s\) negates both \(r\) and \(z\).

### The regular axis germ

Orient \(s\) inward at either end. Then \(r\to+\infty\). Use \(t=1/r,\ h_0=1-2Ct^2\), so \(dt/ds=h_0/2\). The integral equations for \(Z(0)=Z_0,\ z(0)=0\) are
\[
\begin{split}
 Z(t)&=Z_0+\int_0^t\frac{2z}{h_0}\,d\tau,\\
 z(t)&=\frac1t\int_0^t\frac{2\tau H-2C\tau^2 z}{h_0}\,d\tau .
\end{split}\tag{5}
\]
All functions inside the integrals are evaluated at \(\tau\). Here are quantitative estimates establishing the analytic claim. Use the maximum norm on vectors. On a fixed compact box of \((Z_0,K)\), enlarge the box slightly into the complex domain. Choose \(M\ge1\) bounding \(C,H\) and their first \(Z\)-derivatives in operator norm for this enlarged parameter set and \(\|Z-Z_0\|\le1\). Such a bound exists since \(G=e^F,\ P=e^B\) make every source entire in the logarithms and \(K\).

Take \(0<\rho\le1/(64M)\) and the closed ball \(\max(\|Z-Z_0\|_\infty,\|z\|_\infty)\le1\) of functions continuous on \(|t|\le\rho\) and holomorphic inside. Integrate along radii. The second integrand vanishes at zero so division by \(t\) is removable. We have \(|1/h_0|\le2\). For inputs a sup distance \(\Delta\) apart,
\[
 |\Delta(1/h_0)|\le 8M|\tau|^2\Delta\le\Delta .
\]
The first integrand has norm at most \(4\) and difference at most \(6\Delta\). In the second integrand, \(H-C\tau z\) has norm at most \(2M\) and difference at most \(3M\Delta\). Multiplication by \(2\tau/h_0\) gives bounds \(8M|\tau|\) and \(16M|\tau|\Delta\) for the integrand and its difference. After integration and division by \(t\) these become \(4M|t|\) and \(8M|t|\Delta\). Thus the map preserves the ball with contraction factor at most \(\max(6\rho,8M\rho)<1\).

The Banach fixed point is jointly holomorphic inside the complex parameter domain by locally uniform convergence of iterates starting at \((Z_0,0)\). Conjugation gives reality on real data. The same estimates on a real segment give uniqueness among continuous solutions there, since every continuous germ with these limiting values lies in the ball on some smaller segment. Under \(t\mapsto-t\) the equations are invariant if \(z\) also changes sign. Uniqueness gives even \(Z\), odd \(z\), and \(z=tH(Z_0,K)+O(t^3)\).

For clarity, recover \(q=\sqrt Q\) by \(q_s=rq/2\), so
\[
 q(t)=\kappa t\exp\!\left[\int_0^t\frac{1/h_0(\tau)-1}{\tau}\,d\tau\right],
 \qquad \frac{dx_{\rm in}}{dt}=\frac{2q}{h_0},\qquad \kappa>0 .
\]
Here \(x_{\rm in}\) is inward displacement. Thus \(x_{\rm in}=\kappa t^2+O(t^4)\) is analytic in \(t^2\), with analytic inverse for \(t^2\). We obtain smooth analytic \(G,P,Q\) in \(x_{\rm in}\) and a simple zero of \(Q\) with inward slope \(\kappa\). Choose \(\kappa=1\) at the first axis. Conversely, for inward displacement \(y\) at a smooth axis, \(Q=\kappa y+O(y^2)\) gives \(t=\sqrt Q/Q_y\sim\sqrt{y/\kappa}\), \(q/t\to\kappa\), and \(z=qZ_y=O(t)\). Integrating the regularized equations then gives (5) with both integration constants fixed. This proves uniqueness and rules out extra smooth, nonanalytic germs.

## 3. One scalar test for the other end

For small positive \(t\), (5) gives \(Z(t)=Z_0+O(t^2)\) uniformly on the enlarged parameter box. Cauchy's derivative estimate in \(Z_0\) on the smaller box gives the same order for the derivative of the correction. Thus, at fixed \(K,t\), the endpoint value \(Z_0\) can be recovered analytically from the measured value \(Z\) at \(t\). Denote by \(\mathcal V(Z,K,t)\) the corresponding inward velocity \(z(t)\). This is a known analytic function defined by (5) and inversion of a map close to the identity.

One precise convention for its domains is to take increasing closed boxes \(|Z_{0,i}|\le j\), \(1/j\le K\le j\) for integers \(j\ge2\), constructing (5) on slightly larger boxes. Take \(t\) small enough on each that \(h_0>0\) for real times up to \(t\) and the derivative norm of \(Z(t)-Z_0\) is below \(1/2\). The map is injective on each such convex box. Use its open image from the interior, keeping \(K\) as an unchanged coordinate. Every fixed finite axis datum lies in some interior and admits all sufficiently small \(t\). There is no requirement of a uniform radius for all axes.

The test for a triple \((g,p,K)\) is as follows.

1. Use (5) at \(Z_0=(\log g,\log p)\). Continue (4) into the interior while \(G<1\). For an integer \(N\ge3\), take the crossing \(r=-N\), if reached. Here
   \[
     (e^{-Ns}(r+N))_s=e^{-Ns}\big(C-(r+N)^2/2-N^2/2\big)<-e^{-Ns}/2 .
   \]
   Thus the crossing is unique and transverse even if \(r\) is not monotone in the middle.
2. Write \(Z_*,z_*=(f_*,b_*)\) for the position and velocity there. Use a box where \(t=1/N\) satisfies the bounds just specified and \((Z_*,K)\) is in the image. Set \(\widehat z=(\widehat f,\widehat b)=\mathcal V(Z_*,K,1/N)\). Require both velocities to have sup norm less than 1.
3. Accept if, for some such \(N\) and box,
\[
 \boxed{\ \mathcal M_{N,j}(g,p,K)=(b_*-f_*)+(\widehat b-\widehat f)=0\ } .\tag{6}
\]

Each pair of indices \(N,j\) gives an analytic matching function on an open domain. The indices select the crossing and inverse chart. The initial short germ can be taken on any sufficiently small disk since all such choices agree. The inequalities are strict, the inverse chart is open, and \(G<1\) persists along a compact initial segment through the crossing by continuous dependence. The flow up to a transverse crossing depends analytically on the initial parameters by ordinary differential equation theory and the implicit function theorem. Step 2 only uses the short regular axis construction. In particular the test never calls for guessing data at a singular second endpoint.

**Necessity.** On a smooth complete solution \(r\) runs from \(+\infty\) to \(-\infty\). The upper bound \(G<1\) holds. For all sufficiently large \(N\) the crossing is in the right axis germ with both velocities small. The right germ is oriented oppositely, giving \(z_*=-\widehat z\).

**Sufficiency.** At \(r=-N,Z=Z_*\), the two velocities \(z_*\) and \(-\widehat z\) both obey \(\mathcal E=0\) by (2) and reversal. Equation (6) gives the same value of \(b-f\). Along the line of that fixed difference, the derivative of \(\mathcal E\) in the direction \((1,1)\) is \(3(r-f-b)<0\) throughout the prescribed box of velocities. Thus \(z_*=-\widehat z\) exactly. The two solutions coincide near the crossing by uniqueness. The arbitrary positive scale of \(q\) in the right germ is chosen to match \(q\) there. Integrating \(dx/ds=q\) now gives a finite interval with two smooth axes. Equations (1)–(2) ensure the original system holds, and [the geometric construction](GEOMETRY.md) fills both axes.

The values of the residual for different \(N\) need not coincide. This chart description alone gives no finite bound on the number of choices. The [single-test alternative](UNIFORM_SHOT.md) avoids chart selection, although an unrestricted unsuccessful shot may run forever. A triple passing the test several times still determines just one solution by uniqueness of its first germ and continuation. Reversing the interval replaces \((g,p,K)\) by \((G_+,P_+,K)\) and acts on the lens labels as described in the geometry note. This gives a necessary and sufficient parameter description without an assumption that all solutions lie near Kerr.
