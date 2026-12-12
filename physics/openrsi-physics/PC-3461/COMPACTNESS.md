# Compactness and the dimension of the AdS parameter sets

Use the notation and normalization of [the matching problem](MATCHING.md). Keep the first axis distinguished. We count zeros of the function
\[
 W=G'''/G,\qquad (Q^4W')'=(6-28G)Q^3W.
\]
A nonzero smooth solution of this linear equation cannot vanish at an axis. Indeed the endpoint integral for its derivative in [the bifurcation proof](BIFURCATION.md) bounds the derivative on a short end interval by a constant times the sup norm on that interval. Zero initial value would then imply the solution is identically zero. Interior zeros are simple by ordinary uniqueness.

**Compactness theorem.** Fix an integer \(n\ge0\) and \(\kappa>0\). Consider all smooth solutions with \(K\ge\kappa\) that admit a smooth mode
\[
 (Q^4w')'=(6-28G)Q^3w,\qquad w(-1)=1,\qquad
 \#\{x\in(-1,1):w(x)=0\}=n .
 \tag{1}
\]
Here the interval is normalized to \([-1,1]\). These solutions, including their modes, form a compact set in \(C^\infty\) for \(G,P,Q,w\) and the usual topology for \(K\). The mode is unique by endpoint uniqueness. For non-affine solutions it is \(W/W(-1)\). The affine members are exactly the \(n\)-th resonances in [the spectral description](BIFURCATION.md). In particular the only possible affine limits of this non-affine stratum are on that curve.

The proof bounds both endpoint germs, excludes a long middle interval by oscillation, and then uses regular ODE dependence. No restriction on the relative slopes of \(Q\) at the two axes is assumed.

The [follow-up topology proof](BRANCH_TOPOLOGY.md) uses these bounds for a sharp large-order threshold, finite fibers and a description of how the graphs attach to the Kerr family. The [formal endpoint construction](ADS_VERIFICATION.md) verifies the local analytic input to the matching argument.

## 1. Uniform axis bounds

As in [MATCHING.md](MATCHING.md), put
\[
 F=\log G,\quad B=\log P,\quad L=P/G,\quad J=K/(GP^2),\quad
 D=-4+6G+L+J,\qquad C=Q''=-2+6G.
\]
We have \(0<G<1\), \(-2<C<4\), \(K<32/729\). Use an inward volume coordinate \(x\) independently at each end, with \(x=0,\ Q'(0)=1\), rescaling \(Q\) by the square of the coordinate scale. Write
\[
 R=Q',\qquad a=QF',\qquad d=Q(F'+B'),\qquad U=2F+B .
\]
The log equations and zero energy give
\[
 a'=L+2G-2,\qquad d'=J+4G-2,\qquad
 R(a+d)-(a^2-ad+d^2)=QD .
 \tag{2}
\]
Since \(Q\ge x-x^2\), the opposite endpoint is at least one unit away. Work on \(0<x\le x_0=1/4\), where
\[
 x-x^2\le Q\le x+2x^2,\qquad 1/2\le R\le 2 .
\]
Completing the square in (2) gives
\[
 (a-R)^2-(a-R)(d-R)+(d-R)^2=R^2-QD.
\]
Consequently \(a,d\) are uniformly bounded, and \(\lambda=QL,\ \mu=QJ\) obey
\(0<\lambda,\mu\le R^2+4Q\). Also \(\int_0^{x_0}(L+J)\,dx=O(1)\) by integrating the first two equations in (2).

For the lower bounds use \(\lambda^2\mu=KQ^3/G^3\ge\kappa Q^3\). The upper bounds just proved imply
\[
 |\log\lambda|+|\log\mu|+|F|+|B|+|U|
       =O_\kappa(1+|\log x|).
 \tag{3}
\]
To remove the apparent logarithmic loss at the axis, observe that
\[
 \begin{aligned}
 Q(\log\lambda)'&=R+d-2a,& Q(\log\mu)'&=R+a-2d,\\
 a(\log\lambda)'+d(\log\mu)'&=-R U'+2D .
 \end{aligned}
\]
The last identity follows from (2). Hence
\[
 E=RU+a\log\lambda+d\log\mu,\qquad
 E'=CU+2D+(L+2G-2)\log\lambda+(J+4G-2)\log\mu .
 \tag{4}
\]
As the logs are uniformly bounded **above**, (3) gives the one-sided estimate
\[
 E'\ \le\ O_\kappa(1+|\log x|)+O(1)(L+J).
\]
The right side has uniformly bounded integral. For each individual smooth solution \(a,d=O(x)\) at the axis, so \(E(0)=U(0)\). Since \(E(x_0)\) is bounded, (4) bounds \(U(0)\) from below.

Finally \(d\ge-2x\) by (2), giving \((F+B)'\ge-2x/Q\). Thus \(F+B\) at the axis is bounded above by (3) at \(x_0\) plus a fixed constant. Now \(F\le0\) and \(F+(F+B)=U\) bounded below at the axis bound both summands from below. This proves
\[
 |F(0)|+|B(0)|=O_\kappa(1)
 \tag{5}
\]
at either axis. This step uses the energy identity to control concentration at the singular endpoints.

## 2. The middle interval has bounded length

Use \(ds=dx/\sqrt Q,\ r=(\log Q)_s,\ z=(f,b)=(F_s,B_s)\) oriented from left to right. By (5) and the uniform analytic construction of the germs in [MATCHING.md, section 2](MATCHING.md), a common \(N=N(\kappa)>3\) suffices for both germs down to \(|r|=N\). The two short end pieces have uniformly bounded \(s\)-length since in inward orientation \(dt/ds=(1-2Ct^2)/2\) for \(t=1/r\). We may enlarge \(N\) freely. Between the two crossings \(|r|\le N\) because \(r_s=C-r^2/2<0\) for \(|r|\ge3\).

The entire middle part lies in a compact region of the state variables \((F,B,r,f,b,K)\). Indeed energy gives
\[
 (f-r)^2+(f-r)b+b^2=r^2-D.
\]
Thus \(f,b,L,J\) are bounded, and \(G^3L^2J=K\ge\kappa\) with \(G<1\) bounds all three positive factors away from zero. The autonomous equations are smooth on a neighborhood of this compact region.

Suppose the middle lengths were unbounded. Translate the midpoints to \(s=0\). By compactness of the states and ordinary differential equation dependence, a subsequence converges on every bounded \(s\)-interval to a bounded trajectory on the whole line. The function \(U=2F+B\) on this trajectory has a finite limit as \(s\to+\infty\). To see this, take any positive solution \(q_s=rq/2\) and put \(A=(GP^2)^{1/3}\). The monotonicity identity from [MATCHING.md](MATCHING.md) reads
\[
 \left(\frac{A}{q}U_s\right)_s=-\frac{A}{3q}(b-f)^2 .
\]
The sign of \(U_s\) can change only from positive to negative, and \(U\) is bounded. Translate this limiting trajectory further towards \(+\infty\) and take another limit on compact intervals. Now \(U\) is constant. The same identity forces \(b=f\), hence \(b=f=0\) since \(2f+b=0\).

It follows that \(G=m,\ P=2m(1-m)\) are constant and \(J=2(1-2m)>0\), by the equations for \(z_s\). In particular \(m<1/2\). The remaining equation is \(r_s=6m-2-r^2/2\). A bounded full-line solution requires \(m\ge1/3\), since otherwise \(r_s\) is bounded above by a strictly negative constant. The scalar equation is autonomous, so a bounded solution is constant or monotone, and its forward limit is an equilibrium. A final translation gives a constant trajectory with
\[
 1/3\le m<1/2,\qquad r=r_0,\qquad r_0^2=12m-4 .
\]
All successive limits on bounded intervals can be realized by a single diagonal sequence of translated original trajectories. For example, to approximate the last limit on \([-j,j]\), choose each translation in reverse order of the limits, approximating on the resulting translated compact intervals to error \(1/j\) at each step.

Equation (1) in the \(s\) coordinate is
\[
 w_{ss}+\tfrac72 r w_s+(28G-6)w=0 .
\]
At each translated origin rescale the mode to \(w^2+w_s^2=1\) there. A subsequence converges in \(C^1\) on bounded intervals to a nonzero solution of the limiting constant-coefficient equation. Its discriminant is
\[
 \tfrac{49}{4}r_0^2-4(28m-6)=35m-25<0 .
\]
Every such real solution has infinitely many simple zeros, so a bounded interval already contains more than \(n\) sign changes. Uniform convergence contradicts (1). This proves the uniform middle length bound.

## 3. Smooth closure and the mode

Consider any sequence in the theorem. Pass to a subsequence on which \(K\), the two sets of endpoint values \((F,B)\) and the middle length converge. The middle length is bounded below by a positive constant because \(r\) changes by \(2N\) with bounded derivative. In the first-axis normalization \(Q'_-=1\), the left germ converges analytically on a common smaller neighborhood. In particular \(q=\sqrt Q\) at the first crossing stays bounded above and away from zero. In the middle \(q_s=rq/2\), with bounded coefficient and bounded length, keeps these bounds. The equations for the state, \(q\) and \(x_s=q\) give smooth convergence on the middle by ordinary continuous dependence, extending slightly past each crossing if needed.

The inward slope at the second end is the ratio of \(q\) at the second crossing to the value there from the unit-slope right germ. This ratio has a finite, strictly positive limit. Both germs therefore converge in their volume coordinates, including at the axes, by the analytic inversion in [MATCHING.md](MATCHING.md). The total volume-coordinate length has a finite positive limit. After affine normalization to \([-1,1]\), this proves smooth convergence up to both endpoints and keeps \(G,P,Q/(1-x^2)\) strictly positive. The limit solves the original equations, so the strict bounds \(G<1,\ K<32/729\) follow again from the maximum and mean estimates.

For the modes, first divide each by its sup norm. The two endpoint integral estimates in [BIFURCATION.md, section 2](BIFURCATION.md) give a uniform \(C^1\) bound, because the centered mean vanishes by (1). A uniformly converging subsequence has a norm-one limit solving the same integrated equation. The endpoint formulas for the derivative then give convergence in \(C^1\) and, iteratively, in every \(C^j\). The limit is nonzero at both endpoints by uniqueness, so normalization back to \(w(-1)=1\) is continuous. All interior zeros are simple, and the \(C^1\) convergence preserves their count. This proves the compactness theorem.

## 4. Fixed-\(K\) slices

**At each fixed \(K>0\) no matching function vanishes on a nonempty open set of axis parameters.** We can assume \(K<32/729\). The equation \(W_-=0\) is precisely
\[
 p=p_{\rm a}(g,K)=
 \frac{g+\sqrt{g^2+K/[g(1-g)]}}{2},
 \qquad 0<g<1 .
\]
This follows from the initial jet in [MATCHING.md](MATCHING.md). On complete solutions this is the affine locus by endpoint uniqueness and the original equation. Its complement in \(0<g<1,\ p>0\) consists of two connected open regions, each unbounded in \((\log g,\log p)\).

In either region, consider the subset of points possessing a neighborhood of complete solutions of one fixed count \(n\). This subset is open by definition. It is also relatively closed. Indeed, a converging sequence in it has a smoothly converging subsequence by the theorem. The limit is complete, off the affine graph, and has count \(n\). Take a sufficiently large common \(N\) and a right germ box containing the limiting endpoint data in its interior. The corresponding matching function is analytic on a connected neighborhood of the limit. The converging sequence eventually passes this same test.

To see that whole open pieces of solutions satisfy this particular test, take \(N\) large enough for the uniform axis bounds (5) at this \(K\), using one larger box containing all possible endpoint values strictly inside. All complete solutions then pass that test, and its zeros on the neighborhood are sufficient by [MATCHING.md, section 3](MATCHING.md). The analytic identity theorem forces the test to vanish throughout the neighborhood. The reconstructed solutions there depend continuously in \(C^3\) on the input by analytic matching of the two germs. Their count is locally constant by mode continuity and simple zeros, so the limit belongs to the subset.

The subset would therefore be the whole region if nonempty, contradicting (5). Any open set of complete solutions would contain an open piece off the graph with locally constant count, by the same analytic reconstruction. This proves the assertion. In particular the scalar test cuts out a proper analytic zero set locally, even when \(K\) is held fixed.

**Finiteness for each fixed pair \((K,n)\).** There are only finitely many connected components of the non-affine solutions with these labels in the oriented parameter plane. Locally they consist of real analytic arcs and possibly isolated points. Here arcs may meet at singular points.

For clarity, at a point of the compact set in the theorem with this \(K\), choose the uniform matching chart above. Its analytic function is a nonzero germ. Choose linear coordinates \((u,v)\) centered there so its restriction to \(u=0\) has finite vanishing order, and the affine graph, if present, is transverse to \(u=0\). By Weierstrass preparation the local zero set comes from a monic polynomial in \(v\) with analytic coefficients in \(u\) and all roots at zero when \(u=0\). On each sufficiently small punctured half-interval in \(u\) its distinct real roots give finitely many analytic graphs. Indeed the square-free part over the field of meromorphic germs has nonzero discriminant, with no poles or discriminant zeros on a sufficiently small punctured interval. Its real roots are simple and can be ordered there. All tend to zero as \(u\to0\) by the original monic polynomial.

The affine graph is either contained locally in this zero set or meets it only at the center, by restriction of the analytic function to that graph. It therefore removes at most one of the graphs on each half-interval. On every remaining graph the count is locally constant and hence constant. This gives a finite local decomposition of the non-affine stratum, also near its possible affine limits. A finite subcover of the compact set proves the claim. Neither compactness nor this finiteness assertion counts the components or forces them all to meet the affine locus.

## 5. Global paths at fixed angular constant

Write \(m_n=(6+n(n+7))/(28+3n(n+7))\) and
\[
 K_{\rm hom}(m)=8m^3(1-m)^2(1-2m),\qquad K_n=K_{\rm hom}(m_n).
\]

**Continuation theorem.** For each \(n\ge0\) and \(0<K<K_n\), exactly two oriented affine resonances of order \(n\) have this \(K\). They are exchanged by reflecting the interval. On **each** of the two sides of the affine graph in the \((g,p)\) plane there is a continuous path between these points whose entire interior consists of non-affine solutions at that same \(K\), with exactly \(n\) zeros of \(G'''\). We allow piecewise analytic paths with singular vertices. This conclusion leaves open the presence of further components.

**Location and transversality.** Use \(t,b_n(t)\) from [BIFURCATION.md](BIFURCATION.md) and set \(m=(1-b_n(t))/3,\ a=t b_n(t)\) in the affine profile \(G=m+ax\). The affine formula in [GEOMETRY.md](GEOMETRY.md) yields
\[
 K_{\rm res}(t)=K_{\rm hom}(m)
 \left(1-\frac{a^2}{m^2}\right)
 \left(1-\frac{a^2}{(1-m)^2}\right).
\]
This is even in \(t\). On \(0<t<t_n\), the spectral comparison shows \(b_n\) is nondecreasing. It is analytic there by the analytic implicit function theorem at each admissible resonance, applied at zero amplitude. Thus \(b_n'\ge0\). Both positive ratios
\[
 a/m=\frac{3t b_n}{1-b_n},\qquad a/(1-m)=\frac{3t b_n}{2+b_n}
\]
have strictly positive derivative. Since \(K_{\rm hom}\) increases on \(0<m<1/3\) and \(m\) is nonincreasing, the product has strictly negative derivative. It decreases from \(K_n\) at zero to zero at \(t_n\), where \(a/m\to1\). This gives precisely the two points claimed.

Near either point the additional analytic family has coordinates \((t,\epsilon)\) with \(\epsilon=W(-1)\) in the normalized interval. The derivative of \(K\) in \(t\) is nonzero at \(\epsilon=0\). Thus fixing \(K\) cuts out exactly one local arc on this family, parametrized by \(\epsilon\). On the parameter plane the inward unit-slope value is
\[
 W_-=-\frac{10}{3}\left(\frac{K}{2gp}-2(1-g)(p-g)\right).
\]
This is a defining function for the affine graph, with strictly positive \(p\)-derivative. The change of volume coordinate multiplies \(\epsilon\) by a smooth positive factor, so the arc crosses this graph transversely. The local completeness result applies in the parameter plane as well. Indeed nearby complete solutions in the uniform matching chart converge smoothly to the solution at its center, by analytic dependence of the germs and the flow. In particular each side acquires exactly one half-arc at each of the two resonances.

**Pairing the endpoints.** Take the non-affine set of count \(n\) on one side and adjoin the two resonant points. This set is compact by the theorem and the characterization of affine modes. Each resonant point is a vertex of valence one. Elsewhere the local analytic descriptions of section 4 have even valence. To see this, the number of distinct real roots of the square-free polynomial on either punctured half-interval has the parity of its degree, since nonreal roots occur in conjugate pairs. The degree is the same on the two sides of the point. All of these local half-arcs belong to the same stratum by continuous dependence and the persistence of the zero count off the affine graph. An isolated point has valence zero.

These local descriptions give a finite topological graph. In detail, each point has a neighborhood of finitely many disjoint open half-arcs joined at the center, with all other points in that neighborhood of valence two. There are only finitely many vertices of valence different from two by a finite subcover. Choose pairwise disjoint small open star neighborhoods of these vertices, cutting each incident arc once. The compact remainder is a one-dimensional manifold with boundary, possibly empty. It has finitely many components by compactness, each a circle or closed interval. Reattaching the finitely many stars gives the claimed graph, including any isolated vertices.

In every finite graph each connected component has an even number of odd-valence vertices, since the sum of its degrees is twice the number of edges. Hence the two resonant vertices lie in the same component. A simple path between them stays off the affine graph except at its endpoints. This proves the continuation theorem on both sides.

**Consequences.**

* Along either path the continuous difference \(G_+-G_-\) changes sign. Each side therefore contains a non-affine solution with equal endpoint values of \(G\).
* Reflection sends \(W(-1)\) to \(-W(1)\), so it preserves each side for odd \(n\) and exchanges the sides for even \(n\). For odd \(n\) each of the two compact graphs contains a reflection-fixed solution. Indeed if the involution were free, its quotient would be a finite graph locally covered by two copies, since each point would have a neighborhood disjoint from its reflected neighborhood. Valence would be preserved locally. The quotient would have just one odd-valence vertex, the image of the two resonances, which is impossible. A fixed point has an even profile \(G(x)=G(-x)\) by uniqueness from the first germ. For even \(n\) no non-affine profile of this count is even.
* The sequence \(K_n\) increases to \(32/729\). Consequently **every** \(0<K<32/729\) occurs on non-affine solutions of every sufficiently large count \(n\), including infinitely many reflection-symmetric examples. Different counts remain distinct under the isometry identifications in [GEOMETRY.md](GEOMETRY.md).

### A cycle above the first odd threshold

For \(K>K_1\) sufficiently close to \(K_1\), there is a cycle of non-affine solutions of count one in the oriented parameter plane. It misses the affine graph at that fixed \(K\), even though the local family used to obtain it meets the affine solutions when \(K\) varies.

To see the direction of the deformation, take \(n=1,\ t=0\) on the additional family. Put \(A=1-x^2,\ q=5/26\), and expand
\[
 G=7/26+\epsilon g_1+O(\epsilon^2),\qquad
 Q=qA+\epsilon Q_1+O(\epsilon^2),\qquad
 W=-\epsilon x+\epsilon^2 u+O(\epsilon^3).
\]
The original equations give \(g_1'''=-7x/26,\ g_1'(0)=0,\ g_1''(0)=q/10\). Thus
\[
 g_1=\delta+(6x^2-7x^4)/624,\qquad Q_1''=6g_1,\qquad Q_1(\pm1)=0.
\]
The order-\(\epsilon^2\) equation for \(W\) is
\[
 q(Au''-8xu'+8u)=4Q_1'+28xg_1
    =52\delta x+\tfrac9{26}x^3-\tfrac{287}{780}x^5 .
\]
Testing with \(x A^3\) kills the left side by self-adjointness and the mode \(x\). Writing \(I_j=\int_{-1}^1x^j A^3\,dx\), the ratios \(I_4/I_2=3/11,\ I_6/I_2=15/143\) fix \(\delta=-415/386672\). The [second-order check](check_modes.py) verifies coefficients satisfying the original equations through this order.

It follows that \(\langle g_1\rangle=\delta+1/1040=-27/241670\). The nonnegative gap \(K_{\rm hom}(\langle G\rangle)-K\) vanishes at the seed, so its first derivative there is zero. Consequently
\[
 K_\epsilon(0,0)=K_{\rm hom}'(7/26)\langle g_1\rangle
    =-628425/35892151724<0 .
\]
The implicit function theorem now supplies a nontrivial arc at each such \(K>K_1\) by solving for \(\epsilon\) as \(t\) varies. No affine mode of count one exists at this \(K\). By compactness and the graph argument above, the whole count-one set is a finite graph with every vertex of even valence. Any such graph containing an edge contains a cycle.
