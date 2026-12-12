# Continuation from every admissible resonance

Fix \(n\ge0\), \(|t|<t_n\), and either sign \(\sigma=\pm1\). Use the normalization of [BIFURCATION.md](BIFURCATION.md) and let \(K_*\) be the angular constant of the corresponding affine seed.

**For every \(0<\kappa<K_*\), there is a compact connected set of regular solutions joining the seed to a non-affine solution with \(K=\kappa\).** The set satisfies
\[
 G'(0)=t(1-3G(0)),\qquad \epsilon=(G'''/G)(-1)=\sigma a,\quad a\ge0 .
\]
The seed is its only point with \(a=0\). Everywhere else \(G'''\) has exactly \(n\) simple interior zeros. Consequently the connected component containing the local branch on this side has \(\inf K=0\). The [strip argument](BRANCH_TOPOLOGY.md#a-path-to-zero-from-every-admissible-resonance) upgrades this connected-set statement to a continuous path tending to \(K=0\) with the same constraint and sign. Its monotonicity and the possibility of additional components remain open.

## The degree argument

Use the three residuals in [equation (4)](BIFURCATION.md) with \(t,\sigma\) fixed. Write them as \(y-\mathcal A(a,y)\) on
\[
 y=(G,b,w)\in Y=C^3([-1,1])\times\mathbb R\times C^1([-1,1]).
\]
Allow all real \(b\). On the solution set \(b=1-3G(0)\), so the displayed slope constraint still makes sense at \(b=0\). The second component of \(\mathcal A\) is \(b-\alpha\).

Use the relatively open domain in \([0,\infty)\times Y\) given by
\[
 G>0,\quad Q/(1-x^2)>0,\quad P>0,\quad K>0,
\]
and by requiring \(w\) nonzero at the endpoints with exactly \(n\) zeros in the interior, all simple. Use the continuous extension of the quotient, the Dirichlet definition of \(Q\), and the formula for \(P\) in [SOLUTION.md](SOLUTION.md). Off the solution set define
\[
 K=\left[GPQ'P'-2G^2P^2+P^3\right]_{x=-1}.
\]
This only needs \(P\in C^1\), and agrees with the conserved quantity on solutions. The zero count is open in \(C^1\) by simplicity and compactness.

On bounded subsets with \(Q/(1-x^2)\) uniformly bounded below by a positive constant, the endpoint formulas bound \(T\) in \(C^1\). The two function components of \(\mathcal A\) are then bounded in \(C^4,C^2\), respectively. Thus \(\mathcal A\) is compact there by the compact inclusions into \(C^3,C^1\). It is analytic locally by the same formulas. The derivative in \(y\) of the residual at the seed has trivial kernel by the calculation in [§3 of the bifurcation proof](BIFURCATION.md), which already works on continuous functions. It is identity minus compact also on \(Y\), hence invertible.

At \(a=0\) the only zero in this domain is the seed with normalized eigenfunction. Indeed \(G\) is then affine and the zero count fixes the eigenvalue. The count for the ordered spectrum holds for all admissible resonances by following the simple eigenfunctions from \(t=0\) as in the bifurcation proof. The local Leray–Schauder degree at this zero is \(+1\) or \(-1\) by the [regular zero formula in Mawhin, p. 197](https://www.tmna.ncu.pl/static/files/v14n2-01.pdf#page=3).

Let \(S\) consist of all zeros in the stated domain with \(K\ge\kappa\). It is compact by [the fixed-node compactness argument](COMPACTNESS.md). Indeed the parameter \(a\) is recovered from \(G'''/G\) at the left endpoint, \(b\) from \(G(0)\), and \(w\) has the normalization \(w(-1)=1\). The slope constraint and both inequalities \(a\ge0,\ K\ge\kappa\) pass to the limit. The only possible affine limit is the seed.

Suppose the seed component in \(S\) misses \(K=\kappa\). For each integer \(j>0\), take the points reachable from the seed by finite chains in \(S\) with steps shorter than \(1/j\). These nested sets are open and closed in \(S\). Their intersection is the seed component. Indeed it contains that component and is connected, since any separation of the intersection into two compact pieces would put all sufficiently large \(j\) sets inside two neighborhoods a positive distance apart, contradicting the chain property. By compactness one of the sets, say \(S_0\), therefore misses \(K=\kappa\).

A sufficiently small open neighborhood \(\Omega\) of \(S_0\), relative to the half-space, has bounded closure in the regular domain with \(K>\kappa\), avoids \(S\setminus S_0\) even on its closure, and has a uniform positive lower bound for \(Q/(1-x^2)\). These choices are possible by compactness. Thus \(\mathcal A\) is compact on the closure and the relative boundary contains no zeros.

Take \(A>\sup_\Omega a\). By homotopy invariance on varying open slices, the degree of \(I-\mathcal A(a,\cdot)\) on \(\Omega_a\) is constant for \(0\le a\le A\), by [Mawhin, Theorem 2.1(iii)](https://www.tmna.ncu.pl/static/files/v14n2-01.pdf#page=4). The initial degree is the nonzero local degree and the final slice is empty, a contradiction. This proves the assertion for each sign separately.

## What must degenerate as \(K\) tends to zero

A further conclusion, independent of the use of degree, is that for any sequence of regular non-affine solutions with fixed \(n\) and \(K_j\to0\),
\[
 \min\{G_j(-1),G_j(1)\}\longrightarrow0 .
\]
In particular \(\min_{[-1,1]}G_j\to0\). Suppose instead that both axis values stay above \(\delta>0\) on a subsequence. By [MATCHING.md](MATCHING.md), \(G_j<1\). Since \(Q_j''=6G_j-2\) and the endpoints are fixed, take a further subsequence with \(Q_j\to Q\ge0\) in \(C^1\).

**The limit cannot vanish identically.** Otherwise \(G_j\to1/3\) in distributions. Each \(G_j''\) has at most \(n+1\) zeros by Rolle's theorem. Passing to a subsequence and avoiding their finitely many limiting locations gives a fixed open interval where the \(G_j\) are all convex or all concave. Boundedness implies local equicontinuity there by the secant slope bounds. Thus \(G_j\to1/3\) locally uniformly and \(Q_j''\to0\) there. Also \((Q_j')^2/Q_j\to0\) uniformly on any smaller closed subinterval. In fact Taylor expansion a distance \(h\) opposite the derivative gives
\[
 |Q_j'|\le Q_j/h+h\|Q_j''\|_\infty/2 .
\]
Use the norms on a slightly larger interval and put
\(\eta_j=\sqrt{\|Q_j\|_\infty}+\|Q_j''\|_\infty\to0\).
Taking \(h=\sqrt{Q_j(x)/\eta_j}\le\|Q_j\|_\infty^{1/4}\) gives
\(|Q_j'|/\sqrt{Q_j}\le3\sqrt{\eta_j}/2\).

The Liouville transformation of [§4](BIFURCATION.md) applies with \(B=Q_j\) and energy \(10/3\), since \(6-28G_j=-10/3-(14/3)Q_j''\). Its potential tends uniformly to zero on this subinterval, whose length in \(ds=dx/\sqrt{Q_j}\) tends to infinity. Sturm comparison with a constant positive frequency forces arbitrarily many zeros of \(Q_j^{7/4}G_j'''/G_j\), contrary to the fixed count.

**A positive component is impossible too.** Let \(I=(l,h)\) be a component of \(Q>0\). Both endpoints have \(Q=0\). On every compact subinterval of \(I\) the variable \(r_j=Q_j'/\sqrt{Q_j}\) is bounded. In the notation of [MATCHING.md](MATCHING.md) the energy equation reads
\[
 (2f_j+b_j-2r_j)^2/4+3b_j^2/4+L_j+J_j=r_j^2-6G_j+4 ,
\]
where here \(b_j=(\log P_j)_s\). All terms on the left are nonnegative. The flow equations give smooth subsequential convergence locally on \(I\) for \(G_j,P_j,Q_j,f_j,b_j,L_j,J_j\). Indeed \(P_j=G_j L_j\), \((G_j)_s=f_j G_j\), \((L_j)_s=(b_j-f_j)L_j\), \((J_j)_s=-(f_j+2b_j)J_j\), and \(d/dx=Q_j^{-1/2}d/ds\). These equations have bounded smooth right sides on each such compact subinterval, even when \(G_j\) or \(P_j\) tends to zero. Each of \(G,P\) is identically zero or everywhere positive on \(I\) by \(G_s=fG,\ P_s=bP\).

Every simple end of \(I\) is an original axis since \(Q\ge0\) is differentiable. Near such an end use inward displacement \(y\). For large \(j\), \(Q_j\ge c_0 y\) there with \(c_0>0\) independent of \(j\), by \(C^1\) convergence. Integrating the first log equation gives \(Q_j(\log G_j)_y\ge-2y\). Thus \(G_j\ge\delta\exp(-2y/c_0)\) near this end. If \(G\equiv0\), then \(Q''=-2\) on \(I\), so both ends are simple, contradicting this bound. Hence \(G>0\) on \(I\).

Write \(u=(\log G)'\). The limit \(L=P/G\) is integrable on \(I\) by Fatou and the uniform bound for \(\int L_j\). Thus \((Qu)'=2G-2+L\) gives finite endpoint limits of \(Qu\). At a simple end the limit vanishes because \(\log G\) is bounded and \(1/Q\) nonintegrable. At a degenerate end the energy bound above gives \(|Qu|=\sqrt Q\,|f|\le |Q'|+2\sqrt{(Q')^2+4Q}\to0\). If \(P\equiv0\), integration yields \(G\equiv1\) because \(G\le1\). Then \(Q''=4\), incompatible with positivity between two zeros.

If \(P>0\), then \(J=0\) on \(I\). With \(v=(\log P)'\), the equation \((Qv)'=2G-L\) gives finite limits \(\sigma_l,\sigma_h\) of \(Qv\). At each end \(i\), there is a sequence tending to it with \(QL\to0\) by integrability of \(L\) and nonintegrability of \(1/Q\). Multiplying the identity \(e=0\) of [MATCHING.md](MATCHING.md) by \(Q\) and taking that sequence gives \(\sigma_i(Q'_i-\sigma_i)=0\). Hence
\[
 Q'_h-Q'_l\ \le\ \sigma_h-\sigma_l
 =\int_I(4G-2)\,dx
 <\int_I(6G-2)\,dx=Q'_h-Q'_l .
\]
Here \(Q'_l\ge0\), \(Q'_h\le0\), and the equality for \(\sigma_h-\sigma_l\) uses \(\int_I(2G-2+L)=0\). This contradiction finishes the proof.
