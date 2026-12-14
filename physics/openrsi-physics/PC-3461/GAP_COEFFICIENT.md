# Leading coefficient of the gap on the possible high-order components

Use the band and the symbols \(m,\gamma,\omega,N,\delta,G_0\)
of [the small-gap count](SMALL_ANGULAR_GAP.md). Work in a fixed
extreme, \(Nd(K)-\log(k_R/k_L)\) bounded, orienting the smaller
axis to the left. Put
\[
           \kappa=k_L,\qquad w=\kappa^3|W(0)| .
\]
At high order every possible detached profile occurs in such
an extreme after possible reflection, by
[the uniform separation theorem](INTERIOR_SEPARATION.md).
Here is a necessary relation with a specified leading coefficient:
\[
 \boxed{\displaystyle
        1-\frac{K}{K_0}
         =\frac{15}{m^2}\int_0^1(G-G_0)^2\,dx
                              +O(\kappa w^2).}                    \tag{1}
\]
In particular the ratio of the left side to the squared deviation
is \(15/m^2+O(1/N)\) uniformly up to the resonances on the
non-affine sides. Both quantities vanish on the resonances.
The estimate applies to the attached profiles in the same region.

There is a second formula using just a single local evaluation
on the long middle interval. Use the coordinate \(s\) of
[the transport proof](ANGULAR_GAP.md#2-the-estimate-on-a-long-segment)
with origin at the first cut and interval length \(T\). Set
\[
 \begin{gathered}
 q=\sqrt Q,\qquad x_s=q,\qquad
 \Gamma=(q^2G_{xx}/G,\ q^3 W)^{\mathsf T},\qquad
 M=\begin{pmatrix}2\gamma&1\\ -10m&-3\gamma\end{pmatrix},\\
 D=(1,0)(M^2-\gamma M)^{-1},\qquad
 C=\begin{pmatrix}D\\ (DM+\gamma D/2)/\omega\end{pmatrix},\qquad
 \mathcal I_n=\left.\frac{q}{\kappa}|C\Gamma|^2\right|_{s=T/2}.
 \end{gathered}
\]
Then \(\mathcal I_n\asymp w^2\) and
\[
 \boxed{\displaystyle
       1-\frac{K}{K_0}
              =\frac{15\pi}{2\omega}\,N\kappa\,\mathcal I_n
                            +O(\kappa w^2).}                       \tag{2}
\]
In (2) the midpoint can be replaced by any cut whose distances to
both ends exceed a fixed positive fraction of \(T\). In particular
the relative precision is \(O(1/N)\) for non-affine profiles
regardless of how small the initial mode is.

## 1. The quadratic term

Let \(y=x+\kappa,\ b=w\sqrt\kappa\).
Write \(\Delta\) for difference from the comparison profile at
the same \(x\) unless indicated. The
[pointwise estimates](ANGULAR_GAP.md#3-matching-the-upper-bound)
give
\[
  |\Delta G|+|\Delta P|+y|\Delta G_x|+y^2|G_{xx}|
                                      \lesssim b y^{-1/2}.
\]
In fact \(y^3|G_{xxx}|+y|\Delta P_x|\) satisfies the same bound.
For the first term use \(G_{xxx}=G\Gamma_2/q^3\) in the middle,
where \(q\asymp y\), and the regular unit-slope mode bounds on
the two end pieces. For the second differentiate
\(P=2G-2G^2+Q_xG_x+QG_{xx}-QG_x^2/G\), using the same bounds
on \(Q,Q_x\) and their differences as in the cited proof.

Put \(U=\log(G^2P),\ h=-\frac12\log P,\ H=\log(G/G_0)\).
The preceding bounds give
\(|\Delta U_x|+|\Delta h_x|\lesssim b y^{-3/2}\).
A better estimate for the value of \(\Delta U\) follows from
\(U_{xx}=-U_x^2/4-3h_x^2\). The comparison derivatives are bounded,
so
\[
 |\Delta U_{xx}|\lesssim b y^{-3/2}+b^2 y^{-3},
 \qquad |\Delta U|\lesssim b+b^2/y .
\]
The second bound uses two integrations from \(x=1\).
Consequently
\[
 \int\big(|H|^3+|H|\,|\Delta U|+|\Delta U|^2\big)\,dx=O(b^2) .    \tag{3}
\]
Indeed \(b/\sqrt\kappa=w=O(1)\), so the cubic error costs at
most \(O(b^3/\sqrt\kappa)\).

In the common coordinate \(v=\int_0^x L\), use \(f=6G/L,\ j=K/P^3\).
Write \(X=(f-f_0)/f_0,\ Y=(j-j_0)/j_0\) at **equal \(v\)**.
By [the quadratic comparison](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap)
and the \(L^1\) bounds above, \(|K-K_0|=O(b)\) and changing
reference variable from equal \(x\) to equal \(v\) costs \(O(b)\)
uniformly. The latter follows from \(\int|L-L_0|\,dx=O(b)\)
and the bounded reference derivatives. At fixed \(x\) the exact
log differences for \(f,j\) are \(4H-\Delta U\) and
\(\log(K/K_0)+6H-3\Delta U\). Thus
\[
    X=4H+O(b+b^2/y),\qquad Y=6H+O(b+b^2/y).
\]
The Taylor expansion of \(\ell(f,j)=(f^3j/216)^{1/6}\)
relative to \(\ell_0\) has quadratic term
\[
 \tfrac12\big[(X/2+Y/6)^2-X^2/2-Y^2/6\big].
\]
At \(X=4H,\ Y=6H\) this is \(-5H^2/2\). Integrating the errors
costs \(O(b^2)\) by (3) and the same power bounds. This includes
the cubic remainder, since \(X,Y=O(b/\sqrt y)\) and all densities
stay in a common compact positive rectangle. In the quadratic
term one can replace \(\ell_0\,dv/K_0^{1/6}\) by \(dx\), since
the ratio is \(L(x)/L_0(x_0(v))=1+O(b/\sqrt y)\).
The integrated **linear** term is \(O(b^2)\) by the exact
bilinear cancellation of the quadratic comparison, using the
\(O(b)\) bounds on the \(L^1(dv)\) norms of \(X,Y\). Hence
\[
 (K/K_0)^{1/6}=1-\tfrac52\int H^2\,dx+O(b^2).
\]
The square of \(\int H^2\) is \(O(b^2)\) by \(\int|H|=O(b)\)
and boundedness of \(H\). Taking the sixth power therefore gives
\(\delta=15\int H^2\,dx+O(b^2)\). We can replace \(H^2\) by
\((\Delta G/G_0)^2\) at the same error by (3).

Finally \(G_0(0)=m+O(\kappa+N\kappa w^2)\). To see this, \(k_R\)
is bounded below and
\[
 K_0=K_{\rm hom}((1+k_R)/3)+O(\kappa)
\]
by the slope formula at \(k_L=0\), where
\(K_{\rm hom}(z)=8z^3(1-z)^2(1-2z)\). At the limiting upper
roots on the compact band its derivative is strictly negative.
Use \(\delta=O(N\kappa w^2)\) from the earlier gap bound,
\(G_0(0)=(1+k_R-2\kappa)/3\), and \(K_{\rm hom}(m)=K\).
Now \(|G_0-m|\lesssim x+N\kappa\), and
\(\int (x+N\kappa)(\Delta G)^2\,dx=O(b^2)\) since
\(N^2\kappa\) is bounded. This proves (1).

## 2. Local evaluation of the coefficient

In the long middle use \(r=Q_x/q,\ v=(\log G)_s\). The
[passage estimates](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
and the regular coordinates about the upper equilibrium give
\[
 |r-2\gamma|+|v|+|G-m|\lesssim
                 E(s)=e^{-\gamma s/2}+e^{-\gamma(T-s)} .
\]
In particular \(\int_0^T E(s)\,ds=O(1)\) and
\(\int_0^T \min(s,T-s) E(s)\,ds=O(1)\).
Write \(B=\sqrt{q/\kappa}\,\Gamma\).
By [mode transfer](ANGULAR_GAP.md#2-the-estimate-on-a-long-segment),
\(|B|\asymp w\) and
\[
       B_s=(M+\gamma\,{\rm Id}/2)B+O(w E).
\]
The row \(D\) is well defined since \(M\) has nonreal eigenvalues
\(-\gamma/2\pm i\omega\). The rows of \(C\) are independent
for the same reason. Both \(C\) and its inverse have uniformly
bounded norm. The characteristic equation yields
\[
    C(M+\gamma\,{\rm Id}/2)
             =\omega\begin{pmatrix}0&1\\-1&0\end{pmatrix}C .
\]
Thus \(CB\) differs from the free rotation of its midpoint value
by \(O(w)\) in \(L^1(ds)\) as well as in the sup norm. Indeed,
integrate the perturbation either way from the midpoint. Integrating
its bound again over both halves costs the weighted integral of
\(E\) above. The same argument at any permitted cut has a uniform
bound depending on its fractional distance from the two ends.
Integrating the squared first coordinate of this rotation gives
\[
              \int_0^T(DB)^2\,ds=T\mathcal I_n/2+O(w^2).         \tag{4}
\]

To connect (4) with the original warp factor put \(g=(G-G_0)/m\),
\(Y=\sqrt{q/\kappa}\,(g,g_s)^{\mathsf T}\).
Both entries are \(O(w)\) by the pointwise estimates of §1.
The identity \(g_{ss}=r g_s/2+(G/m)\Gamma_1\) gives
\[
 Y_s=\begin{pmatrix}\gamma/2&1\\0&3\gamma/2\end{pmatrix}Y
                          +\binom{0}{B_1}+O(w E).
\]
The vector with rows \(DB,DMB\) satisfies the same equation
up to \(O(w E)\), precisely because \(D(M^2-\gamma M)=(1,0)\).
The difference is \(O(w)\) at the right cut and the constant
matrix has positive eigenvalues bounded away from zero.
Backwards variation of constants gives an \(O(w)\) bound on
the \(L^1(ds)\) norm of the difference. Therefore the squared
first coordinates have integrals differing by \(O(w^2)\).

On the two outer pieces \(\int g^2\,dx=O(\kappa w^2)\) by
the pointwise bounds and the end lengths. In the middle
\(g^2\,dx=\kappa Y_1^2\,ds\). With (4) this yields
\[
               \int_0^1 g^2\,dx
                    =\kappa T\mathcal I_n/2+O(\kappa w^2).
\]
Since \(T=N\pi/\omega+O(1)\), (1) now proves (2).

## 3. Interpretation on the limiting stable section

Along a sequence with converging band and left unit-slope data,
\(\mathcal I_n\) tends to the
[half-line amplitude](ADS_VARIATION.md#a-half-line-formula)
\(I=q_\infty\rho^2\) at the limiting stable shot, with \(I=0\)
at the constant shot. To check this, first take a fixed late
proper-distance cut \(S\) from the left. Between it and the
midpoint the squared norm of \(CB\) changes by at most
\(C_1 w^2(e^{-\gamma S/2}+e^{-\gamma T/2})\), enlarging the
constant for the bounded initial segment. At fixed \(S\) pass
to the limit with the unit left slope, then let \(S\to\infty\).
On that half-line \((G-m)/m\) has leading term
\(\rho e^{-\gamma S/2}\cos(\omega S+\varphi)\), since
\(U-U_+=O(e^{-\gamma S})\). The same expansion can be differentiated
in proper distance by the smooth autonomous equations.
The defining relation of \(D\) recovers the leading sinusoid from
\(\Gamma\), since its first entry is
\((\partial_S^2-\gamma\partial_S)((G-m)/m)+O(e^{-\gamma S})\).
The second row of \(C\) recovers the corresponding negative sine.
Multiplication by \(q\sim q_\infty e^{\gamma S}\) in the squared
norm gives the stated limit.

Consequently the normalized gap in the count theorem converges
along those sequences to
\[
     \frac{\delta}{N\varepsilon}
       \ \longrightarrow\
       \frac{15\pi\gamma^2}{2\omega}\, I e^{-R},
\]
where \(R\) is the limiting offset in
\(\log(k_R/k_L)=Nd(K)+R+o(1)\). Indeed \(k_R\to\gamma^2\)
by §1. The limit is strictly positive at every nonconstant
limiting shot. The result identifies a scale and a coefficient
for a possible additional component. It does not establish
that one exists.

The [algebra checks](verify_small_angular_gap.py) address the
Taylor coefficients, transport and equilibrium identities. The
estimates are written proofs outside Lean.
