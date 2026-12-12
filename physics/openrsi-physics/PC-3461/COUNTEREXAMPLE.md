# A concrete counterexample on the closed interval

**Formal verification.** [The Lean proof](lean/README.md) verifies the example at \(\epsilon=10^{-4}\) using the same iteration. [Its direct difference estimates](EXISTENCE.md) give a contraction factor of \(0.96\). The sharper factor of \(1/3\) and the extension to a range of amplitudes below are separate paper arguments.

This gives a direct way to check the main conclusion of [PC-3461](SOLUTION.md) without any spectral theory or implicit function theorem. Use \(\Lambda=-1,\ c=1\) and **take \(\epsilon=1/10000\)**. A convergent iteration defines an exact smooth solution of the two original equations with
\[
 \boxed{\quad G'''>10^{-5}\ \text{everywhere},\qquad
          0.32<P<0.35,\qquad K>0.02 .\quad}
\]
All decimals in the estimates denote rational numbers. [check_bounds.py](check_bounds.py) verifies their arithmetic using only the Python standard library. The same proof works for \(0<|\epsilon|\le 10^{-4}\), with the third derivative having the sign of \(\epsilon\) and \(|G'''|>0.1|\epsilon|\).

## 1. The iteration

Let \(I=[-1,1]\), \(A=1-x^2\), \(e=10^{-4}\). In \(C(I)^2\) use the maximum of the two sup norms and the closed set
\[
 \|g\|_\infty\le1,\qquad \|w-1\|_\infty\le1/2 .
\]
Start at \((g,w)=(0,1)\). At each iteration put
\[
 G=3/14+\epsilon g,\qquad Q''=-2+6G,\qquad Q(\pm1)=0 .
\]
For clarity the Dirichlet solve is just
\[
 Q(x)=\frac5{14}A-6\epsilon\int_{-1}^1
 \frac{(1+\min(x,y))(1-\max(x,y))}{2}\,g(y)\,dy.
\]
Write \(\langle f\rangle_\rho=\int_I\rho f/\int_I\rho\). Define
\[
 R=-28\epsilon gw,\qquad \alpha=\langle R\rangle_{Q^3},\qquad
 T(x)=Q(x)^{-4}\int_{-1}^x Q(y)^3[R(y)-\alpha]\,dy .
\]
Use the continuous endpoint values justified below. Now set
\[
 C=-[Q(0)T(0)+3Q'(0)]/10,\qquad
 \beta(x)=\tfrac12 Cx^2+\tfrac12\int_0^x(x-y)^2G(y)w(y)\,dy ,
\]
\[
 \boxed{\quad g_{\rm new}=\beta-\langle\beta\rangle_{Q^3 w},
 \qquad w_{\rm new}(x)=1+\int_0^x T(y)\,dy .\quad}\tag{1}
\]

The subtraction in the first update enforces \(\int Q^3gw=0\) **at a fixed point**, exactly the compatibility condition \(\alpha=0\). During the iteration the subtraction of \(\alpha\) in \(T\) keeps the operator regular at both ends.

## 2. Contraction with explicit constants

All variations below have input norm at most one. The Dirichlet kernel integrates to \(A/2\), and the integral of the absolute value of its \(x\) derivative is \((1+x^2)/2\le1\). Thus
\[
 |Q-\tfrac5{14}A|,\ |\delta Q|\le3e A,\qquad
 |Q'+\tfrac57 x|,\ |\delta Q'|\le6e .
\]
In particular \(0.21<G<0.22,\ 1/3<Q/A<0.4,\ |Q'|<0.72\). Write \(b=Q/(1+x)\) on the left half and \(b=Q/(1-x)\) on the right. On each half \(1/3<b<3/4\) and \(|\delta b|\le6e\).

On the left take \(y_s=-1+s(1+x)\), on the right \(y_s=1-s(1-x)\). Substitution, using the vanishing total centered integral on the right, gives
\[
 T(x)=\pm\int_0^1s^3\frac{b(y_s)^3}{b(x)^4}[R(y_s)-\alpha]\,ds ,
\]
with plus on the left. This is continuous at both ends and both formulas agree at zero. All variations are bounded in the sup norm since multiplication, integration, and inversion away from zero have this property.

A weighted mean has variation
\[
 \delta\langle f\rangle_\rho
 =\langle\delta f\rangle_\rho+
 \langle(f-\langle f\rangle_\rho)\,\delta\rho/\rho\rangle_\rho .
\]
The density ratios here are bounded in the interior even when \(\rho\) vanishes at the ends. Since \(\|R\|\le42e,\ \|\delta R\|\le70e,\ |\delta Q^3/Q^3|\le27e\), we obtain \(|\delta\alpha|<71e\). Norms without subscripts are uniform norms. The integral of the absolute kernel in \(T\) is bounded by \(M=3^4(3/4)^3/4\), and its relative variation by \(7\cdot18e\). Hence
\[
 \|T\|\le M(84e)<720e,\qquad
 \|\delta T\|\le M[141e+84e\cdot126e]<1400e .
\]
Here \(C\) uses no factor \(w(0)\), because the second update already fixes \(w(0)=1\) at a fixed point. In particular
\[
 |C|\le(0.4\cdot720e+18e)/10<0.0031,\qquad
 |\delta C|\le(3e\cdot720e+0.4\cdot1400e+18e)/10 .
\]
Using \(\int_0^{|x|}(|x|-y)^2\,dy\le1/3\) gives
\[
 \|\beta\|\le |C|/2+0.22\cdot1.5/6<0.06,\qquad
 \|\delta\beta\|\le|\delta C|/2+(1.5e+0.22)/6<0.041 .
\]
Thus \(\|g_{\rm new}\|<0.12\) and \(\|w_{\rm new}-1\|<0.072\). For the mean of \(\beta\) the relative density variation is at most \(27e+2\), so
\[
 \|\delta g_{\rm new}\| < 2(0.041)+2(0.06)(27e+2)<1/3,
 \qquad \|\delta w_{\rm new}\|<0.14 .
\]
Integrate these differential bounds on line segments in the convex set. The map is a strict contraction into itself. The iterates have a unique limit there, with error at most \(3^{-j}\) after \(j\) iterations from the specified start.

## 3. Recovering the original equations

At the fixed point \(G'''=\epsilon Gw,\ G''(0)=\epsilon C,\ w'=T,\ w(0)=1\), and \(\alpha=0\). The half-interval formulas preserve each \(C^j\) class since division by a simple linear zero of \(Q\) loses at most one derivative and the Dirichlet solve gains two. Integration then improves regularity in (1) one stage at a time. This proves smoothness through both ends.

With \(W=G'''/G=\epsilon w\),
\[
 (Q^4W')'=(6-28G)Q^3W,\qquad
 (QW'+3Q'W+10G'')'=0 .
\]
The second identity follows from the first and \(Q''=-2+6G\). The constant is zero by the definition of \(C\) at \(x=0\). Therefore \((Q^3G'''/G)'=-10Q^2G''\) exactly. Since \(G>0.21\) and \(w\ge1/2\), at \(\epsilon=e\) one has \(G'''>10^{-5}\) on the entire interval.

## 4. Positivity and the geometric conclusion

The iteration gives \(|G'|<0.17e,\ |G''|<0.34e\). In the reconstruction
\[
 P=2G(1-G)+Q'G'+Q\big(G''-(G')^2/G\big)
\]
these bounds give \(0.32<P<0.35\). At either end,
\[
 P'=2GG'+2Q'G''-Q'(G')^2/G,\qquad |P'|<0.6e .
\]
Evaluate the conserved angular quantity there to find
\[
 K=P\big[GQ'P'+P(P-2G^2)\big]
 >0.32\big[0.32(0.32-2\cdot0.22^2)-0.22\cdot0.72\cdot0.6e\big]>0.02 .
\]
Now (2) of [SOLUTION.md](SOLUTION.md), with the two primitive periods of [GEOMETRY.md](GEOMETRY.md), gives a smooth nonstatic Einstein throat with cross-section \(S^3\). Its nonzero twist recovers \(G\) up to scale, and the intrinsic one-form test there excludes a Kerr horizon pair on every open set. The spacetime argument in the geometry note also excludes local isometries that change the chosen horizon. Selecting any free cyclic subgroup of the period torus gives the corresponding lens quotient.
