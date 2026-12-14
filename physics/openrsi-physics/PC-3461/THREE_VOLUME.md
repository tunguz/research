# Order three · Confinement by the volume-coordinate mode equations

Use the ordered interval \([-1,1]\), \(\Lambda=-1,\ c=1\) and
\[
 b=5/59,\quad q=1-b,\quad m=q/3,\quad
 \alpha=2(1-m),\quad\beta=2(1-2m),\quad K_3=m^3\alpha^2\beta .
\]
Let \(\langle\cdot\rangle\) and unweighted norms in this note refer
to \(dx/2\) in the **volume coordinate**. Define
\[
 r=10^{-4},\quad E=(G/m-1)/b,\quad \sigma^2=\langle E\rangle+r .
\]
For **every** regular profile of order three, including affine resonances,
we prove
\[
 K\ge K_3\exp(-r b^2)\quad\Longrightarrow\quad
             \sigma\le.055,\qquad \|E\|_2\le.045 .                  \tag{1}
\]
These are exactly the two inputs of [the enlarged chart](THREE_ENLARGED.md).
The proof first uses the earlier Jacobi test with a shifted cutoff.
It then exploits a second identity for the degree-six mode. In the
original volume coordinate there is no change of density in this
identity. Its first nonlinear terms have favorable signs in both
parameters.

## 1. Shifted starting estimate

Write \(e=bE,\ f=\log(1+e),\ u=\log(G^2P/(m^3\alpha)),\
F=f/b,\ U=u/b,\ v=u-3f,\ \zeta=3f-2u,\ k=\log(K/K_3),\
j=\zeta+k,\ \varepsilon=b^2r\). For \(R(s)=\exp(s)-1-s\), set
\[
 S_0=3R(f)+2R(v)+R(\zeta),\qquad
 c_b=(5+4b)/((2+b)(1+2b)),\qquad E_*=3c_b.
\]
As in [the shifted mean estimates](FIVE_JACOBI.md#1-variables-and-preliminary-estimates),
\(T=\langle e\rangle=b(\sigma^2-r)\) satisfies
\(T/b\ge-r/E_*,\ |T|\le b\sigma^2,\ \langle e^j\rangle=1-4mT/\beta<1.01\).
The argument there gives
\[
 \begin{gathered}
 \langle S_0\rangle=E_*bT-(1-e^{-k})\langle e^j\rangle
       \le E_* b^2\sigma^2,\quad
 \langle |E-F|\rangle\le\langle e^2/(1+e)\rangle/b\le c_b b\sigma^2,\\
 \langle |E|\rangle\le1.6\sigma,\quad
 \|U\|_2\le7.3\sigma,\quad
 D_u=(Qu')'+2bu,\quad
 \langle|D_u|\rangle\le(6-4m/\alpha)bT+2\beta\varepsilon
                      \le5.13 b^2\sigma^2 .
 \end{gathered}                                                    \tag{2}
\]
Use \(A=1.55\) in the pointwise estimate there, so
\(\|E\|_2\le\sqrt{1.55 c_b}\sigma<1.85\sigma\).
Indeed the [matrix driver](five_jacobi.py) verifies the bound
\(e^u<\exp(5.1b)<1.55\) at \(K_3(1-10^{-6})\). The lower phase
bound is checked at this same smaller rational cutoff. The upper
bound \(h<1.06\) uses the shifted averaging estimate as at order five.

Apply [the order-three comparison](THREE_JACOBI.md) with the
following changes. The polynomial check gives \(60<j_*<120\).
The slack .002 in the first band dominates
\(120(1.01)^2\varepsilon\), since \(e^\varepsilon-1<1.01\varepsilon\).
In the second band the mean reserve satisfies
\[
 D\ge36E_* b^2(\sigma^2-d_0),\qquad
 d_0=r[1+84(1.01)^2/(36E_*)].
\]
If \(\sigma<.02\) the desired bounds already follow. Otherwise
\(D>0\), so the comparison with the top coefficient applies.
Use the phase moments \(Y,V\), \(L,y\) and \(w_*=y-.4u_*\)
of the order-three proof **only in this paragraph**. The inequalities
for \(\sigma^2\) and \(Y\) there acquire additive errors
\(+d_0\) and \(-d_0/L\), respectively. In each Cauchy step replace
the bound \(w\) by \((w+\sqrt{w^2+4d_0})/2\). In the subsequent
dual test replace the numerator \(15CMc^2\) by
\(15CMc^2+30c d_0/L\), using \(c\) rounded up from \(E_* /(15w_*)\).
The verifier rounds \(1/L\) down in \(y\) and independently up
in the additive error. Six Cauchy updates give \(\sigma<.196\)
and four dual tests give
\[
                            \sigma<.09 .                          \tag{3}
\]

## 2. Two exact equations for the coefficients

Write \(A=1-x^2,\ Q=bA(1+\nu)\). Then
\((A\nu)''=2qE\) with zero endpoint data for \(A\nu\).
For \(E=E_0+E_{\rm c}\) with \(E_0=\langle E\rangle\),
\[
 \|\nu+qE_0\|_\infty\le q\|E_{\rm c}\|_2/\sqrt3,\qquad
 \|\sqrt A\,\nu'\|_\infty\le2q\|E_{\rm c}\|_2/\sqrt3.             \tag{4}
\]
In fact \(-\nu/q\) is the integral against \(dy\) of \(E(y)\)
with kernel \((1+y)/(1+x)\) for \(y\le x\) and
\((1-y)/(1-x)\) for \(y\ge x\). In probability measure \(dy/2\)
the doubled kernel has mean 1 and variance \(1/3\). Its derivative
has mean zero and squared norm \(4/(3A)\).

Let \(\phi_i=\sqrt{2i+1}P_i(x),\ \lambda_i=i(i+1),\
d_i=\lambda_i-6,\ k_{i,s}^2=(i+s)!/(i-s)!\) and
\(p_{i,s}=\phi_i^{(s)}/k_{i,s}\) for \(i\ge s\). For \(s=2,3\)
these form orthonormal bases in the measure \(A^s dx/2\) by
Legendre orthogonality and integration by parts. The usual spherical
harmonic addition formula gives
\(\|A^{s/2}p_{i,s}\|_\infty\le\sqrt{(2i+1)/2}\), by retaining
the two terms with azimuthal frequencies \(\pm s\).
Use \((\ ,\ )_3,\|\ \|_3\) for the \(s=3\) inner product and norm.
Write \(p_i=p_{i,3},\ k_i=k_{i,3},\ p=p_6,\ E_i=\langle E\phi_i\rangle\).

Take \(W=E'''/(1+bE)\) on the non-affine locus. At affine resonance
take any nonzero divided mode of the specified order. With
\(W_i=(W,p_i)_3\), the [undifferentiated mode equation](ODD_PEAKS.md#1-matching-at-a-regular-interior-point)
gives, in the non-affine case,
\[
 [A(1+\nu)]W'+3[A(1+\nu)]'W=-36 E'',\qquad
 k_i E_i=W_i+b(EW,p_i)_3\quad(i\ge3).
\]
Here \(10m/b=36\). Test the first equation against \(A^2p_{i,2}\)
and integrate by parts. For \(i\ge3\) this gives
\[
 36 k_{i,2} E_i =
 \sqrt{d_i}\,( (1+\nu)W,p_i)_3-2(\nu'W,p_{i,2})_3.
\]
For \(i=2\) retain just the last term on the right. Thus
\[
 (42-\lambda_i)W_i=B_i(E,W),\qquad
 B_i=d_i(\nu W,p_i)_3-2\sqrt{d_i}(\nu'W,p_{i,2})_3-36b(EW,p_i)_3 .
                                                                    \tag{5}
\]
This identity also holds for the divided mode at affine resonance.
Indeed the differentiated equation is
\((A(1+\nu)) W''+4(A(1+\nu))'W'+(30+28mE)W=0\).
Test against \(A^3 p_i\), or integrate once against \(A^3p_i\)
using \((A^3p_i)'=-\sqrt{d_i}A^2p_{i,2}\) and
\(3[A(1+\nu)]''+36(1+bE)=30+28mE\).
All boundary terms vanish by regularity.

Define three bilinear maps in \(E,W\):
\[
 \begin{aligned}
 \mathcal F_i&=B_i/(42-\lambda_i) &&(i\ge3,\ i\ne6),\\
 \mathcal T_i&=(k_6/k_i)[\mathcal F_i+b(EW,p_i)_3]
                   &&(i\ge3,\ i\ne6),\\
 \mathcal T_2&=-2k_6(\nu'W,p_{2,2})_3/(36 k_{2,2}),\qquad
 \mathcal H=-B_6/36 .
 \end{aligned}
\]
Identify the first output with its \(p_i\) expansion and the second
with its \(\phi_i\) expansion, setting omitted coefficients to zero.
The first two operator bounds of §3 give
\(\|W-W_6p\|_3\le(4.1\cdot1.85\sigma+3.5\sigma^2)\|W\|_3\).
The factor is below 1 by (3), hence \(W_6\ne0\).

For the rest of the proof rescale \(W\) by dividing by \(W_6\).
Write
\[
 W=p+V,\qquad E=E_0+L+C,\quad L=E_1\phi_1+E_6\phi_6,\quad
 D=1+b(EW,p)_3 .
\]
The equations become
\[
 V=\mathcal F(E,W),\qquad C=(E_6/D)\mathcal T(E,W),\qquad
                      \mathcal H(E,W)=0 .                        \tag{6}
\]
Indeed the unscaled sixth coefficient is \(k_6 E_6/D\).
At affine resonance the second equation is simply \(C=E_6=0\).
The bound \(|D-1|\le.217\|E\|_2\|W\|_3<1\) follows from (3),
the preceding estimate for \(V\), and \(b\sqrt{13/2}<.217\).

## 3. Operator bounds

All norms of bilinear maps in the following table use the two
input norms \(\|\,\|_2,\|\,\|_3\) and the output norms specified
above. In the rows with one input fixed, bound only the dependence
on the other input. The columns are upper bounds.

| Inputs | \(\mathcal F\) | \(\mathcal T\) | \(\mathcal H\) |
|---|---:|---:|---:|
| \(E_{\rm c}, W\) | 4.1 | 5.4 | 1.1 |
| \(1,V\) | 3.5 | 3.5 | 0 |
| \(C,p\) | 1.05 | 1.10 | .381 |
| \(\phi_1,V\) | 1.14 | 1.55 | .392 |
| \(\phi_6,V\) | .64 | .56 | .070 |
| \(\phi_1,p\) | 1.246 | .936 | 0 |
| \(\phi_6,p\) | .161 | .566 | .04627 |

Here \(\mathcal F(1,p)=\mathcal T(1,p)=0,\ \mathcal H(1,p)=1\)
and \(\mathcal H(\phi_6,p)<0\).
The [operator verifier](three_operators.py) implements the following
tests with exact polynomial integration and outward Arb bounds.

**Unrestricted rows.** Let \(g_i=|42-\lambda_i|\), and take
\(a_i=1,\ c_i=36\) for \(\mathcal F\) or \(a_i=k_6/k_i,\ c_i=d_i\)
for \(\mathcal T\). For nonconstant input the three terms in (5)
after division have operator bounds
\[
 \sup_i \frac{a_i d_i q}{g_i\sqrt3},\qquad
 \sup_i \frac{4a_i\sqrt{d_i}q}{g_i\sqrt3},\qquad
 \left(\sum_i\frac{a_i^2 b^2 c_i^2(2i+1)}{2g_i^2}\right)^{1/2}.
\]
The first two use (4) and Bessel, transferring a factor \(\sqrt A\)
to the derivative for the second. The third uses the sup bound of
\(A^{3/2}p_i\) and Cauchy–Schwarz for each coefficient. The change
from 36 to \(d_i\) follows by combining the two \(EW\) terms in
\(\mathcal T\). Use indices \(3\le i,\ i\ne6\).
For \(\mathcal T\) include row 2 in quadrature at cost
\(4q k_6/(36\sqrt3 k_{2,2})\). For constant input use the diagonal
bound \(a_i(d_i q+b c_i)/g_i\). For \(\mathcal H\) use
\(q/\sqrt3+2q/(3\sqrt3)+b\sqrt{13/2}\).
The tests run to 300. Beyond that, \(g_i\ge i^2/2,\ d_i/g_i\le2,\
k_i^2\ge i^6/2,\ (2i+1)/2\le1.01i\). The squared sums are then
bounded by integrating the resulting \(i^{-3},i^{-5}\) majorants
from 300.

**Fixed inputs.** The coefficient with output \(i\), inputs
\(\phi_j,p_k\) vanishes unless \(i+j+k\) is even and the three
indices satisfy all triangle inequalities. Indeed for \(\phi_j\)
the function \(\nu\) equals \(-q,-q\phi_1/3\) for \(j=0,1\),
and \(2q A\phi_j''/k_{j,2}^2\) for \(j\ge2\), as checked by
differentiating \(A\nu\) twice. The degree bounds for the test
polynomials against \(p_i,p_{i,2}\) and \(p_k\) give
\(i\le j+k,\ k\le i+j\). For \(j\ge2\), separate the two terms
in \((A\phi_j'')'\). The remaining polynomial against
\(A^2\phi_j''\) has degree at most \(i+k-2\), and against
\(A^3\phi_j'''\) at most \(i+k-3\). This proves the third inequality,
also immediate for the undifferentiated \(\phi_j\) term.
Polynomial tests extend by density using the unrestricted bounds.

For outputs through 36, the row with fixed \(p\) uses a sum of
squared entries. The rows with fixed \(\phi_j\) use the finite
matrix \(M\) with column 6 removed and
\(\|M\|^2\le[\operatorname{tr}((MM^\top)^{64})]^{1/64}\).
For the tail \(i>36\) put \(d=d_{37},\ g=d-36\), and use
\(a=a_{37},\ c=c_{37}\). When \(W=p\) only degrees \(j\ge31\)
contribute to this tail. The bound is
\[
 a\sqrt{13/2}\left(
 \frac{2qd}{g\,k_{31,2}}+\frac{4q\sqrt d}{\sqrt3g}
 +\frac{bc}{g}\right).
\]
Indeed on these degrees \(\|\nu\|_2\le2q\|E\|_2/k_{31,2}\)
by orthogonality of \(A p_{j,2}\). For the second term use
(4). With fixed \(\phi_j\) instead the bound is
\[
 a\left(\frac{d}{g}\|\nu_j\|_\infty+
   \frac{4q\sqrt d}{\sqrt3 g}+\frac{bc}{g}\sqrt{2j+1}\right).
\]
Use \(q/\sqrt3\) for \(j=1\) and \(2q\sqrt{13/2}/k_{6,2}\)
for \(j=6\). All the ratios decrease after 36. Add the tail in
quadrature. The \(\mathcal H\) tests with fixed input and the
last two rows have finite support.

## 4. Compatibility through cubic order with an explicit error

Use \(X=|E_1|,\ Z=|E_6|\) only in this section and §5.
These are volume coefficients, distinct from the phase parameters.
Let \(h=\sigma^2,\ c\ge\|C\|_2,\ v_*\ge\|V\|_3,\ M\ge\|E_{\rm c}\|_2\).
In particular, \(|E_0|=|h-r|\le h\). Define
\[
 \begin{aligned}
 V_1&=\mathcal F(L,p),& C_1&=E_6\mathcal T(L,p),\\
 V_2&=\mathcal F(C_1,p)+\mathcal F(L,V_1),&
 C_2&=E_6[\mathcal T(C_1,p)+\mathcal T(L,V_1)].
 \end{aligned}
\]
Write \(w^2=(1.246X)^2+(.161 Z)^2,\ P^2=(.936X)^2+(.566Z)^2\).
The two input degrees give orthogonal outputs by parity, so
\(\|V_1\|_3\le w,\ \|C_1\|_2\le ZP\).

Start at \(m_*=1.85\sigma,\ c=\sqrt{m_*^2-X^2-Z^2}\).
A negative radicand excludes the box. Set
\(a=4.1m_*+3.5h<1,\ v_*=a/\sqrt{1-a^2}\), using
\(\|W\|_3^2=1+\|V\|_3^2\). Repeat the following 16 times.
\[
 \begin{aligned}
 M&=\min(m_*,\sqrt{X^2+Z^2+c^2}),\\
 a_F&=3.5h+\min(4.1M,1.14X+.64Z+4.1c),\\
 a_T&=3.5h+\min(5.4M,1.55X+.56Z+5.4c),\\
 D_V&=1.05c+a_F v_*,\qquad v_*\gets\min(v_*,w+D_V),\\
 u_*&=.217\min(m_*,\sqrt{M^2+h^2})\sqrt{1+v_*^2},\\
 D_C&=Z(1.10c+a_T v_*+u_*P)/(1-u_*),\qquad c\gets\min(c,ZP+D_C).
 \end{aligned}
\]
Here \(a_F,a_T\) bound the maps on the second input \(V\)
with first input \(E\). Subtract the formulas for \(V_1,C_1\)
from (6). Since \(|D-1|\le u_*<1\), the two differences
are bounded by \(D_V,D_C\). This proves each update on the
original solution, independently of any convergence claim.

For the remaining errors \(V-V_1-V_2,\ C-C_1-C_2\), use
\[
 \begin{aligned}
 D'_V&=1.05D_C+a_FD_V+(4.1c+3.5h)w,\\
 D'_C&=\frac{Z}{1-u_*}\big[1.10 D_C+a_T D_V+(5.4c+3.5h)w+
                        u_*(P+1.10c+a_Tv_*)\big].
 \end{aligned}
\]
Indeed the difference of the bilinear terms in \(V\) is
\(\mathcal F(E,V-V_1)+\mathcal F(E-L,V_1)\), and likewise
for \(\mathcal T\). For the latter, replacing \(1/D\) by 1
costs at most \(u_* /(1-u_*)\) times the unscaled norm.

In the scalar equation \(\mathcal H(E,W)=0\) the terms through
degree three in \(E_1,E_6\), apart from \(E_0\), are
\[
 \begin{aligned}
 &\mathcal H(L,p),\\
 &\mathcal H(C_1,p)+\mathcal H(L,V_1),\\
 &\mathcal H(C_2,p)+\mathcal H(L,V_2)+\mathcal H(C_1,V_1).
 \end{aligned}
\]
Here we retain the exact \(E_0\) and bound its effects on the
other equations in the errors. The first row is at least
\(-.04627 Z\). The second is bounded below by
\(.104 X^2+.204 Z^2\). The third has absolute value at most
\(.067 Z(X^2+Z^2)\). For the last two claims, the finite matrix
calculation uses parity in \(E_1\) and evaluations at
\((1,0),(0,1),(1,1)\). Intermediate outputs above degree 12
cannot enter the row tested against \(p\). The remaining product
difference is
\(\mathcal H(C-C_1,V)+\mathcal H(C_1,V-V_1)\).
Consequently every competitor must satisfy
\[
 \begin{split}
 h+.104X^2+.204Z^2 \le{}& r+.04627Z+.381D'_C+
             (.392X+.070 Z)D'_V\\
 &+1.1(D_C v_*+ZP D_V)+.067 Z(X^2+Z^2).
 \end{split}                                                       \tag{7}
\]

## 5. Independent volume entropy test and subdivision

Test the second flux in (2) against \(\phi_6\), integrating twice.
Since \((A\phi_6')'=-42\phi_6\),
\[
 40|\langle U\phi_6\rangle|
 \le\sqrt{13}\langle|D_u|\rangle/b^2+
             \|U\|_2\|(A\nu\phi_6')'\|_2
 \le18.6h+7.3\sigma(39h+30M)=:40U_* .
\]
Use (4) and \(\|\sqrt A\phi_6'\|_2=\sqrt{42}\) in the last step.
By (2), take any nonnegative lower bounds \(a_1,a_6\) on
\[
 (X-.33h)_+,\qquad (Z-.68h-.4 U_*)_+
\]
respectively. These bound \(|\langle F\phi_1\rangle|\) and
\(|\langle(F-.4U)\phi_6\rangle|\) below. Set
\(d_*=.085(1.74a_1+10.83a_6)<1,\ C_*=1+d_* /[3(1-d_*)]\).
Apply [exponential duality](FIVE_JACOBI.md#3-projection-with-the-volume-measure)
to \(f,v,\zeta\) with the vector of tests
\[
 \frac b{C_*}
 [\ \pm a_1\phi_1(1,-1,-1)\ \pm a_6\phi_6(1,-3,3)\ ] .
\]
Choose each sign to match the corresponding moment. The linear
term is at least \(b^2(6a_1^2+30a_6^2)/C_*\) and orthogonality
bounds the dual cost by half this expression. Thus
\[
                     3a_1^2+15a_6^2\le6.57 h C_* .                \tag{8}
\]

The [integer verifier](three_volume.py) starts on the closed box
\([0,.09]\times[0,.167]^2\) for \((\sigma,X,Z)\) by (2)–(3).
It uses a grid of \(10^{-12}\). In §4 all coefficients in the
upper estimates are nonnegative. Use upper endpoints, except in
the subtractions for the initial \(c\), denominators and lower
bounds. Products and quotients round upward, and the integer
square root rounds down in a denominator and up in a numerator.
The test of (7) uses the lower endpoints on the left. For (8)
take \(a_1,a_6\) from the lower endpoints after subtracting
upper error bounds. If neither test settles a box, bisect its
longest edge into two closed intervals.

Of the 302 terminal boxes, 8 violate the initial norm bound,
126 violate (7), 145 violate (8), and 23 satisfy the two size
bounds in (1) directly. This proves (1) on the entire superlevel.

## Replay

Use Python with assertions enabled, SymPy, python-flint and a
C++17 compiler. The [shifted matrix replay](three_jacobi_replay.txt)
uses the same outward binary64 arithmetic as the earlier proof.
[The shifted calculation](three_shift.py) uses rationals including
directed square-root bounds. [The combined output](three_volume_replay.txt)
records the other three checks. The operator and box checks are
outside Lean.

~~~sh
python3 -B five_jacobi.py --order 3 --jobs 4
python3 -B three_shift.py
python3 -B three_operators.py
python3 -B three_volume.py
~~~
