# Order four by comparison with a finite polynomial

**Theorem.** In the ordered-axis normalization of the
[previous upper strip](four_band.md), set
\[
 b=1/16,\quad q=1-b,\quad m=q/3,\quad w=1/64,\quad
 L=K_4(1-b^2w)=\frac{743378625}{17179869184}.
\]
Every order-four solution over \(K\ge L\) lies in the volume chart of
that proof, with \(\rho<.062\). The modified comparison \(F_1\)
has no non-affine stationary point there. None of the comparisons
\(J_{\gamma,c}\) for \(1\le\gamma\le2,\ c\ge1/2\) has an interior
local maximum there. The [order-four angular disk and exact signed
slope counts](../../../EVEN_DISK.md) hold on this entire interval.

The width in \(K\) increases by \(25/8\). It is still only the top
\(1/16384\) of \(0<K\le K_4\). No restriction on the component of a
candidate is needed. The proof makes no global claim below \(L\).

## 1. Averaging the phase multiplier

Use equations (7) and (8) of [ALL_ATTACHMENT §6](../../../ALL_ATTACHMENT.md#6-wider-angular-intervals-at-orders-four-and-six)
with \(r=w\) there. In volume measure \(dx/2\), put
\(E=(G/m-1)/b,\ h=\langle E\rangle,\ N=E-h\), and write
\[
 \eta=1-K/K_4,\quad \epsilon=b^2w,\quad
 k=\log(1-\eta),\quad R(y)=e^y-1-y,\quad
 r=J/\beta=e^{\zeta+k},\qquad \beta=2-4m.
\]
Here \(J=K/(GP^2)\) is the flux quantity of (7).
The even-order maximum gives \(0\le\eta\le\epsilon\).
We use \(S_0=3R(f)+2R(l)+R(\zeta)\) and \(S\) with \(\zeta+k\)
in the last term, where \(f=\log(G/m),\ l=\log(P/(G\alpha)),\
\alpha=2-2m,\ \zeta=-3f-2l\). Set
\(c_b=(5+4b)/((2+b)(1+2b))\).

The [verifier](four_capture.py) checks the initial scalar and polynomial
hypotheses for this \(L\), including \(j_*<220\). In the
[retained entropy estimate](../../../DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound)
subtract \(d(3,2,1)\) from the three multipliers in turn.

| \(d\) | Phase restriction | Maximum absolute drift | Interval visits |
|---:|---|---:|---:|
| 4 | All original blocks | 10 | 607332 |
| 8 | All original blocks | 3 | 547764 |
| 28 | \(B_{\rm ph}-b\ge-19/1024\) | \(3/2\) | 472956 |

In each row, for \(C=220\), write \(D=1.001Cw/d,\ Y_d=\sqrt{5D/12}\).
The cited estimates give
\[
 \frac{\langle S_0\rangle}{b^2}
 \le \min\left(\frac{w\langle j_*(X)r\rangle}{d(1-\epsilon)},
           3c_bh+1.001w\right)\le D,\quad
 |h|\le\frac{D}{3c_b},\quad
 \|E\|\le Y_d,\quad
 \frac{\langle r\rangle}{1-\epsilon}\le1.001.
\]
Here \(X\) denotes phase coordinate just in this section.
In the last inequality use \(\langle r\rangle=1-4mbh/\beta\)
and \(h\ge-w/(3c_b(1-\epsilon))\).
For \(a=q(D/(3c_b)+Y_d/\sqrt3)\), \(\xi=\sqrt{(1+a)/(1-a)}\),
we have \(B_{\rm ph}-b\ge-ba\) and
\[
 |w_{\rm ph}|\le U=(\xi-1)(\xi+11/7)+qY_d/(\sqrt3(1-a)).
\]
The first row permits the second by this drift estimate, the second
permits the third by both estimates. The third uses the original
final phase block.

Now keep \(d=28\). Exact polynomial checks give
\[
 j_0=\frac12\int_{-1}^1 j_*(X)\,dX=\frac{440}3,\quad
 |j_*-j_0|<73,\qquad
 \left|\int_{-1}^X(j_*-j_0)\,dX\right|\le36.1(1-X^2).
\]
Writing \(t=dx/dX\), integrate by parts against \(t\) and use
\(w_{\rm ph}=(1-X^2)t'/t\). This gives
\(|\langle j_*(X)-j_0\rangle|\le36.1U\). For the extra weight \(r\),
\[
 \frac{\langle S\rangle}{b^2}
 \le D+\frac{w}{1-\epsilon}\frac{4mbD}{3c_b\beta}=D'.
\]
Indeed \(\langle S-S_0\rangle=-k-\eta\langle r\rangle/(1-\eta)\)
and \(-k\le\eta/(1-\eta)\). Integration of \(1-1/r\) gives
\(R(\log r)\ge(r-1)^2/(2\max(1,r))\). Cauchy–Schwarz and
\(\langle\max(1,r)\rangle\le2.001\) now give
\(\langle |r-1|\rangle\le b\sqrt{4.002 D'}\le b\sqrt{4.01D}\).
Thus
\[
 \langle j_*(X)r\rangle\le1.001 j_0+36.1 U+73b\sqrt{4.01D}.
\]
Dividing the right side by \(1-\epsilon\) gives a bound below
\(1.001C'\) for \((C,C')=(220,170),(170,167)\). This proves
the preceding estimates with \(D=1.001\cdot167w/28\).

Finally \(u=3f+l\) satisfies \(\|u\|^2\le7\langle S_0\rangle\)
by Cauchy–Schwarz on the positive parts of \(3f+l\) and
\(-u=l+\zeta\). By [concavity](../../../ONE_DISK.md#4-capturing-competitors-and-the-shooting-peak)
\(\max u\le\sqrt5\|u\|\), so \(e^u\le(1-b\sqrt{35D}/8)^{-8}<1.13\).
The [pointwise estimate](../../../ONE_CAPTURE.md#1-a-real-starting-bound)
with \(a_*=1.13,\ B_*=1.07\) now yields
\(S_0\ge3b^2 E^2/B_*\). Its only new test is
\[
 B_*(y^2-a_*)^2-3a_*^2(y-1)^2(y-B_*)>0\quad(y\ge B_*),
\]
checked by exact root counting. Consequently
\[
 |h|<H=.014,\quad \|E\|<Y=.184,\qquad
 h\le0\ \Longrightarrow\ \|E\|<.075 .                    \tag{1}
\]

## 2. A polynomial approximation beyond the chart radius

Return to the [order-four columns](four_band.md#2-sharper-operator-bounds)
and [volume operators](../../../ALL_ATTACHMENT.md#2-volume-coordinate-operators-with-linear-growth).
Write \(N=s p_1+z p_7+X,\ X\perp1,p_1,p_7,\ \rho^2=s^2+z^2\).
Allow a variable mode coefficient \(W=c p+v,\ p=p_{73},\ v\perp_3p\).
Write \(B=b(R_7-\mathcal D)\). By homogeneity (5) becomes
\[
 v=F(E,W),\quad \delta X=zT(E,W),\quad
 ch=-\mathcal D(N,W),\quad \delta=c+B(N,W).                 \tag{2}
\]
The global norm bounds for \(F,T,\mathcal D,B\) with centered first
input are \(3.5,4.48,.8,.2\). For \(F,T\) on \(1,v\) use \(4.13\),
and on \(1,p\) both vanish. Since \(3.5Y+4.13H<1\), a nonzero
regular mode has \(c\ne0\). Normalize first to \(c=1\).
Then \(\|v\|_3\le1.666Y/(1-3.5Y-4.13H)=V_0\) and
\(\delta\ge1-.2Y\sqrt{1+V_0^2}>0\).

For the approximation instead impose \(\bar\delta=1\) through
degree 16. Use the [exact recurrence](../../../EVEN_DISK.md#3-negative-mean-and-second-reduction)
on \(s=t\lambda/\sqrt3,\ z=\lambda/\sqrt{15}\),
\(t=0,\ldots,16\), multiplying the mode in that recurrence by
\(\sqrt{15/151200}\) to obtain \(\bar W\). Its normalization is
\(\langle p,(1+b\bar E)\bar W\rangle_3=1\) through degree 16.
The script verifies the warp projections, both undivided identities
and the mode equation as polynomial identities in \(x\).
Every identity at degree \(i\le16\) has degree at most \(i\) in \(t\),
so these checks give the identities for all directions, including
\(z=0\). Projecting as in (2) proves
\[
 \bar v=F(\bar E,\bar W),\quad \bar X=zT(\bar E,\bar W),\quad
 \bar c\bar h=-\mathcal D(\bar N,\bar W),\quad
 1=\bar c+B(\bar N,\bar W)
\]
through degree 16.

For a homogeneous polynomial \(\sum_j a_j s^j z^{i-j}\) with
Hilbert-space coefficients use the bound
\(\rho^i(\sum_j\|a_j\|^2/\binom ij)^{1/2}\) by Cauchy–Schwarz.
Let \(e_i,w_i\) be the resulting constants for \(\bar E,\bar W\).
Interpolation, exact integration and outward square roots give
through \(\rho\le Y\)
\[
 |\bar c-1|<.002,\qquad \|\bar X\|<.039,\qquad
 \|\bar v-\bar v_1\|_3<.047,\qquad
 |\bar h-h_2|\le.01\rho^2,\quad -.224\rho^2\le h_2\le-.1\rho^2.
\]
Here \(\bar v_1=F(s p_1+z p_7,p)\), and \(h_2\) is the quadratic
term checked below. Bound the residuals in all four equations by
\[
 \max\left(6\sum_{i+j>16}e_iw_jY^{i+j},
           7\sum_{i+j+1>16}e_iw_jY^{i+j+1}\right)<10^{-7}.
\]
Indeed the \(F,T\) norms on arbitrary first inputs are bounded by
\(\sqrt{3.5^2+4.13^2}<6,\sqrt{4.48^2+4.13^2}<7\).
The scalar rows cost at most \(1+.8\) and \(.2\), respectively.
This estimate uses finite products only.

## 3. Comparison on 187 boxes

On a box \(a_0\le|s|\le a,\ d_0\le|z|\le d\) discard
\(a_0^2+d_0^2>Y^2\). Otherwise start at
\(x=\sqrt{Y^2-a_0^2-d_0^2},\ V=V_0\) for bounds on
\(\|X\|,\|v\|_3\) in the \(c=1\) normalization. Write
\[
 A_0=\sqrt{(1.467a)^2+.470ad+(.193d)^2},\qquad
 T_0=\sqrt{(1.192a)^2+.328ad+(.580d)^2}.
\]
Using the [previous column estimates](four_band.md#2-sharper-operator-bounds),
repeat the following updates 20 times.
\[
 \begin{aligned}
 n&=\min(Y,\sqrt{x^2+a^2+d^2}),\quad D_0=1-.2n\sqrt{1+V^2},\\
 f&=\min(3.5Y,1.27a+.507d+3.5x)+4.13H,\\
 t&=\min(4.48Y,1.692a+.476d+4.48x)+4.13H,\\
 j&=\min(.8Y,.398a+.063d+.8x),\\
 V&\gets\min(V,A_0+.804x+fV),\\
 x&\gets\min(x,d(T_0+.776x+tV)/D_0).
 \end{aligned}
\]
These follow from (2) since \(n\) bounds \(\|N\|\), \(D_0\) bounds
\(\delta\) below, and \(f,t,j\) bound \(F,T,\mathcal D\) on varying
second input orthogonal to \(p\), with first input \(E,E,N\) respectively.

Now rescale the true mode to \(c=\bar c\). Use
\(C=1.002,\ C_0=.998,\ U=A_0+.047,\ B_0=.039,\ D_*=C_0D_0>.89\).
For \(\Delta=(\|v-\bar v\|_3,\|X-\bar X\|,|h-\bar h|)^\top\) we have
\[
 \Delta\le M\Delta+2\cdot10^{-7}\mathbf1,\qquad
 M=\begin{pmatrix}
 f&.804C+3.5U&4.13U\\
 (dt+.2B_0n)/D_* &
 (d(.776C+4.48U)+.2B_0\sqrt{C^2+U^2})/D_* & d\,4.13U/D_*\\
 j/C_0&(.354C+.8U)/C_0&0
 \end{pmatrix}.
\]
Indeed the \(F\) difference is
\(F(E,v-\bar v)+F(X-\bar X,\bar W)+F(h-\bar h,\bar v)\),
and likewise for \(T\). In the second row one also has
\((1-\delta)\bar X\) before division by \(\delta\), where
\[
 |\delta-1|\le .2(n\Delta_1+\sqrt{C^2+U^2}\Delta_2)+10^{-7}.
\]
Together with the residual in \(\bar X\) this costs at most
\((1+B_0)10^{-7}/D_*<2\cdot10^{-7}\) in that row.

Starting with \([0,Y]^2\) the verifier quarters a square whenever
it cannot find \(\mathbf1\le y\le200\mathbf1\) with \(y=\mathbf1+My\).
It verifies this equality by rational arithmetic on all 187
non-discarded leaves. Taking the maximum of \(\Delta_i/y_i\) gives
\(\Delta_i\le2\cdot10^{-7}y_i\le.00004\).

If \(\rho\ge.075\), we would have \(h\le-.09\rho^2+.00004<0\),
forcing \(\rho\le\|E\|<.075\) by (1). Thus \(\rho<.075\) and
\[
 |h|\le.234\rho^2+.00004<.0058,\qquad
 \|X\|<.03904<.057,\qquad
 \|v/\bar c\|_3\le(1.666\rho+.047+.00004)/.998<.406 .
\]
This proves all the hypotheses for [real capture in the radius
.134 chart](four_band.md#3-a-holomorphic-chart-through-radius-134).
In particular the argument did not assume the true profile was
already on the analytic branch.

## 4. Angular reduction and the derivative tests

Repeat [the curvature estimates](four_band.md#4-curvatures-and-the-stationary-equation)
through degree 36 on 37 rays. In the same notation
\(\Phi=(K/K_4-1)/b^2,\ \mathcal J=\log(k_R/k_L)\).
The exact quadratic tests give \(4.35\rho^2\le-\Phi_2\le17\rho^2\)
and the bounds on \(h_2\) above. At \(R=.134\) the sums of absolute
normalized coefficients of \(\Phi,\mathcal J,h\) remain below
\(1,1,.007\). Hence the tail bounds are
\(M_f(\rho/R)^{p_f}\) with \((M_f)=(200001,2,.047)\)
and \((p_f)=(38,37,38)\). The higher terms in \(\Phi\) cost less
than \(.19\rho^2\) through \(.075\). Since \(4.16(.062)^2>w\),
every candidate has \(\rho<.062\).

Through \(.062\), bound the polynomial Hessian variations entrywise
as in the cited proof, using \(|sz|\le\rho^2/2\) for mixed powers.
The maximum row sum plus \(2M_f(.065/R)^{p_f}/.003^2\) is below
\(.8\) for both \(\Phi\) and \(\mathcal J\). Hence
\[
 7I<-D^2\Phi<35I,\qquad
 |\nabla\mathcal J|\ge2q/\sqrt3-.8(.062)>.98,\qquad
 7/(35\cdot.062)>.8/.98 .
\]
The [winding and transverse sign argument](../../../EVEN_DISK.md#4-curvature-and-counts)
now gives the disk and slope counts.

The [comparison calculation](tilt_direct.md) uses the same mean
jets through degree 36 with \(I=s/\sqrt3\). Its built-in allowance
of .4 for the Hessian drift of \(\Phi\) is supplemented by
\(.41 b^2\) in each direction, since \(.4/.98<.41\) and the
gradient and level estimates there still apply. For
\(J=J_{\sqrt2,1}=3F_1/2\) the resulting bounds are
\[
 J_{ss}>.58,\qquad (J_{\gamma,c})_{ss}>.27,\qquad
 -60<J_{zz}/b^2<-20.
\]
These exclude interior maxima. By reflection the gradient of \(J\)
vanishes at zero. Integrating \(s^2 J_{ss}-z^2 J_{zz}\) on the
radius from zero to \((s,z)\) gives \(sJ_s-zJ_z>0\) off the origin.

## 5. Stronger statement for maxima at fixed \(K\)

**Corollary.** For every \(L\le K<K_4\) the [fixed-level
extrema theorem](four_search.md#1-exact-order-four-count-on-the-upper-angular-strip)
holds. On each sign arc there is exactly one nondegenerate maximum
and one nondegenerate minimum of \(F_1\). Their derivatives \(G_*\)
with respect to \(\log K\) are below \(-11\) and above \(2/5\),
respectively.

Here are the changes to the proof. The [additional check](four_capture_slice.py)
bounds individual entries of the Hessian variation of \(\Phi\) by
\(.24,.30,.45\) in \(ss,sz,zz\) order, the operator norm for
\(\mathcal J\) by .06 and the entries for \(h\) by .01, all on
the radius .062 disk. These are the same polynomial sums and
Cauchy estimates used in §4. With the quadratic coefficients and
the certified lower endpoint for \(J_{ss}\) in the [main replay](four_capture_replay.txt)
they give
\[
 8.3<-\Phi_{ss}<9,\quad32.1<-\Phi_{zz}<33.1,\quad
 |\Phi_{sz}|<.5,\quad J_{ss}>.588,\quad
 |h_{ij}|<.4,\quad |h_i|<.052,\quad |h|<.0016 .
\]
The slope bounds are
\(|\mathcal J_s|<1.1,\ |\mathcal J_z|<.017,\ |\mathcal J|<.069\).
Use the [same six logarithms](four_search.md#mixed-derivative-estimates)
with \(|u|<.00211\) in the affine factor, .06 for the slope
Hessian and \(1+b^2\Phi>.9997\). This gives
\(J_{ss}<.85,\ |J_{sz}|<.08\) as before.

For \(\nabla J=k\nabla\Phi\) at a slice critical point,
\(G_*=2(1+b^2\Phi)k/(3b^2)\). Positive \(k\) gives
\(k>20b^2/33.1,\ |s|<2|z|\) and tangent \((1,v)\) with
\(|v|<.61\). Negative \(k\) gives \(p=-k>.588/9\),
\((32.1p-60b^2)|z|\le(.08+.5p)|s|\), hence
\(|z|<.062|s|\) and tangent \((v,1)\) with \(|v|<.32\).
The verifier checks the signs of the two restricted quadratic
forms and both \(G_*\) bounds. The tangent winding, affine
transversality and reflection arguments then apply unchanged.

## Replay

From the project root, with Python, python-flint, SymPy and the
C++17 interval prerequisites of the previous strip, run

~~~sh
python3 -B research/detached/general/four_capture.py
python3 -B research/detached/general/four_capture_slice.py
~~~

The [replay](four_capture_replay.txt) covers the new inequalities,
the reused column and chart estimates, and the three interval checks.
The [slice replay](four_capture_slice_replay.txt) covers §5.
This is a computer-assisted proof outside Lean.
