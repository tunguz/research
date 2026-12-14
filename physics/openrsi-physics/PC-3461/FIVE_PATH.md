# Order five · The component through the certified maximum

Take ordered axes, \(\Lambda=-1\), and the normalizations of the
[finite phase proof](ODD_EXTEND.md). Write
\[
 n=5,\quad l=8,\quad\lambda=72,\quad b=5/104,\quad
 m=(1-b)/3,\quad\alpha=2(1-m),\quad\beta=2(1-2m),\qquad
 K_5=m^3\alpha^2\beta,\quad L_5=K_5\exp(-10^{-5}b^2).
\]
Let \(C_5\) be the [certified symmetric local peak](ODD_PEAKS.md),
whose angular value is within \(2\cdot10^{-19}\) of
\(0.0435243652327894866\).

**Theorem.** The negative component attached to the homogeneous
resonance contains this very peak. It realizes every
\(0<K\le C_5\). In the completed order-five space over \(K\ge L_5\)
there is an isolated closed disk through the peak with no other
angular critical point. On **this disk** the non-affine fibers are

| Angular value | Profiles on the disk |
|---|---|
| \(L_5\le K<K_5\) | two open arcs, one per sign |
| \(K=K_5\) | one negative open arc |
| \(K_5<K<C_5\) | one negative circle, with two reflection-fixed points |
| \(K=C_5\) | the negative peak |
| \(K>C_5\) | none |

The [global comparison](FIVE_GLOBAL.md) now excludes additional
components at these levels and proves \(M_5=C_5\). The local
argument below uses exact rational inequalities,
the earlier Arb shooting certificate and analytic arguments outside Lean.

## 1. A small holomorphic chart

Use the [phase iteration](PHASE_CHART.md#one-iteration) and the
[finite chart bounds](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball).
Write \(X=-\cos\theta,\ d=1-X^2,\ t=dx/dX,\ g=t_\theta/t\),
\(H=(\pi/\int_{-1}^1 Q^{-1/2}dx)^2=bh,\ \delta=1-h\). Use \(dX/2\)
unless an \(x\) subscript indicates \(dx/2\). Set
\[
 \begin{gathered}
 e=G/m-1,\quad f=\log(1+e),\quad u=\log(G^2P/(m^3\alpha)),\quad
 k=\log(K/K_5),\quad v=u-3f,\quad j=3f-2u+k,\\
 F=f/b,\quad U=u/b,\quad v_s=v/b,\quad j_s=j/b,\quad\kappa=k/b,\qquad
 s=\langle \sqrt3 XF\rangle,\quad \eta=\sqrt{17}P_8,\quad Z=\langle\eta F\rangle .
 \end{gathered}
\]
For \(|s|^2+|Z|^2<R^2,\ R=.020\), use the following input factors,
each multiplied by \(R\).

| Quantity | Factor |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(1.185\) |
| \(\|F\|_\infty/\sqrt l\) | \(3.03\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(2.86,\ 3.15\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(8.82\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(4,\ 4.65\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(1.14,\ .8\) |
| \(|\delta|,\ |\kappa|\) | \(.185,\ .19\) |

Here are the changes in the strict inclusion tests.

* The last mode has \(\|e_5^2\|_2<1.326\) by exact Jacobi integration.
  The usual sum through degree 400 with .044 tail gives \(S<.75\).
  Use \(V_*=8.35\). The simple root test with denominator
  \(.95-V_*RS\) gives \(\tau_*R<.8,\ \tau_*/(72-8/3-\tau_*R)<.185\).
  Use the same contour and index argument as in the finite proof.
* Use the [two exponential series and .674 inverse](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030)
  with \(e_F=(1-3.03b\sqrt l R/2)^{-1}\) and
  \(e_*=(1-b(3\cdot3.03+2\cdot3.15+.19)\sqrt l R/3)^{-1}\).
  Thus \(a_*=[(1-b)e_F\cdot1.185+.185]/(1-.185R)\).
  The input for the moment term in \(c_f\) is
  \(3/(l^2\sqrt{2l+1})\) as in the finite proof.
* The two adjacent derivative factors \(\sqrt{56}/16,\sqrt{90}/18\)
  are below .55. The disk for \(\xi=b(\lambda-2+2\delta)/\alpha\)
  has center between 0 and 3 and radius less than both boundary
  distances. Use the ordinary partial fraction bounds for \(F_\perp^+\)
  and charge the entire \(U_\perp^+\) separately in the \(v_s,j_s\)
  rows. The remaining formulas are those in §4 of the finite proof.

The function **chart** in [the verifier](five_path.py) checks all
inclusions, including
\[
                  |\Gamma|<180R^2,\qquad\Gamma=\log(K/K_5)/b^2 .
\]
Consequently the holomorphic fixed point, analytic continuation from
the bifurcating family and recovery of genuine regular profiles on
real parameters hold as in the finite proof.

The image of the real parameter disk is open in the completed
order-five space. Indeed each profile in the image lies strictly
inside the input bounds. They remain strict for nearby profiles by
smooth dependence in the regular endpoint coordinates, including the
simple axis factors in the phase change. The integral parameters
also remain inside the parameter ball. The eigenvalue of a nearby
profile is still the simple root by index. Hence each such profile
is the unique fixed point for its parameters. This also gives a
continuous inverse. These statements concern the order-five space
including its resonances, without the other affine profiles.

## 2. Capture using only a small mean

For any order-five profile with \(K\ge K_5\) define the **unshifted**
size by \(\sigma^2=T/b,\ T=\langle e\rangle_x\). We claim that
\[
  0<\sigma\le s_0=.0105\quad\Longrightarrow\quad
  \text{capture in §1},\qquad
  \sqrt{s^2+Z^2}<1.61\sigma,\quad |Z|<.012 .                         \tag{1}
\]
The zero case forces the seed by the same mean identities.
Here a small mean is an assumption. Section 3 verifies it directly
for the specified maximum.

Use \(R_u(y)=\exp y-1-y,\ S=3R_u(f)+2R_u(v)+R_u(j)\) and the
[finite mean and flux tests](ODD_EXTEND.md#1-bounds-on-all-competitors)
with zero shift. In particular \(2<c_b=(4b+5)/((2+b)(1+2b))<2.5\),
\(\langle S\rangle_x+k=3bc_bT\), and \(k\ge0\). These give
\[
 \begin{gathered}
 0\le k,\ \langle S\rangle_x\le7.5b^2\sigma^2,\qquad
 \|f\|_{2,x}^2\le\langle e^2/(1+e)\rangle_x\le2.5b^2\sigma^2,\quad
 \langle|e|\rangle_x\le1.6b\sigma,\\
 \|v\|_{2,x},\ \|u\|_{2,x}\le(4,7.3)b\sigma,\qquad
 \langle N_f\rangle_x,\ \langle Q(1+e)f_x^2\rangle_x
       \le5.13b^2\sigma^2,\quad \langle|D_u|\rangle_x\le6b^2\sigma^2 .
 \end{gathered}
\]
Indeed \(2.5(1+bs_0^2)<1.6^2\), \(2.5(2+b)<5.13\), and \(D_u\ge0\).
Here \((Qf_x)_x=2mf+\alpha v+N_f,\ (Qu_x)_x=-2bu+D_u\).
No upper bound on \(G^2P\) from a global length calculation is used.

The [centered kernel estimate](FINITE_EVEN.md#3-relative-length-shift)
gives \(|Q/(b(1-x^2))-1|,|\delta|<.94\sigma\) since
\(s_0+\sqrt{10(1/12+.4bs_0)}<.94\). Thus \(Q/(b(1-x^2)),h>.989\),
\(.979<t<1/.979,\ \|F\|_2<1.61\sigma\).

Apply the [endpoint argument](ELEVEN_CAPTURE.md#2-uniform-control-of-the-exponential-remainders)
**before** the potential estimate. With
\(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\) the remainder
contribution to either sup norm is at most
\[
  \frac{12b\sigma^2}{.989}\left(1+\log\frac{2}{b^2\sigma^2}+M\right)
          <(.11+.007 M)\sigma ,
\]
using \(2/(bs_0)^2<e^{16}\). The linear parts cost
\(2\sqrt2/(.989b)\) times their \(L^2_x\) bounds
\(((2/3)1.59+4\alpha)b\sigma,\ 14.6b^2\sigma\).
Including the means gives
\[
 \|f\|_\infty\le(19+.007M)\sigma,\quad
 \|u\|_\infty\le(2.5+.007M)\sigma,\quad M\le(63+.035M)\sigma .
\]
Hence \(M<.68,\ \|f\|_\infty<.21,\ .79<1+e<1/.79\), and
\(\langle e^2\rangle_x\le3.2b^2\sigma^2\).
The two-ended estimates in [the order-seven capture](SEVEN_CAPTURE.md)
now work with
\[
 A_0=\sqrt{3.2+.94^2+2\cdot.94s_0}/.989,\qquad W=A_0/.979^{3/2}.
\]
In particular \(\|g\|_\infty<1.8\sigma,\ \|g/\sqrt d\|_2<1.3\sigma\),
\(\|V\|_2<12.4\sigma<8.35 R\). The root with the correct index
has \(|\tau|\le1.326\cdot12.4\sigma/(1-12.4s_0\cdot.75/.95)\), so
\(72|\delta|<20\sigma\).

For \(|y|\le.68\) the cubic Taylor lower bound and geometric upper
bound give \(.38 y^2\le R_u(y)\le.65 y^2\).
Apply [the entropy identity and flux bounds](SEVEN_CAPTURE.md#2-endpoint-and-entropy-bounds)
with \(7.5/.38\) for the coefficient of \(b^2\sigma^2\) bounding
\(\langle3 f^2+2v^2+j^2\rangle_x\). This gives
\[
 \|v_s\|_2<3.2\sigma,\quad \|j_s\|_2<4.5\sigma,\quad
 \|U\|_{2,x},\|U\|_2<4.2\sigma,\quad
 \|\sqrt d U_\theta\|_\infty<9\sigma,\quad \|F_\theta\|_2<13\sigma .
\]
For \(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\) the same scaled
source estimates give
\[
 \|D\|_2\le25\sigma M_0+15\sigma^2,\qquad
 \|J\|_2\le13\sigma M_0+56\sigma^2 .
\]
Use \(.674,\ 1.3/\sqrt8<.46\) for the two inverse norms and
\(\alpha/(bh\cdot70)<.411\) in the partial fractions. Then
\[
 \begin{aligned}
 \|U\|_\infty&\le 2\cdot4.2\sigma+.674\|D\|_2 ,\\
 \|F\|_\infty&\le 1.61\sqrt{21}\sigma+.491\|D\|_2+.46\|J\|_2 ,\\
 M_0&\le9\sigma+19\sigma M_0+34\sigma^2<12\sigma ,
 \end{aligned}
\]
where the final estimate first moves the \(M_0\) term to the left.
This places every input strictly inside §1.

Finally integrate the \(u\) flux to obtain
\(\|Qu_x\|_\infty\le(8.4+6s_0)b^2\sigma\).
Testing the [transformed second flux](ODD_EXTEND.md#the-diagonal)
against \(\eta\) yields
\[
 |U_l|=|\langle U\eta\rangle|\le u_*\sigma^2,\qquad
 u_*=\frac{(6+1.3(8.4+6s_0))\sqrt{17}}{.989\cdot.979\cdot69}.
\]
Indeed \(2/h<3\), and the factor \(1.3\) bounds
\(\|g/\sqrt d\|_2/\sigma\). Projecting the three squares in the
entropy estimate onto \(\eta\) gives
\[
 15Z^2-12ZU_l+3U_l^2\le\frac{7.5}{2\cdot.38\cdot.979}\sigma^2.
\]
Since \(|Z|<1.61\sigma\), this proves the last bound in (1).

## 3. The attached disk and the path to the peak

The [shooting certificate](verify_odd_peaks.py) at order 5 gives
a symmetric non-affine local maximum on the full surface. Let
\(a=Q_x(-1)>0\) be the third entry of its certified shooting box.
Since \(Q_x(1)=-a\), integration of \(Q_{xx}=6G-2\) expresses the
mean directly in terms of the certified slope through the identity
\[
           -a=6m(1+T)-2,\qquad
           \sigma^2=\frac{2b-a}{2b(1-b)} .
\]
The enclosure gives \(\sigma=.01025278236\) to within \(3\cdot10^{-12}\),
so (1) applies. Reflection symmetry gives \(s=0\). Thus the very same
certified peak is in the chart with \(\sqrt{s^2+Z^2}<.012\).

Use the [two-variable jet argument](ODD_EXTEND.md#6-hessian-and-transition-counts)
with \(\rho=.012,\ R=.020\), and majorant \(180R^2\). Interpolation
at the sixteen integer tilts \(0,\ldots,15\), using their squares,
gives all homogeneous coefficients through degree 31. The tail of
the Hessian is bounded by
\(6\cdot180\sum_{j>31}j^2(\rho/R)^{j-2}<.673\).
Adding the degrees 3 to 31 gives variation below .733 from the Hessian
at zero in operator norm. The constant and linear data and the
strict bound on the real closed disk are
\[
 \Gamma(0)=0,\quad \Gamma_s(0)=0,\quad 0<\Gamma_Z(0)<.158,
 \qquad -D^2\Gamma>\operatorname{diag}(8,31).
\]
On its boundary,
\[
 \Gamma(s,Z)\le\Gamma_Z(0)Z-11.5Z^2-4\rho^2
         \le .158^2/46-4\rho^2<-10^{-5}.
\]
Thus the superlevel in this disk is compact and contained strictly
inside it. By §1 it is relatively open in the completed order space
over \(K\ge L_5\), and compactness makes it relatively closed.
Strict concavity gives one interior maximum. The captured shooting
peak is a local maximum in this parametrization and therefore is
that unique maximum. It has \(s=0,\ Z=Z_*>0\). The strict radial
decrease from the maximum gives a closed disk and one strictly convex
completed oval at each level from \(L_5\) through \(K<C_5\).

Reflection acts by \((s,Z)\mapsto(-s,Z)\). The segment
\((0,Z)\), \(0<Z\le Z_*\), joins the seed in its closure to the peak.
There can be no nonconstant affine profile on the segment, since
for such a profile \(F\) is strictly monotone in \(X\), forcing
\(\langle XF\rangle\ne0\). The constant affine profile is the seed.
The sign is therefore negative throughout, by the certified shooting
sign at the peak. The angular value increases strictly on the segment
up to the maximum. Each intermediate oval meets the fixed line twice.

For clarity about the lower part of the disk, start the two halves of
the [monotone affine resonant family](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
at the seed. Follow each until angular value \(L_5\). Both continuous
paths remain in the disk because it is relatively open and closed
in the indicated completed superlevel. These give both affine marks
at every level \(L_5\le K<K_5\), and there are no others by the
affine classification. The angular derivative on either half is
nonzero away from the seed, so each oval crosses the affine family
transversely and exchanges signs at the crossing by
[local bifurcation](BIFURCATION.md). Above \(K_5\) there are no
affine marks, and at equality the seed is the only one. The disk
over \(K\ge K_5\) minus that single boundary point is connected,
hence all its non-affine profiles have the negative sign of the peak.
This proves the table. At \(K=K_5\) its negative arc lies in the
attached component by continuity to the segment through positive
\(Z\) inside that disk. Combining with
[continuation below the resonance](BRANCH_TOPOLOGY.md#components-when-k-varies)
gives the claimed range.

## Replay

From the repository directory run the following with assertions
enabled and python-flint installed.

~~~sh
python3 -B five_path.py
~~~

The [verifier](five_path.py) replays the old peak at 448 bits and
evaluates the axis formula on the resulting shooting box, checking
the strict bounds used by the [calculator](angular_orders.py),
\[
  0.04352436523278948661311<C_5<0.04352436523278948661313.
\]
It checks the chart bounds using rational arithmetic and exact
polynomial recurrences. See the [recorded output](five_path_replay.txt)
and the [separation proof and slope counts](FIVE_SEPARATION.md).
