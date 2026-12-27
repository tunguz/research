# From polynomial residuals to a continuous wave

[Transport kernel](sweep.cpp) · [Chart driver](solve.py) ·
[Signed trajectories](late.py) · [Ranges](range.md)

This comparison works path by path for **every real parameter** in a
retained tile. It uses a smooth launch with a specified wave error,
ranges of seven trial fields, bounds on defects and jumps, elapsed
times and a successful inclusion test on every strip. The outputs
are continuous error bounds, including both faces of each strip, and
inequalities on the physical variables. The family at launch, complete
tile coverage and the physical reset maps need their own proofs.

## 1. Continuous problem and continuation

Measure radius in units of the launch radius. Write \(\sigma\) for
elapsed label time, \(a=e^{-\sigma}\), \(v\) for the initial radius
labelling an incoming null and \(y=1-(1-v)/a\) for its current label.
Thus \(0\le y\le1\), \(D=\partial_\sigma+(y-1)\partial_y\), \(Dv=0\).
For \(A_i f(y)=\int_0^1 t^i f(ty)\,dt\) set

\[
\begin{aligned}
 L&=e^Z,& C&=L(0),& K&=A_0L,& R&=yK,\\
 W&=M/L,& U&=W/L,& Y&=A_0W/K,& N&=A_1(KW)/K^2,\\
 G&=\exp(2y^2 A_1(KLN^2)),&
 b&=A_0(LG)/K,& J&=2A_2(K^2LGN^2)/K^3,& d&=RJ .
\end{aligned}
\]

The argument zero denotes the current axis. Solve

\[
 (DZ,DM+M)=S(Z,M)=(-Cd,CL^2 F),\qquad
 F=2RGN^3-3dN,\qquad (Z,M)|_{\sigma=0}=(0,w_{\rm in}).
\]

The moment formulas are regular at \(y=0\). For instance
\((Rb)_y=LG\) and \(G_y=2RLN^2G\) give
\((R(G-b))_y=2R^2LN^2G\), hence \(G-b=Rd,\ b_y=Ld\).
Also \((R^2N)_y=RW\), \(N_y=L(U-2N)/R\) for \(R>0\) and
\(d_y=2L(GN^2-J)\). In particular \(1\le b\le G\) and \(d\ge0\).
On any exact solution \(L\le1\) by integration of \(DZ\).

Here is the link to the regular Bondi system in
[the continuum derivation](../../../output/verification/reduced/continuum_proof.md).
Set \(r=aR\), choose central proper time with derivative \(2aC\) in
\(\sigma\), and reconstruct \(h_y=W\) with \(h_\sigma(\sigma,0)=W(\sigma,0)\)
and the given initial scalar constant. Put \(r\psi=\int_0^r h\,dr'\).
Then \(r_v=L,\ a h_r=U,\ h-\psi=RN,\ a\psi_r=N\).
The commutator \(\partial_y D=(D+1)\partial_y\) yields

\[
 (Dr)_y=-aCLd,\qquad
 (Dh)_y=C(LF+dW)=(CdRN)_y .
\]

At \(y=0\) the two undifferentiated expressions are \(-aC,0\).
Thus \(Dr=-aCb\) and \(Dh=Cd(h-\psi)\). The metric constraint follows
from \(G_y\), and \(1-2m_{\rm Hawking}/r=b/G>0\). At the edge set
\(E=K(1)\). In physical coordinates the outer radius, relative radial
position, normalized wave and radius clock are respectively

\[
 aE,\qquad X=R/E,\qquad w=h_X=EU,\qquad
 s=\sigma-\log E,\qquad s_\sigma=Cb(1)/E>0 .
\]

Relabelling by \(X\) on an actual new launch sets \(Z=0,\ M=w\)
there. The same outer ray retains label one. Reflecting both scalar
variables preserves all metric quantities and absolute scalar bounds.

**Existence and continuation.** The constraints are smooth maps on
bounded sets of continuous \(Z,M\), since \(L,K\) have a common
positive lower bound on each such set. Their derivatives are bounded
there by the moment formulas. Integrate the two equations with foot
\(1-(1-y)e^{-u}\) for a backward time \(u\), retaining the factor
\(e^{-u}\) on \(M\). This preserves continuity and gives a contraction
on a sufficiently large closed ball for a short interval. The time of
existence depends only on the sup bound on the data. Picard iteration
in each finite spatial differentiability class agrees by uniqueness.
At order \(j\), use \(\partial_y^j A_i=A_{i+j}\partial_y^j\) and the
foot derivative \(e^{-u}\). Highest derivatives enter linearly with
bounded coefficients once lower orders are bounded. Induction and
Grönwall on the differentiated integral equations propagate every
finite order on bounded time intervals with bounded \(Z,M\). Time
derivatives follow from the equations. This justifies continuation
and the reconstruction up to any finite covered time, subject to the
strict bounds below. The backward feet stay in the closed interval.

## 2. Constraint errors and nominal forcing

Use \(l,m,w_p,k,n,g,d_p\) for the proposals and \(c=l(0)\). Require
the first seven entries of `costs`, indexed from zero, to bound the
absolute values of the following residuals in order.

\[
\begin{array}{ll}
 e_0:\ k-A_0l,& e_1:\ lw_p-m,\\
 e_2:\ k^2 n-A_1(kw_p),&
 e_3:\ g-1-2y^2A_1(kln^2g),\\
 e_4:\ k^2d_p-2yA_2(k^2lgn^2),&
 e_5:\ Dl+cld_p,\\
 e_6:\ Dm+m-cl^2(2ykg n^3-3d_p n).&
\end{array}
\]

On split comparisons an additional normalized contribution to the
last entry is handled in §5. These are **integrated** radial defects.
The dynamic ones are in elapsed time after dividing out any positive
chart speed. The construction of the charges and the inclusion of the
trial fields in the input intervals are independent obligations.

For a guard \(0\le r_*<1\) consider a state at distance at most \(r_*\)
from \((\log l,m)\) in each sup norm. This includes every point on
the straight segment to such a state. The routine `constraints`
uses \(B(t)=t/(1-t)\ge e^t-1\) on \(0\le t<1\), with domain and
positivity checks. In the inequalities below use upper absolute
values for factors in bounds, and lower endpoints for positive
divisors. The errors \(\delta f\) enlarge a trial value to
an enclosing interval for \(f\). For positive factors the code can
use the upper endpoint even if interval padding extends below zero.

\[
\begin{aligned}
 \delta L &=l B(r_*),&
 \delta K &=e_0+(k+e_0)B(r_*),\\
 \delta W &=(e_1+r_*+|w_p|\delta L)/L,&
 \Delta_2&=(K+k)\delta K,\\
 \delta N&=\big[A_1(K\delta W+|w_p|\delta K)
                    +|n|\Delta_2+e_2\big]/K^2 .
\end{aligned}
\]

Indeed \(K\) is the mean of \(l\) times a factor between
\(e^{-r_*},e^{r_*}\). Subtract \(Lw_p\) from \(M\), then subtract
\(K^2 n\) from \(A_1(KW)\) to get the last two estimates. Also
intersect the \(W\) estimate with \((m+[-r_*,r_*])/L\).

To bound the lapse define \(g_0=\exp(2y^2A_1(kln^2))\).
For \(Tf(y)=\int_0^y 2x kln^2 f\,dx\), \(T\) is positive and
\((I-T)^{-1}1=g_0\) by the convergent Volterra series. Thus
\(|g_0-g|\le e_3 g_0\) and \(g_0\le g/(1-e_3)\).
With

\[
 \lambda=2y^2 A_1\big((K\delta L+l\delta K)N^2+
                  lk|N+n|\delta N\big)
\]

we have \(|\log(G/g_0)|\le\lambda\), so
\(\delta G=g(B(\lambda)+e_3)/(1-e_3)\) suffices. The remaining
product difference and density quotient give

\[
\begin{aligned}
 P_*&=(\Delta_2 L+k^2\delta L)G N^2
               +k^2l(\delta G\,N^2+g|N+n|\delta N),\\
 \delta d&=\big[2yA_2(P_*)+|d_p|\Delta_2+e_4\big]/K^2 .
\end{aligned}
\]

The routine computes \(R,Y,U\) directly, intersects the two formulas
for \(b\), and uses the regular moment for \(J\), intersecting with
\(d/R\) away from the axis. The optional `errors` array takes maxima
of the seven errors in field order, with \(r_*\) for the \(M\) error,
then the first-cell \(\delta L\) for the axis value of \(C\).

Every `Mean(p)` evaluates \(A_{p-1}\). On cell \(i\) the right endpoint
value lies in
\[
 \frac{i^p A_{\rm left}+((i+1)^p-i^p)f_i/p}{(i+1)^p}.
\]
Replace the right endpoint by any intermediate point and the expression
is a convex combination of the left value and a value of this same
interval. For the first cell the entire bound is \(f_0/p\). These
are bounds on actual integrals with varying integrands.

**Nominal forcing.** The first invocation uses \(r_*=0\). Reconstruct
all constraints at the single pair \((\log l,m)\), keeping their
errors relative to the five auxiliary proposals. At this pair \(L=l\)
and \(C=c\) exactly. The scalar source discrepancy before multiplication
by \(cl^2\) is

\[
 [2RG(N^2+Nn+n^2)-3d](N-n)
 +2yn^3[G(K-k)+k(G-g)]-3n(d-d_p).
\]

Hence the entries of `force` are upper bounds for
\(e_5/l+c\delta d,\ e_6+cl^2\delta F\), with \(\delta F\)
obtained by taking absolute values of the three displayed terms
after the indicated grouping. This bounds the defect relative to
the **exact constrained** equation at the nominal pair. The separate
invocation at the full guard encloses the fields used to differentiate
that equation.

## 3. Signed derivative before taking absolute values

For a variation \((z,u)=(\delta Z,\delta M)\) at fixed \(y\), write
\(r_s=(L(s),0)\) and \(\rho=R(s)/R(y)\) on \(0\le s\le y\).
A row kernel acts on \((z(s),u(s))\) and is integrated from 0 to \(y\).
The kernel of \(\delta R\) is \(r_s\). Vary \(R^2N=\int_0^y RW\)
and exchange the order of integration in the term \(\int W\delta R\).
Its inner integral is \(R(y)Y(y)-R(s)Y(s)\). With
\(\delta W=u/L-Wz\) the kernel of \(R\delta N\) is therefore

\[
 V(y,s)=\left((Y-2N-\rho(Y(s)+U(s)))L(s),\ \rho/L(s)\right).
\]

Set \(t=\delta\log G-2RN^2\delta R\). Then
\(t_y=4LN[R\delta N-(U-2N)\delta R]\). Define

\[
 A(y,s)=4LN[V-(U-2N)r_s],\quad
 H(y,s)=\int_s^y A(x,s)\,dx,\quad
 B(y,s)=\frac1{R(y)^2}\int_s^y A(x,s)R(x)b(x)\,dx .
\]

These rows act for \(t_y,t,R^{-2}\int_0^y Rb\,t_y\) respectively.
In the first entry of \(A\) the two \(2N\) terms cancel exactly.
Integration of \(\delta(LG)=LGt+(G\delta R)_y\) gives
\(\delta(Rb)=Rb\,t-\int_0^y Rb\,t_y+G\delta R\).
Use \(d=(G-b)/R\) and write \(P=GN^2\). The kernels for
\(\delta d,\delta F\) are

\[
\begin{aligned}
 D_* &=dH+B+2(P-J)r_s,\\
 P_* &=(6P-3J)V+FH-3NB+
       [2NP(1+2R^2N^2)-6N(P-J)]r_s .
\end{aligned}
\]

The derivative of \(S\) thus uses \(-CD_*,CL^2P_*\) inside the
integral and the point terms
\(-Cd\,z(0),\ CL^2F(z(0)+2z(y))\). This includes both the variable
central density and the local density factor. The term \(-M\) remains
in the damping. All formulas extend as operators at zero by the
original moments, where the two sources vanish.

For the mesh width \(\Delta=1/n_{\rm cell}\), `jac` encloses \(\rho\)
by intersecting the computed ratio with \([0,1]\), using the latter
alone on the axis cell. Fix \(s\) in cell \(j\). Before processing
output cell \(i>j\) the histories contain the integrals of \(A\) and
\(ARb\) from \(s\) up to the left face of \(i\). They start at zero
on the diagonal \(i=j\). Add the hull of zero and the integrand times
\(\Delta\) to enclose every partial integral in cell \(i\). When
saving for the next row append a partial cell on the diagonal and a
full cell otherwise. For \(B\) divide the resulting integral by
\(R(y)^2\) when \(i>0\). In cell zero use instead

\[
 B=\int_s^y\frac{x}{y^2}
       \frac{A(x,s)K(x)b(x)}{K(y)^2}\,dx,\qquad
 0\le\int_s^y x/y^2\,dx\le1/2 .
\]

The cell-zero interval of \(L\) contains each average \(K\) there.
Multiplication by the cell count removes the width already in `h,k`
for this special evaluation. After forming the signed kernels take
absolute bounds times \(\Delta\) for the outer integral, even on
the diagonal where its actual width may be smaller. Add both point
terms with no width factor, including both contributions at \(i=0\).
Cells above the diagonal have zero contribution. This proves that the
nonnegative block matrix \(\mathcal A\) bounds cell suprema of the
source variation. Integrating the derivative on a segment in
\((Z,M)\) proves the corresponding difference estimate. The matrix
requires enclosure on the whole segment.

## 4. Transport of nonnegative comparisons

Divide the original \(v\) interval into \(o\) closed cells. A state
entry stores an upper error for all still active characteristics of
that origin. No interpolation of this array takes place. In a strip
of duration \(h\in[h_-,h_+]\), compute the extremes of
\(v=1-(1-y)e^{-\sigma}\) at the lower-left and upper-right corners
of each closed spatial cell and the elapsed time interval. Both partial
derivatives are nonnegative. For an enclosure \([\alpha,\beta]\) of
these feet, the index set

\[
 B_i=\{\max(0,\lceil o\alpha\rceil-1),\ldots,
                \min(o-1,\lfloor o\beta\rfloor)\}
\]

includes both cells at an exact internal knot. `solve.info` adds the
prefix time \(240/500\) or \(120/500\) on the positive or negative
suffix. For each parameter the speed is constant on that suffix,
and even after restriction to a smaller chart the two endpoint speeds
enclose its affine speed. The time bounds are obtained by rational
arithmetic before outward conversion. A change of speed leaves \(v\)
and the propagated array unchanged.

At the first strip of each proposal charge its jumps. If the new
density has minimum at least \(l_*\) and the density difference is at
most \(e_7<l_*\), the log change is at most \(e_7/(l_*-e_7)\) by
the derivative of log. Add the scalar price \(e_8\) directly. The
signed cut has an additional scalar jump \(e_{10}\) in its normalized
column. Jumps occur only in the reference. Other changes of a matrix
bound used on a fixed exact error equation cost no jump.

For one column let \(a_b\) be the incoming errors including these
jumps, \(f_i\) its nonnegative rate, and \(T_i\) a proposed pair of
strip bounds. All maxima and inequalities below are componentwise.
Define

\[
 G_b(T)=\max_{i:b\in B_i}\{f_i+(\mathcal A T)_i\},\qquad
 E_i(T)=\max_{b\in B_i} a_b+h_+\max_{b\in B_i}G_b(T)
\]

with zero for a maximum over empty origins. The accepted calculation
checks **simultaneously** \(E_i(T)\le T_i\) for every \(i\). In
`solve`, all `g` are made from the old `tmp` before any update is
attempted. A changed entry forces a new test of the entire array.
The iteration count and enlargements serve only to find candidates.
A failure makes no assertion.

Here is why a non-strict test is sufficient. Up to a first exit from
the guard, consider the supremum \(d(t)\) of the positive excess of
the two absolute errors over \(T_i\) in any closed cell at relative
time \(t\). The incoming bound and incidence map apply along each
characteristic ending in that cell. At earlier times it has the same
origin, and the source inequality costs at most \(G_b(T)\) plus
\(\|\mathcal A\|_\infty d(t)\), with the ordinary maximum row sum.
The damping propagators have norm at most one. Integrating from
the beginning of the strip to \(t\) gives

\[
 d(t)\le \|\mathcal A\|_\infty\int_0^t d(u)\,du .
\]

The excess is continuous as a finite maximum of suprema on compact
cells, so Grönwall gives zero. Integrating again proves the **smaller**
bound \(E_i(T)\) throughout. At the right face the stored state is

\[
 a'_{Z,b}=a_{Z,b}+h_+G_{Z,b},\qquad
 a'_{M,b}=e^{-h_-}a_{M,b}+(1-e^{-h_+})G_{M,b}.
\]

This uses the exact factor on \(DM+M\). A cell empty of active
origins can never become active again. Shared faces pose no problem
because the estimates hold on all incident closed cells.

### Superposition and rescaling

For columns \(j\) with the same \(\mathcal A\) and incidence, take
any nonnegative coefficients \(\alpha_j\) valid along this path.
Suppose the actual incoming bounds and forcing are dominated by
\(\sum_j\alpha_j a^j\) and \(\sum_j\alpha_j f^j\). For
\(T=\sum_j\alpha_j T^j\) the rate at each origin is bounded by
\(\sum_j\alpha_j G_b^j(T^j)\), by linearity of \(\mathcal A\) and
subadditivity of maxima. This proves the same inequality for the
strip and endpoint estimates. Thus the whole argument works for
\(\sum_j\alpha_j E^j\), although no column separately needs to solve
the nonlinear equations.

In particular a **forced** column may be multiplied by a common
\(0\le\tau\le1\) if every additive charge in that column, including
its launch, jumps and rates, is bounded by \(\tau\) times its nominal
value. This follows inductively from positive homogeneity of the two
maxima and the endpoint update. One rescales the verified upper
bounds in exact arithmetic. No homogeneity of the nonlinear source,
floating-point rounding or iteration heuristic is assumed. A nominal
density jump may be rescaled before its log conversion since
\(\tau\delta/(l_*-\tau\delta)\le\tau\delta/(l_*-\delta)\).
The domain for the derivative and the validity of the forcing
majorants must still hold at every smaller parameter. A term with
no such scaling belongs in a separate column.

For the nominal rates of §2 it suffices to prove the common scaling
of the seven residual charges with the same field ranges. Use the
full nominal intervals as coefficient bounds in every product. At
zero guard \(\delta L=0\), hence \(\delta K,\delta W\), then
\(\Delta_2,\delta N\), then \(\lambda\) all scale by at most
\(\tau\). Since \(B(\tau\lambda)\le\tau B(\lambda)\) and
\(1-\tau e_3\ge1-e_3\), the same holds for \(\delta G\).
The bounds on \(\delta d,\delta F\) are sums with one scaled
error factor in every term. For instance, the potentially cancelling
coefficient of \(N-n\) in §2 may keep its full nominal interval
while \(\delta N\) scales. This proves the assertion for both rates
even if a smaller parameter changes the nominal fields inside their
enclosures. It also explains why one must keep a separate charge
for an unscaled low-order residual.

A **homogeneous** column has no rates or jumps. Its nonzero initial
profile bounds arbitrary input errors in those units. The forced
and homogeneous bounds add with their respective coefficients.
For example, if a forced column is computed with charges at norm
\(t_{\max}^2+d_0>0\), take
\(\tau=(t^2+d_0)/(t_{\max}^2+d_0)\) for \(|t|\le t_{\max}\),
\(d_0\ge0\). Dividing the stored forced bounds by the nominal norm
gives unit bounds \(F\). With input tolerance \(h\) and homogeneous
response \(A\) the result is \((t^2+d_0)F+hA\). For \(d_0=0\)
and \(h=cKt^2\), \(K\ge1\), the same result in units \(Kt^2\) is
\(F/K+cA\) when \(t\ne0\).

**Closing the guard.** The kernel requires the weighted sum of the
accepted \(E_i^j\) to be strictly below the guard in both channels
and every cell. The \(T_i^j\) can themselves be larger. Before
contact the derivative is valid by §2. The preceding integral
inequality then excludes contact, including at the incoming face.
A finite end of existence before contact would contradict the
boundedness of the smooth nominal pair and the continuation criterion
in §1. Repeat on each strip. For reuse of a matrix computed about
another nominal pair, include the displacement of that pair in the
guard test. For example, it suffices to bound the displacement plus
the propagated error strictly below the radius used to compute
\(\mathcal A\), separately for each strip or by global maxima.

## 5. Applying the columns to the launches

The signed cut uses \(129\) slabs of duration \(1/250\). Let
\(\theta\in[0,1]\) be the magnitude of the signed launch amplitude
divided by \(24\cdot0.0000151\). The trial fields interpolate at
\(\theta=i/8\). The columns of `solve.cut_run` have the following
meaning.

* `constant` pays the nominal forcing and all ordinary jumps, plus
  the constant part of the launch discrepancy.
* `normalized` pays the remaining launch discrepancy in units of
  \(\theta\), scalar rate \(e_9\) and scalar jump \(e_{10}\).
* `input` starts with zero log error and the polygonal weight in
  the scalar component. This is a homogeneous comparison.
* On the zero-amplitude run `unit` starts at zero and pays the pair
  \((1,1)\) per unit elapsed time. This is a bound for uniformly
  bounded additive forcing in either equation. Its coefficient in
  the direct zero-amplitude inclusion is zero. Reuse requires the
  separate guard check of §4.

For the first three signed cut slabs, [the cost calculation](prices.py)
splits off the nonzero nodes of the scalar rate and jumps. Indeed for
the nine cardinals \(L_i\) the functions
\((i/8)L_i(\theta)/\theta\), \(i>0\), are the eight cardinals for
the nonzero nodes, with the removable value used at zero. Thus the
nonzero contribution is bounded by \(\theta\) times their Lebesgue
bound \(255\) times the largest nodal charge divided by \(i/8\). The
ordinary column keeps the zero-node term and the whole polynomial
interpolation remainder. The speed on these slabs is one. All other
rows can pay the unsplit price. On the very first slab the two
ordinary jumps and the normalized jump are replaced by the launch
calculation.

In [the launch calculation](launch.py) subtract the incoming polynomial
from the left face, in that order for both fields. The discrepancy
is exactly \(p(0)+\theta q(\theta)\) with \(q\) of degree at most
seven. Interpolating the eight nonzero divided differences recovers
it. The constant term of \(q\) in the centered amplitude coordinate
is evaluated on the original radial bins, the rest by sums of absolute
coefficients. For the radial expansion \(\sum c_jT_j(x)\),
\(x=2y-1\), on \(n\) bins the chord error is bounded by
\(\sum j^2(j^2-1)|c_j|/(6n^2)\) as in [the field proof](range.md).
If \(|x|\le r/n<1\), the Chebyshev equation and
\(|T_j'|\le j^2\) also give \(\sum j^2|c_j|/(n^2-r^2)\).
The smaller bound is valid on the whole bin. If the two density
costs are \(a_0,a_1\), multiply both by
\((1-a_0-\max a_1)^{-1}\) to compare the initial log density to
zero. This gives the required linear majorant for every \(\theta\).

Consequently the cut error for weighted input \(h\le10^{-11}\)
is bounded by `constant` \(+\ \theta\) `normalized` \(+\ h\) `input`.
The guard is tested at the largest coefficients. The zero-amplitude
run repeats node zero for all field ranges and uses \(\theta=0\)
with the same valid residual prices. A terminal array takes the
maximum over **all strips of the last slab**, allowing a subsequent
time substitution anywhere in that slab. The physical substitution
is a separate step in [the reset calculation](../reset/proof.py).

On the later signed paths one column suffices. Its scalar launch is
the group's allowance times the original polygon, with zero log
error. The endpoint maximum of the polygon on each bin is sufficient
since the grid contains every knot. The smallest polygon ordinate
is \(245/10000>1/41\), so a uniform additive error \(\epsilon\) is
covered by \(41\epsilon\) in weighted units. On each successful slab
the certified origin array, including its accumulated error, becomes
the next initial array. `solve.run` passes a copy, so a failed attempt
can change the proposed guard or subdivision without changing any
accepted input. The checks in `late.py` require that each predecessor
is the expected one and that the target interval lies in the chosen
polynomial chart. They permit a larger covered interval on a shared
prefix. Completeness still requires a successful collection of bins
whose union covers each required group.

## 6. What is tested on the physical edge

On every accepted strip the constrained ranges include the exact
fields. On the last radial cell they enclose the outer ray throughout
the strip. Define

\[
 Q=rh_r=RU,\qquad q=r\psi_r=RN,\qquad
 \kappa=G/b-1=Rd/b\ge0 .
\]

The two expressions for \(\kappa\) can be intersected. On a negative
trajectory `stats[17]` must remain zero. The test imposes
\(\kappa\le .536,\ |q|\le .340\) and **all** applicable rows of
the following table, with entries in thousandths.

| \(1000\kappa\) | lower \(1000\lvert q\rvert\) | upper \(1000\lvert Q\rvert\) |
|---|---:|---:|
| 0–470 | 0 | 202 |
| 470–490 | 124 | 178 |
| 490–500 | 150 | 169 |
| 500–510 | 165 | 162 |
| 510–520 | 180 | 155 |
| 520–525 | 197 | 144 |
| 525–530 | 208 | 137 |
| 530–536 | 221 | 128 |

The intersection test for \([a,b]\) uses upper bounds for
\(1000\kappa_{\rm hi}\) and \(-1000\kappa_{\rm lo}\) compared to
\(a,-b\) by non-strict inequalities. Both rows are active at a knot.
For a positive lower requirement \(c\), the check is
\(-1000\max(q_{\rm lo},-q_{\rm hi})\le-c\), rounded upward on
the left. A box containing zero cannot pass a positive requirement.
This is exactly the strip hypothesis for the
[exterior comparison](../exterior/README.md). Earlier time segments
on the same generator must supply their own edge bounds. On the
last strip of the final slab `stats[18]` must give
\(\sup_{0\le y\le1}|Q|<.35\) over **all** radial cells. Together
with the exterior estimate this supplies the small complete cut.
The separate argument for dispersion uses that complete cut.

For the positive trajectory the final maximum over both the radial
cells and time strips of the final slab must satisfy
\[
 |Z-\log l|\le 1/2000,\qquad |M-m|\le 1/2500 .
\]
These are the signed input bounds used in the
[restart and trapping proof](../trapping/README.md). They apply to
the right face by closed inclusion. The sign conclusion for the
expansion requires that separate proof.

## 7. Arithmetic and checks on use

Build with the [driver's flags](solve.py), binary64 arithmetic,
gradual underflow, correctly rounded ordinary operations and a
compiler honoring the dynamic rounding mode without reassociation
or contraction. [The interval primitives](../trapping/interval.hpp)
probe upward rounding and subnormals. They compute lower endpoints
by negating upward operations on the negated values. Multiplication
partitions by **both** signs. The exponential on \([0,8]\) uses a
degree-eight Taylor polynomial on \([0,1/16]\) after division by 128.
The positive remainder is at most
\((16/15)(1/16)^9/9!<2^{-53}\). Seven squarings recover the original
argument. Negative arguments use the reciprocal. The kernel rejects
invalid operations, division by zero and overflow. All scalar
comparison sums and products operate on nonnegative upper bounds.
Subtracted denominators use a negated upward operation to obtain a
lower bound. Mesh widths are dyadic and the largest integer moment
power is \(1024^3\), within signed 32-bit range. The time and cost
conversions are checked against rationals. Serialized bounds in the
cut records are exact decimal expansions of the finite binary64 values.

The large upper cutoff in the interval for \(d\) can also be checked
without that interval. Before first contact \(L_{\rm true}\le1\).
Hence \(L\le e^{r_*}<3\) on the entire connecting segment to the
reference. Changing variable from \(y\) to \(R\) in the moment for
\(d\) gives

\[
 0\le d=\frac{2}{R^2}\int_0^R x^2 G N^2\,dx
 \le \tfrac23 R\sup G\sup |N|^2
 \le 2\sup G\sup |N|^2 .
\]

In particular it suffices to check that the last bound is below
\(10^{99}\) for a cutoff of \(10^{100}\). The statistics for
\(\sup |N|,\sup |G|\) are `stats[10]` and `stats[12]` respectively,
or offsets 2 and 4 of a saved `domain`. Their computation precedes
the interval for \(d\) and is independent of it. For a derivative
domain about a different pair, the same reasoning applies if the
true state belongs to that domain and the maximum log displacement
to any point used is less than one.

For the [recorded runs](receipt.json) the checks on both signs in
[the collector](collect.py) give \(\sup |N|,\sup |G|<100\).
In the saved base, both signed cuts, predecessor and small-amplitude
records the corresponding upper bounds are below 13 and 7.
The two auxiliary `zero` and `first` passes of [the local
comparison](local.py) also give these last two bounds. To check
them on regeneration, take indices 6 and 8 of the last list printed
on the `128 zero` and `128 first` lines. The full-guard constraint
error bounds enclose the nominal ones, since the enlargement radii
for \(N\) and \(G\) are nondecreasing in the guard.
Thus the numerical cutoff is immaterial. On the 288 positive tiles
the terminal log and scalar errors are respectively below .000277
and .000262. On the 112 negative tiles the final all-radius bound
is \(|Q|<.109\). The joint strip test is zero throughout the negative
trajectories. Only the negative side needs that test after launch.

The mathematical identities used here are also discussed in the
[fixed-label derivation](../../../output/verification/reduced/wave_proof.md)
and [variation formulas](../../../output/verification/reduced/jacobian_kernel.md).
The numerical statements of those reports are unnecessary for this
argument. Only regenerated bounds, the stated input assumptions and
the checks on their use enter the comparison.
