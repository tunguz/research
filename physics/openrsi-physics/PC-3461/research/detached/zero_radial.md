# A derivative bound on the full order-zero warp disk

Use the ordered volume coordinate on \([-1,1]\), \(\Lambda=-1,c=1\).
For **every** regular non-affine order-zero solution with
\[
                         \operatorname{sd}(G)\le 3/98
\]
the [one-end criterion](README.md#only-one-end-needs-to-pass-the-test)
holds at **both** presentations. In particular the angular constant is
a submersion there. The [previous disk construction](../../ZERO_BLOCKS.md)
gave a path to Kerr at varying angular constant. Here the new estimate
is a uniform bound on the derivative of the angular constant throughout
that chart. It also gives [exact counts on a larger angular band](zero_band.md)
and supplies the upper end of the [full proof](../../ORDER_ZERO_CONNECTIVITY.md).
The direction estimated here is radial in two coefficients of the warp.
It need not equal the particular tangent in the original axis test.

## From the angular derivative to the shooting derivative

Keep the [Legendre conventions](../../ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients).
In this note \(q=9/14\) denotes a constant, unrelated to the jet ratio.
Put \(m=3/14,\ b=5/14,\ K_0=3267/117649,\ A=1-x^2\) and use averages
in \(dx/2\). With \(p_i=\sqrt{2i+1}P_i\) for ordinary Legendre polynomials,
write
\[
 G=m(1+bE),\quad Q=bA(1+\nu_E),\quad (A\nu_E)''=2qE,\quad
 E=h+N,\quad N=sp_1+zp_3+X,\quad X\perp 1,p_1,p_3 .
\]
Use zero Dirichlet data for \(A\nu_E\). The hypothesis says
\(\|N\|\le 2/5\), so \(\rho=(s^2+z^2)^{1/2}\le2/5\).
The [capture and holomorphic graph](../../ZERO_BLOCKS.md#5-from-closed-boxes-to-a-path)
include all such solutions. The graph contains regular solutions for
real \(z\ne0\) and resonances at \(z=0\). The estimate proved below is
\[
 \Phi=(K/K_0-1)/b^2,\qquad
 \partial_\rho\Phi<-2.485\rho\qquad(0<\rho\le.4).                \tag{1}
\]

Here is why (1) proves a claim about the **defining function**
\(F=I-1\), even if one initially allows multiple zeros of \(F\).

* At a non-affine match \(d_0\ne0\), a variation in \(\ker dF\)
  yields a first-order solution regular at both axes. Indeed the
  [return construction](../../UNIFORM_SHOT.md) already matches
  \(G,rA,r^2u\) at its section \(r=-32\), in the notation of that
  construction. The one remaining discrepancy is \(v-h_Ru/32\).
  This is a smooth nonvanishing factor times \(\sin(\pi I)\) near
  the match, since the continued pair has positive length and
  \(d_0\ne0\). Both the discrepancy and its variation vanish.
  Choose the scale of the outgoing cap by matching \(\sqrt Q\) as
  in that proof. The cut, the scale and the interval length vary
  smoothly. The linearized jets therefore glue, by ODE uniqueness,
  and rescaling the interval to \([-1,1]\) gives a regular variation.
* A regular variation with \(\dot s=\dot z=0\) is zero. Indeed it
  satisfies the differentiated projection equations of the
  [normalized fixed point](../../ZERO_BLOCKS.md#1-coordinates-and-the-two-tasks).
  Projection, mode normalization and division by the nonzero amplitude
  are valid at a non-affine order-zero solution. On each product of
  balls the update has image strictly inside with a uniform margin.
  Its derivative at the fixed point has \(1\) in the resolvent set.
  To see this, conjugate each Hilbert ball to the unit ball with the
  fixed point at zero. The ball automorphism sends a smaller concentric
  ball into a ball of radius strictly below one, by the norm identity
  for that automorphism. Schwarz on complex lines for the product
  maximum norm now bounds the conjugated derivative by a number less
  than one. Thus the unknowns have zero variation and so do \(G,Q\).
  The initial jets are recovered without any freedom in scale. At
  the left endpoint, \(g=G,\ p=Q'G'+2g(1-g)\) and
  \(D=(Q')^2G''+2(1-g)(p-g)\) in the unit-slope jet convention.
* Consequently \(\ker dF\) injects into the \((\dot s,\dot z)\)
  plane. Its variations of \(K\) agree with those of the analytic
  graph, by subtracting the graph tangent with the same two coefficients.
  If \(dF\) vanished on the two-dimensional fixed-\(K\) plane,
  that plane would inject into the one-dimensional kernel of the
  graph differential in (1). This is impossible. Reversing the axes
  preserves the variance, so the argument applies twice.

## A triangular series with no amplitude denominator

Write \(\|f\|_j^2=\langle A^j|f|^2\rangle\), omitting subscript zero.
Use the maps \(D,F_i,T_i,R_i\) of the Legendre construction above
(the letters in these maps are independent of the shooting notation).
Absorb the normalization of the mode into \(w\), setting
\[
 W=G'''/G=b\sqrt{720}\,z w,\qquad
 w=w_3p+v,\qquad p=p_{33}=\sqrt{35}/4,\quad v\perp_3p .
\]
This \(w\) continues across \(z=0\), since it is the old normalized
mode divided by the old denominator \(d\). The projection at degree 3
gives \(1=w_3+bR_3(E,w)\). Using \(D(E,w)=0\) and
\((R_3-D)(N,p)=0\), the exact equations become
\[
 \begin{aligned}
 X&=z[T(N,w)+hT(1,v)],\\
 w_3-1&=-b(R_3-D)(N,v),\\
 h&=-D(N,w)-h(w_3-1),\\
 v&=F(N,w)+hF(1,v).
 \end{aligned}                                                    \tag{2}
\]
In increasing total degree, find \(X\) first. The remaining equations
then need only known coefficients at that degree. The constant terms
of \(E,v,w_3-1\) vanish.

The [verifier](zero_radial.py) computes terms through degree \(d=30\)
by the [two-axis polynomial recurrence](../../ZERO_DISK.md#3-exact-taylor-coefficients-in-the-actual-warp-parameters)
on \(s=t\lambda/\sqrt3,\ z=\lambda/\sqrt7,\ t=0,\ldots,30\).
Its mode polynomial must be multiplied by \(p\) in (2).
Newton interpolation in \(t\) at degree \(n\) gives the monomial
coefficients after multiplying term \(i\) by
\(\sqrt{3^i7^{n-i}}\). The verifier checks unused differences vanish.
Orthogonal projection gives each coefficient's norm in each of the
[existing groups](../../ZERO_BLOCKS.md), with the whole tail of
Legendre indices \(\ge8\) in one group per field. These are spatial
indices, independent of Taylor degree. The norms of the first three
warp derivatives are also computed directly.

### Controlling all higher Taylor coefficients

On a complex unit direction \((S,Z)\), split \(|S|\) into 24 equal
closed subintervals. Use the upper endpoint for \(|S|\), and the
complementary bound from the lower endpoint for \(|Z|\).
Bound \(|S^i Z^j|\) by the smaller of that product bound and
\(\sqrt{(i/n)^i(j/n)^j}\) for \(n=i+j>0\). Weight degree \(n\)
by \(R^n\) with \(R=.404\). These are coefficient bounds. We need
no prior analytic continuation to \(R\).

For every group store the bounds up to \(d\) and one proposed bound
on the sum of all weighted norms above \(d\). Use the bilinear
bounds from `zero_blocks.operators` and the diagonal multipliers
from [the mode estimate](../../ZERO_BLOCKS.md#3-isolating-the-first-mode-coefficient).
For example, a product with finite entries \(a_i,b_j\), finite sums
\(a,b\), and tails \(A_*,B_*\), contributes at most
\[
 \sum_{i+j>d}a_i b_j+a B_*+A_*(b+B_*).
\]
For the \(X\) equation include \(i+j=d\) as well and multiply by
\(R|Z|\). In \(h(w_3-1)\) remove the constant from the second
factor. The routine `close` increases the bounds until a complete
pass satisfies all inequalities simultaneously. Induction on the
upper degree of **partial** sums, taking \(X\) first as in (2),
proves the estimates for each partial sum. Thus they hold for the
infinite tails. The code uses rational numbers and upper integer
bounds in units of \(10^{-28}\), with the earlier bilinear constants
in units of \(10^{-9}\).

## Bounding the angular tail without endpoint evaluation

The following inequalities hold coefficient by coefficient.
The first two harmonics and the telescoping Legendre sum beginning
at 3 give
\[
 \|E\|_\infty\le |h|+3\|N\|+.112\|E'''\|_3,\qquad
 \sum_{i\ge3}(2i+1)/k_{i3}^2=9/720 .
\]
Close the bound on the third derivative tail using
\(E'''=\sqrt{720}\,z(1+bE)w\), again triangular. For the other tails
use \(\|E'\|_1\le3\|N\|+.13\|E'''\|_3\) and
\(\|E''\|_2\le5\|N\|+.41\|E'''\|_3\), by the Legendre derivative
multipliers. On the central interval \([-1/2,1/2]\), the ordinary
\(L^2(dx)\) norm of derivative \(i\) costs at most
\(\sqrt{2(4/3)^i}\) times its weighted norm. For a supremum there
add the analogous bound for the next derivative, by the fundamental
theorem of calculus on an interval of length one. Use
\(\|\nu_E\|_\infty\le q(|h|+\|N\|)\) and
\(\|(A\nu_E)'\|_\infty\le4q\|E\|\) from the Dirichlet kernel.

Take the [conserved expression](../../ONE_DISK.md#3-the-complex-chart-and-its-majorants)
with \(U=G'/G\),
\[
 \begin{aligned}
 P&=Q'G'+QG''-Q(G')^2/G+2G(1-G),\\
 K&=G[Q'(2UP^2+PP')-Q(U^2P^2+UPP'+(P')^2)+(4-6G)P^2]-P^3 .
 \end{aligned}
\]
After differentiation with \(Q''=6G-2,\ G'''=GW\), exact expansion
gives an integer polynomial in \(G,G',G'',W,Q,Q'\) of degree 8 and
degree at most 2 in \(W\). Average on the central interval, using
the suprema for all fields except \(W\), which only needs its
\(L^2(dx)\) norm by Cauchy–Schwarz. Multiply the coefficient arrays,
collecting all degrees above \(d\) in the last entry. This gives
\[
 H_*=\sum_{n>30}R^n|\Phi_n(S,Z)|<.000017
\]
in **every** direction cell, where \(\Phi_n\) is the homogeneous
part. The identity used to compute this series holds in the germ at
zero and hence agrees with the analytic graph on its disk.

The quadratic determinant test gives \(-18\rho^2<\Phi_2<-3.2\rho^2\)
for real nonzero inputs. Odd terms vanish by reflection.
The sum of the absolute monomial bounds for degrees 4 to 30 in
\(\partial_\rho\Phi/\rho\) is below 3.904. For \(t=.4/R\) and
\(n\ge3\), the arithmetic-geometric mean inequality gives
\(nt^{n-2}\le \sum_{j=0}^{n-1}t^j\). Thus the high-degree cost is
at most \(H_*/[R^2(1-t)]<.011\), proving (1).

## Replay

From the problem root, with Python assertions, python-flint and SymPy,
run the following commands. The [record](zero_radial_replay.txt)
includes the bounds for all 24 cells and the curvature checks
explained in [the angular application](zero_band.md).
This is a computer-assisted argument outside Lean.

~~~sh
python3 -B zero_attachment.py
python3 -B zero_blocks.py
python3 -B research/detached/zero_radial.py
~~~
