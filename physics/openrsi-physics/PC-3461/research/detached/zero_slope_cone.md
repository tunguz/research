# A test for the angular derivative using one fixed-slope variation

Use an ordered non-affine solution of order zero with \(W=G_{xxx}/G>0\),
\(\Lambda=-1,\ c=1\) and unit inward left slope. Put \(dx/ds=\sqrt Q\)
and use the signs of [the two-plane test](zero_cone.md),
\[
 Y=(G,A,b,U,V)=(G,\sqrt Q\,G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
Write \(\mathcal U_L=\log(g^2p)\), \(h_L=-\frac12\log p\) for the left
logarithmic data. In particular \(U\) in the state is a scaled
second derivative. Take the shooting variation
\[
 \chi=-\frac1{16}\partial_{h_L}\bigg|_{\mathcal U_L,K}.
\]
For \(g,p,D\) the initial jets, \(w=p+D,\ q=D/w,\ K=2gpD\),
this fixes the left slope and gives
\[
 (\delta g,\delta p,\delta D)=(-g,2p,-D)/16,\qquad
 (\delta g,\delta q,\delta w)=(-g,-3q(1-q),(2-3q)w)/16.
\]

**Test.** Suppose a point of the matched solution satisfies
\[
 G\ge .60,\quad b\ge2.60,\quad 0<A\le .24,\quad 0<U\le .12,\quad V>0 .
                                                               \tag{1}
\]
Compute \(\delta Y\) and \(l=\delta\log\sqrt Q\) at fixed elapsed
\(s\) from a common initial section. With \(f=Y_s\), define
\[
 Z=\delta Y+2l\,f/b,\qquad
 C=\begin{pmatrix}
 -2011&-1205&-2011&-498&1408\\
 -1205&-2011&-670&-1458&1156\\
 -2011&-670&1124&-1086&217\\
 -498&-1458&-1086&-2011&-2011\\
 1408&1156&217&-2011&1237
 \end{pmatrix}.
\]
If \(Z^\top C Z>0\) at that point, then the differential of the
[divided phase](../../UNIFORM_SHOT.md) **restricted to fixed \(K\)**
does not vanish at the match. This implies both regularity of the
local matching surface and absence of a critical point of \(K\)
on it. The contradiction uses the right slope variation as well
as the regularity of the right variation. The test need not prove
that the phase derivative in \(\chi\) alone is nonzero.

## 1. Why vanishing would fix the right slope

Let \(\kappa>0\) denote the inward right slope in the same volume
normalization. Suppose the whole fixed-\(K\) differential vanishes.
Then \(\chi\) is regular at both ends to first order and satisfies
\(\delta\kappa=0\), by the [cap rank equations](../../ADS_ISOLAS.md#1-the-rank-equations)
and [the comparison of the angle differentials](zero_sturm.md#why-this-is-the-angular-test).

For precision, at a non-affine match the outgoing regular germs
are a graph in the \(r=-32\) section, where \(r=-b\). The divided
angle and the singular angle \(\theta\) both define this graph
by submersions on the outgoing section. The first uses the nonzero
mode pair and the second uses the cap coordinates. Their differentials
are proportional by a nonzero scalar even after pulling back to
the incoming jets. The assumed vanishing thus gives
\((\tan\theta)_{h_L}=(\tan\theta)_{\mathcal U_L}=0\) at fixed \(K\).
The first equality makes the variation regular. Equation (3) of
the rank calculation, at \(\theta=0\), reads
\[
 (1/\kappa)_{h_L}
   =-(\tan\theta)_{\mathcal U_L}
          (2\sqrt3\,h_R+4\theta)_{h_L}=0 .
\]
The conclusion concerns an infinitesimal variation and requires
no pre-existing smooth family of matched solutions. The length of
the interval and the position of the right axis may vary.

## 2. Forward bounds to the axis

The flow in these variables is
\[
 f=(A,\ -bA/2+U,\ b^2/2+2-6G,\ -bU+GV,\ -10U+3bV/2).
\]
By \(G_{xxx}=GW>0\), both \(G_x,G_{xx}\) remain positive to the
right once (1) holds. At a zero of \(b_s\) one has \(b_{ss}=-6A<0\),
so \(b_s\le0\) anywhere would prevent \(b\to+\infty\) at the right
simple axis. Thus \(b_s>0\) and \(G<\min(1,(b^2+4)/12)\).

The ratio \(j=V/U\) satisfies \(j_s=-10+5bj/2-Gj^2\) and tends
to zero at the axis by regularity. The [upper barrier](zero_cone.md#forward-bounds-on-the-matched-solution)
\[
 j<J(b),\qquad J(b)=
 \begin{cases}12b/(b^2+4),&b\le\sqrt8,\\
 \sqrt8,& b\ge\sqrt8
 \end{cases}
\]
holds for the entire remaining segment. Indeed \(J\) is continuous
and nonincreasing there. At equality \(j_s>-10+18b^2/(b^2+4)>0\)
on the first piece and \(j_s> -18+5b\sqrt8/2\ge2\) on the second.
A first contact would contradict the limit. Consequently \(j<3\)
and \(Gj<b\). Hence \(U_s<0,\ V<.36\), and at \(A=.24\)
one has \(A_s\le .12-2.60\cdot .24/2<0\). All of (1) persists.

## 3. Comparing at fixed \(Q\)

Use \(y=-\log Q\) on this segment. Since \(y_s=b>0\), it increases
to infinity along the reference solution. At fixed elapsed time
\(\delta y=-2l\). Thus the time correction to compare at fixed \(y\)
is \(2l/b\), and \(Z\) is exactly the variation at fixed \(y\).
This also shows its independence of the choice of time origin.
It satisfies \(Z_y=DZ\) with \(D=\partial_Y(f/b)\). For \(t=1/b\),
\[
 D=
 \begin{pmatrix}
 0&t&-At^2&0&0\\
 0&-1/2&-Ut^2&t&0\\
 -6t&0&1/2+(6G-2)t^2&0&0\\
 tV&0&-GVt^2&-1&tG\\
 0&0&10Ut^2&-10t&3/2
 \end{pmatrix}.                                               \tag{2}
\]

A regular right variation fixing \(\kappa\) gives bounded \(Z\).
Indeed use the right inward distance \(d=x_R-x\) in volume coordinates.
The regular germs satisfy \(Q=\kappa d+O(d^2)\). Inversion gives
\(d=Q/\kappa+O(Q^2)\). Their coefficients vary smoothly, including
the infinitesimal matched variation of §1. Hence at fixed \(Q\)
\[
 \begin{aligned}
 G&=g_R+O(Q),& A&=O(\sqrt Q),&
 b&=\kappa/\sqrt Q+O(\sqrt Q),\\
 U&=O(Q),& V&=O(Q^{3/2}).
 \end{aligned}
\]
The error orders persist under the variation by analytic inversion
at the regular cap. The only potentially divergent variation is
\(\delta\kappa/\sqrt Q\), which is zero. This use of \(Q\) also
removes the effect of the moving right endpoint.

## 4. The exact matrix inequality

The [rational checker](zero_slope_cone.py) proves on the forward region
\[
               D^\top C+CD-\frac{14}{25}C\succ0 .              \tag{3}
\]
Divide \(0\le t\le5/13\) into ten equal intervals \([a,h]\).
On each use the closed box
\[
 .60\le G\le\min(1,(a^{-2}+4)/12),\qquad
 0\le A\le .24,\quad 0\le U\le .12,\quad 0\le V\le .36,
\]
taking the upper bound 1 at \(a=0\). This contains the forward
states by §2. Matrix (2) is separately affine in each of \(G,A,U,V\),
including its product \(GV\). Multilinear interpolation thus reduces
the check to the sixteen vertices of each box.

For one such vertex, the left side of (3) is quadratic in \(t\).
Its three Bernstein coefficient matrices on \([a,h]\) are obtained
by replacing the formal pair \((t,t^2)\) by
\[
               (a,a^2),\qquad ((a+h)/2,ah),\qquad (h,h^2).
\]
For \(t=(1-z)a+zh\), the weights are \((1-z)^2,2z(1-z),z^2\).
The checker uses rational symmetric elimination with strictly
positive pivots for all \(10\cdot16\cdot3=480\) matrices.
Convexity proves (3).

If \(Z^\top C Z>0\) at \(y_0\), equation (3) yields
\[
 Z(y)^\top C Z(y)\ge
       e^{14(y-y_0)/25}\, Z(y_0)^\top C Z(y_0) .
\]
This contradicts boundedness from §3 and proves the test.

## 5. Initial scale and reproduction

If the initial time section is \(r=32\), the scale variation is
small, but in general nonzero. Write \(R=Q_x,\ T=Q/R^2,\ c=6G-2\)
and \(H=1-2cT\) in the left regular jet chart. There
\(d\log R/dT=c/H\), \(R(0)=1\). The section is \(T_*=1/1024\)
and \(\sqrt Q=R\sqrt{T_*}\) there. Consequently
\[
 l_{\rm start}=\int_0^{T_*}\frac{6\delta G(T)}{H(T)^2}\,dT ,
\]
where the integrand uses the variation at fixed \(T\).

For a box passing the [degree-12 initial guards](zero_interval.md#cover-and-arithmetic),
the complex \(T\) radius \(1/128\), variation radius \(1/32\) and
bound \(3/4\) on \(G\) give a Cauchy majorant \(24\cdot128^j\)
for the \(j\)-th coefficient of \(\delta G\). Use
\(|\delta g|,|\delta a_0|<1\) from those guards for the first two
coefficients, since \(G_T(0)=a_0\). Then
\[
 |\delta G|\le1+1/1024+24(1/8)^2/(1-1/8),\qquad
 H\ge1-8/1024 .
\]
Thus \(|l_{\rm start}|<.009\), so the interval \([-.01,.01]\) suffices.
At fixed elapsed \(s\), propagate \(l_s=-\delta b/2\), equivalently
\(l_s=\delta r/2\). The incoming calculation must enclose this
variation and the state and check (1) and \(Z^\top C Z>0\).

From the problem root run the following with assertions enabled.

~~~sh
python3 -B research/detached/zero_slope_cone.py
~~~

The checker verifies the forward barrier constants and all 480
matrices. It also checks the last two rational estimates in the
initial scale bound. It does not test individual incoming boxes
or certify coverage of any parameter region. The [Lean proof](../../lean/ZERO_CONE.md)
checks the continuous matrix bound via 48 matrices and proves the
growth argument from the differential equations. The incoming interval
computations remain outside Lean.
