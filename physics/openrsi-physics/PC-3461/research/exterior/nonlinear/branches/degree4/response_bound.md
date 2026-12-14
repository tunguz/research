# The scalar mismatch forced by an even non-Kerr deformation

## Statement

Work near the order-one equal-spin extremal Kerr–AdS₅ exterior, with AdS radius one. Consider **two actual Einstein pieces**, each stationary, biaxial and circular, with the spherical angular lattice. The inner one has a smooth degenerate horizon on the local even branch with amplitude $\tau=(G'''/G)'(0)$. The outer one has a fixed round nonrotating end with the regularity below. Suppose their **induced metrics agree** on the timelike interface. Use the same normal direction toward infinity on both sides. With $P_4$ the Legendre polynomial, set
$$
 c_4=\frac92\int_{-1}^1 P_4(\mu)
            \big(\operatorname{tr}K_{\rm out}-\operatorname{tr}K_{\rm in}\big)\,d\mu .
$$
The label $\mu$ agrees with the seed Hopf-base coordinate at zero perturbation, and the trace includes all four tangent directions with Lorentzian signature.

Let $s=7/5$, $c=1+3s$, $x=s+y$ and $t=y/(y+c)$. Choose the seed cut $t=b$ with $0<b\le1/64$. For a cut of depth $D_{\rm cut}$ as in the [exterior computation](../../method.md), $b=s e^{-D_{\rm cut}}/(s e^{-D_{\rm cut}}+c(1-e^{-D_{\rm cut}}))$ at the seed. This includes every $D_{\rm cut}\ge3$. Only the seed is used to index the cuts.

Under the smallness and chart hypotheses of §4 there is a uniform constant $C$ such that
$$
 \boxed{\quad |c_4-a(b)\tau|\le C\mathcal E,\qquad
                  -0.098<a(b)<-0.081 .\quad} \tag{1}
$$
Here $\mathcal E$ is quadratic in deviations of the two geometries and their identification, measured in the strong norms below. At any one fixed cut it suffices to take $\mathcal E=\delta^2$ with a cut-dependent constant and the fixed-cut norm of §4. There is **no alignment, decay beyond ordinary round falloff, or vanishing condition on the transverse angular shift**. Both angular shifts can vary subject to the same regularity and size bounds as the other fields. The wall need not be reflection symmetric. We impose neither of the solver's two auxiliary scalar conditions.

Consequently a sequence with $\mathcal E=o(|\tau|)$ and nonzero $\tau$ has a scalar jump of the opposite sign to $\tau$ for sufficiently small amplitude. A smooth join must instead have $0.081|\tau|\le C\mathcal E$. This gives a specific scalar obstruction, even if the matching conditions on all other curvature components are dropped. For a differentiable pair with a first-order departure in $\tau$ the linear coefficient is forced. The estimate does not assert existence of the pair or any quantitative radius of the nonlinear regime. It cannot be substituted at $\tau=-6,+4$ without a separate remainder bound.

## 1. The interface map

Use the two-Killing reduction, polar gauge and orientation of [stationary matching](../../../matching.md). The notation $\lambda,w,D=-\det\lambda,g_3$ initially refers to the original time and Hopf reduction. In the formulas below apply the constant time scaling of the [stationary response](../../../response.md#compact-radial-system), so $D=B/x$ keeps its **original** normalization, $B=y^2(y+c)$, $M=2s(1+s)^2$, $d=s^2(1+2s)$, $e=Md$, and
$$
 \lambda=\begin{pmatrix}(-x-1+M/x)/e&-1/x\\-1/x&x+d/x\end{pmatrix},
 \qquad w=\binom{-1/x}{-x+d/x}.
$$
In particular $\det\lambda=-D/e$. The unperturbed quotient is $4g_3=dx^2+B\,d\Omega_2^2$ and the background Hopf connection is $\mu\,d\phi/2$. Keep degree four, $L=20$. A dot denotes $y\partial_y=t(1-t)\partial_t$. Write $v$ for the [balanced vector](../../axes_transfer.md#the-two-local-solution-spaces) of the $3\times3$ matrices $Y,P$. Undo the constant balancing conjugation before applying the formulas here. Write $X=S^{-1}YS$, with $S,Z$ and the radial equations as in [the compact system](../../../response.md#compact-radial-system). Set $h=S^{-T}H S^{-1}$ for the Maison matrix $H$ of the seed.

The first four interface rows are $\operatorname{tr}Y$ and the three independent entries of $hY-Y^Th$. They vanish on physical data. The other rows use the following reconstruction, suppressing the harmonic in the scalar entries and writing $\ell_D=\delta\log D$:
$$
 \begin{aligned}
 \delta\lambda &=\lambda(X_{1:2,1:2}+X_{1:2,3}w^T),&
 \delta w &=D\lambda X_{1:2,3},&
 \ell_D &=w^T X_{1:2,3}-X_{33},\\
 \dot k &=-\tfrac12\operatorname{tr}(ZY),&
 k &=\frac{2B'k'+Bk''+6x\ell_D}{L-2},\\
 \mathbf a &=-\frac{x}{2L}\lambda^{-1}
     \left(\delta w'-(\ell_D-k)w'+\delta\lambda_{:,2}/x\right).
 \end{aligned} \tag{2}
$$
Primes are $y$ derivatives. Here $k$ is the fractional perturbation of the angular block of $4g_3$ in polar gauge. The connection perturbation is $\mathbf a *_2 dP_4$ up to exact terms. To obtain (2), use the matrix Schur identities and mixed Ricci equation of [matching §2](../../../matching.md#2-background-and-harmonic-gauge). The angular trace gives $Lk-(Bk)''=-6x(k-\ell_D)$, where $B''=6x+2$. The radial twist relation gives the last equation by $d *_2 dP_4=-L P_4\,d{\rm vol}_2$. These are necessary equations. We need no converse reconstruction theorem.

In polar gauge allow a relative graph height $yrP_4$ on the seed wall, outer graph minus inner. Use
$$
 C_y=\begin{pmatrix}1/y&0\\1/((s^2+d)y)&1\end{pmatrix}.
$$
For the **difference** of the two field vectors, the six induced-metric equations are the upper triangular entries of the symmetric block below, the scalar in the middle, and both connection entries on the right:
$$
 C_y^T(\delta\lambda+yr\lambda')C_y=0,\qquad
 k+(2+t)r=0,\qquad C_y^{-1}\mathbf a=0. \tag{3}
$$
Indeed the first block matches the Killing Gram matrix. Its determinant matches the factor $D$ including graph displacement. Thus the angular metric on the reduced sphere matches in $g_3$, which supplies $k+yB'r/B$. In this gauge the trace-free angular perturbation vanishes on each side. A relative angular gradient relabeling must therefore have zero degree-four coefficient since the trace-free Hessian of $P_4$ is nonzero. An axial reparameterization changes the background connection by an exact form in axisymmetry, as do fibre translations. The background connection has no radial dependence. Constant tilts or rescalings of time contribute only degrees zero and one at first order, as in [matching §3](../../../matching.md#3-smoothness-at-the-degenerate-horizon). Thus the coexact connection components in (3) agree. Pullbacks of the constant seed trace by angular reparameterizations make no contribution to its jump.

Set $U=1+(t+y/x)/2$. The last row of the wall map is
$$
 \mathcal K=\dot k-\tfrac12\dot\ell_D+\tfrac12 U\ell_D+
              \left(\dot U+\tfrac12(t-y/x)U+\frac{L}{y+c}\right)r. \tag{4}
$$
The physical trace variation is $2\sqrt{(y+c)/x}\,\mathcal K$. To see this, at constant $y$ the background induced density is proportional to $B/\sqrt D$, the normal is $2\sqrt D\,\partial_y$ and $U$ is the log-density derivative with respect to $\log y$. Its density variation is $k-\ell_D/2$ in logarithmic units. The angular trace-free Ricci equation kills the $xx$ variation of $4g_3$, giving the lapse contribution $U\ell_D/2$. Moving the graph contributes $yrK_0'$ and $-\Delta_{\rm wall}(yrP_4/(2\sqrt D))$ with $\Delta_{\rm wall} P_4=-4DL P_4/B$. After extracting the common factor these give exactly the three terms multiplying $r$.

[wall.py](wall.py) builds the rational $11\times19$ matrix on $(v,r)$ for (2)–(4), using the homogeneous radial system for derivatives. The coefficients extend to $y=0$ after cancellations. The full system used for the transfer deliberately contains extra nonphysical solutions. Imposing four algebraic restrictions at the interface only enlarges the class of candidates relative to enforcing all physical equations everywhere.

## 2. Computing the forced scalar

Write $v_H(t)$ for the smooth horizon solution with $(Y_H(0))_{22}=-2$. On the homogeneous linear problem the inner vector is $\alpha v_H$ with $\alpha=\tau/105$ at first order by the [Hopf coefficient calculation](../quadratic.md#3-applying-the-estimate-to-a-finite-difference). At the outer end take the nine-dimensional space of solutions smooth and zero at $t=1$ of the enlarged necessary system. Its analytic Taylor construction, including the three resonant orders, is given in the [transfer proof](../../axes_transfer.md). Let $K(t)$ be any matrix of basis columns for this space evaluated at $t$.

Insert
$$
                 v=K(b)\xi-v_H(b)
$$
in the first ten wall rows, solving for nine amplitudes $\xi$ and the scalar $r$. The matrix is invertible throughout the indicated range by §3. Apply (4) to that solution, multiply by $2\sqrt{(y+c)/x}/105$, and call the answer $a(b)$. This eliminates all the free outer amplitudes. It does not assume that the exterior perturbation is a multiple of the explicit regular horizon solution.

| Seed depth | $a(b)$ rounded |
|---:|---:|
| 3 | −0.085076217540 |
| 4 | −0.091477777760 |
| 5 | −0.093869775844 |
| 6 | −0.094754591999 |
| 6.75 | −0.095026810052 |
| 7 | −0.095080746030 |
| 7.20 | −0.095115173730 |
| 8 | −0.095200818744 |
| 9 | −0.095245002828 |
| Infinite depth limit | **−0.095270719857** |

The [interval code](response_bound.py) computes the table with ball arithmetic. The sign on the **continuum** of depths follows separately from a graph estimate.

## 3. Certificate for a continuous range of cuts

Let $H_0,H_1,H_2$ denote the balanced $18\times18$ matrices in
$$
 t(1-t)v'=(H_0+tH_1+t^2H_2)v.
$$
Here the prime is with respect to $t$. The checker verifies row-sum norms below $12,14,4$ respectively. It uses the previous [outer series certificate](../../axes_transfer.py) at $1/2$, through order 410. From there it halves $t$ five times to $a_*=1/64$. For a step $t=a(1-h)$, $a,h\le1/2$, put
$$
 D_0=H_0+aH_1+a^2H_2,\quad E_0=aH_1+2a^2H_2,\quad F_0=a^2H_2 .
$$
The coefficients of $v=\sum v_j h^j$ obey
$$
 (j+1)(1-a)v_{j+1}=
 ((1-2a)jI-D_0)v_j+((j-1)aI+E_0)v_{j-1}-F_0v_{j-2}.
$$
Use zeros at negative indices. The norms of $D_0,E_0,F_0$ are at most $20,9,1$. For $j\ge270$ the next weighted coefficient is bounded by $3/4$ times the maximum of the previous three, since
$$
 \frac{j(1-3a/2)+24.75}{2(j+1)(1-a)}<3/4 .
$$
Thus nine times the last triple maximum bounds the tail. For the inner solution the [endpoint recursion](../../axes_transfer.md#the-two-local-solution-spaces) contracts by at most $1/8$ from order 25 at $t\le1/64$, since $((j+13)/64+4/4096)/(j-12)<1/8$. The remainder is bounded by $2/7$ times the last pair maximum.

Choose a real eigenbasis $U_0$ of $H_0$ with the nine negative directions first, then the nine nonnegative directions. This uses exact polynomial projectors evaluated with balls, column normalization and an invertibility check. Write the eigenvalues as $-1-p_j$ and $p_i$ with $p_i\ge0$. Put
$$
 \begin{pmatrix}A&B_1\\ C_1&D_1\end{pmatrix}
   = U_0^{-1}(H_0+H_1+tH_2)U_0/(1-t).
$$
At $a_*$ the upper nine rows of the outer solution matrix in this basis are invertible. Normalize the outer space as the graph $K(t)=U_0\binom{I}{G(t)}$. Its matrix satisfies
$$
 t G'_{ij}=(1+p_i+p_j)G_{ij}+t\,F_{ij},\qquad
 F=C_1+D_1 G-G(A+B_1G).
$$
Integration toward smaller $t$ with $\nu=1+p_i+p_j$ expresses each entry as a convex combination of its starting value and the values $-uF_{ij}(u)/\nu$ for $t\le u\le a_*$. Indeed the starting weight is $(t/a_*)^\nu$ and the other weights are $\nu(t/u)^\nu du/u$. The **compare** routine finds a box strictly containing these values when $F$ is evaluated on that box. First exit is impossible. This proves bounded continuation throughout $0<t\le a_*$ and $G(t)\to0$ by the integral formula. The latter also justifies the limiting slope in the table.

The code clears positive denominators one row at a time. It introduces the scaled scalar output as an eleventh unknown. On each of 64 equal intervals it left-multiplies the equations by an approximate inverse evaluated at the center, **before** substituting the interval graph and radial variable. For the resulting fixed-point equation $u=d+Pu$ it checks strict inclusion $d+P\mathcal B\subset{\rm int}\,\mathcal B$ for a finite box. This implies contraction in the weighted maximum norm using the half-widths of $\mathcal B$, since the sum of the absolute row contributions to the radius is strictly smaller than the corresponding half-width. It proves both invertibility and the claimed enclosure. The union gives $-0.097787<a(b)<-0.081663$ with the last digits rounded outward. The looser bounds in (1) are used in the theorem.

## 4. Nonlinear error estimate

The following hypotheses specify one strong topology in which (1) holds. They are assumptions on candidate pieces, not consequences of small $\tau$ alone. No differentiability in a family parameter is assumed.

**Fixed cut.** For $b$ fixed, use the two sets of factored fields, smoothness and sufficiently large finite $C^k$ norms of [the quadratic estimate](../quadratic.md#2-which-exterior-norm-is-meant). End the two charts at the timelike wall, extending the outer chart over the extra compact radial interval as needed. Require the pieces to be smooth up to the cut, with compatible torus labels, $C^k$ small graph and coordinate identifications there and equality of the induced metrics. Include the connections in regular patches and full five-dimensional metrics on compact neighborhoods of the cut, using one-sided derivatives. Call the common deviation bound $\delta$, including $|\tau|$. These hypotheses allow distinct normal derivatives. A compact outer segment may be covered by overlapping close stationary charts as in the earlier estimate.

**Uniform formulation for deep cuts.** The following more precise scaled version keeps the constants uniform as $b\downarrow0$. Write $y_b=cb/(1-b)$. Require the following bounds, with the factored determinants uniformly nondegenerate and all fields smooth in regular axis patches.

* Use the preceding horizon bounds on $0\le t\le b$ in the coordinate $t/b$, with the usual powers of $y$ removed. Use the preceding round-end and compact-chart bounds on $a_*\le t\le1$. Use the inner reduction frame adapted to the horizon and the outer nonrotating frame at infinity. In the intervening region one can use a corotating constant frame, joined near $a_*$ on a fixed compact overlap.
* At any scale $y_0$ on $b\le t\le a_*$ use $\widetilde y=y/y_0$, rescale the corotating time direction by $1/y_0$, and compare to the seed in a fixed factor-of-two radial range around $y_0$, clipped at the ends. Use the corresponding $C^k$ deviations $e(t)$, including all scaled jets at the central point. More explicitly the reduced fields here are $C_{y_0}^T\lambda C_{y_0}$, $C_{y_0}^T(w-w_H)/y_0$, $D/y_0^2$, $g_3/y_0^2$ pulled back in $\widetilde y$, and $C_{y_0}^{-1}$ times the connection. Here $w_H$ is the constant background horizon twist, with additive constants chosen once in the intervening chart. These are the scale changes induced by the frozen triangular frame, up to the fixed time normalization. Use a single compatible radial chart and Killing frame on that interval.
* At the wall one can straighten the graphs beforehand. Assume the two identifications, including any remaining constant frame changes, are $C^k$ close to the seed in the $y_b$-scaled charts. Include the corresponding five-dimensional metrics and connections there. The degree-four relative graph in (3) can still arise from the separate linear polar gauge transformations.
* Let $\delta$ bound all these deviations including $\sup e(t)$ and $|\tau|$. Take
$$
 \mathcal E=\delta^2+\int_b^{a_*}e(t)^2\,\frac{dt}{t}.
$$
Thus a uniform pointwise bound alone costs at most a logarithm of the depth ratio. The constants in (1) refer to fixed regular patches and sufficiently high $k$, for sufficiently small $\delta$.

**Proof of the error estimate.** In each piece apply the *linear* degree-four extraction to its finite difference from the seed as in [the defect calculation](../quadratic.md#3-applying-the-estimate-to-a-finite-difference). In the resulting first-order system the defect is a finite linear differential combination of the linearized equation residuals. The actual nonlinear equations vanish. Taylor's formula therefore makes these residuals quadratic after regularization. The same elimination gives (2) up to a quadratic error. In particular the trace-free angular row controls the omitted $xx$ coefficient, the mixed row controls $\dot k$, and one derivative of that row suffices for the eliminated $k''$ in the angular trace. The twist equation gives the connection row. On each scaled annulus the operations have bounded coefficients independently of $y_0$, since the seed in the scaled variables is regular away from $\widetilde y=0$ and has a nondegenerate throat limit. The map to $Y,P$ is likewise bounded there, using $S(y)S(y_0)^{-1}=\operatorname{diag}(\widetilde y,1,1/\widetilde y)$. This gives defect $O(e(t)^2)$ on the intervening region. Matching after linear gauge fixing gives (3) with errors $O(\delta^2)$ by Taylor expansion of the common induced data. Equation (4) has the same accuracy because it uses only finite jets and the normalized graph displacement. The scalar trace of the background is constant over the angular section, so angular shifts of the labels change the perturbed moment only at quadratic order.

At the two singular ends the argument of [the forced endpoint estimate](../quadratic.md#1-an-estimate-with-forcing) gives $O(\delta^2)$ errors in the homogeneous data at the respective finite endpoints. In detail, clear finite radial poles in the eliminated residual, take $C^{N+4}$ estimates on the product if $N$ powers were used, and divide back by Taylor's integral remainder using the smoothness of the extracted vector. This gives a $C^4$ defect estimate with $k$ sufficiently large. For the inner interval one uses $u=t/b$ throughout. The scaled seed with $y_0=y_b$ is regular after factoring the horizon powers, uniformly including $b=0$ as a limiting system. The radial operator becomes $u(1-bu)\partial_u$. Its Taylor equations have unchanged diagonal matrices $jI-H_0$ and bounded lower blocks. The normalization by $Y_{22}(0)$ fixes the only zero mode. Subtract the corrected homogeneous solution and the degree-three error polynomial, then divide the remainder by $u^4$. In $\log u$ the resulting constant matrix $H_0-4I$ is strictly stable with uniformly integrable coefficient perturbation. This proves
$$
 v_{\rm in}(b)=(\tau/105)\,v_H(b)+O(\delta^2).
$$
The outer resonant jets are projected jointly as in the cited estimate. They give distance $O(\delta^2)$ to the homogeneous outer space at $1/2$, and hence at $a_*$ by ordinary propagation on a fixed compact interval. Coordinate changes on that interval affect the degree-four vector by $O(\delta^2)$ because the uniquely fixed polar gauge removes base Lie derivatives and the rigid Killing changes have no linear degree-four term.

It remains to propagate **distance to a space** down a possibly long throat. In the basis $U_0$ write the actual outer vector as $(v_-,v_+)$. Put $w=v_+-Gv_-$, and use $\ell=\log(a_*/t)$. The Riccati equation cancels the growing directions exactly, leaving
$$
 \frac{dw}{d\ell}=
 \left[-\operatorname{diag}(p_i)-t(D_1-G B_1)\right]w+O(e(t)^2).
$$
The diagonal forward exponential has norm at most one. All other matrix terms have uniformly bounded integral since $G$ is bounded and $\int_0^\infty t\,d\ell=a_*$. Grönwall gives $w(b)=O(\mathcal E)$. Thus the actual outer vector equals $K(b)\xi+O(\mathcal E)$ for some amplitudes. All rational interface coefficients are bounded down to $y=0$. The uniformly invertible wall solve in §3 now proves (1).

## Verification and scope

Run **python3 -B response_bound.py** with SymPy and python-flint, leaving assertions enabled. It checks the homogeneous coefficient bound, including both series tails, the graph enclosure and the linear solves. The geometry and Taylor remainder argument are written mathematics outside Lean. The coefficient calculation alone supplies no explicit bound on $C$ or the allowed size of $\delta$.
