# A biaxial growing mode of extremal equal-spin Kerr–AdS₅

**Computer-assisted existence result · 14 December 2026 · Lean verification updated 15 December 2026**

Read the [short paper](../../../output/pdf/PC-3461-Kerr-instability.pdf), its [source](../../../output/pdf/PC-3461-Kerr-instability.tex) and the [comparison with prior work](literature.md). The [Lean guide](../../../lean/EVANS.md) covers the exterior proof and the separate near-horizon eigenvalue calculation. This example concerns Kerr. It leaves nonlinear stability and the fate of the non-Kerr candidates open.

Set the AdS radius to one. On the exact equal-spin extremal Kerr–AdS₅ exterior with $s=r_+^2=7/5$, the linearized vacuum Einstein equations admit a real, non-gauge perturbation proportional to $e^{\sigma T}$, invariant under both rotations, in base angular degree $j=2$. It is smooth up to the future horizon from the exterior in ingoing coordinates and normalizable with the round conformal boundary metric held fixed. In the nonrotating boundary clock,
$$
 0.00282020163615369383 < \sigma < 0.00282020163615369385 .
$$
Thus $\omega=i\sigma$ in the $e^{-i\omega T}$ convention. The amplitude grows by a factor of $e$ in approximately $354.585$ AdS time units.

The proof below uses a continuous **real** matching determinant. It bounds the errors of solving the continuum ODE, including at the two singular ends. It requires neither spectral completeness nor a general theorem about evolution from arbitrary AdS initial data. It proves existence of at least one root. Simplicity, uniqueness, nonlinear behavior and extension of this proof to deformed exteriors are open here.

The [Lean formalization](../../../lean/EVANS.md) proves [equivalence with all 25 linearized Einstein components](../../../lean/EvansFiveCoordinates.lean) for the biaxial radial ansatz. [`kerr_mode_instability`](../../../lean/EvansKerrInstability.lean) gives one [smoothly joined field](../../../lean/EvansExteriorVerified.lean) satisfying the linearized equations throughout the exterior, including the region where the gauge varies. Its ingoing pullback is smooth up to the future horizon from outside. Its conformal variation has a smooth, nonzero coefficient at order $R^{-4}$ with the source fixed. The proof covers both polar disks and excludes all $C^1$ generators with the physical angular periods on a full angular collar. The statements use explicit coordinate charts and reflecting Dirichlet data. No independent flux calculation or general evolution theorem is claimed. This work has not been externally refereed.

## How to reproduce it

Run in this directory with SymPy and python-flint. The recorded run used SymPy 1.14 and python-flint 0.6.0. Keep assertions enabled.

~~~sh
python3 -B exact.py
python3 -B evans.py
~~~

* [exact.py](exact.py) regenerates every coefficient in memory from [reduce.py](reduce.py), checks the two stored integer lists [coeffs.py](coeffs.py) and [junction.py](junction.py), and proves the endpoint matrix identities at symbolic frequency. See the [recorded algebra checks](exact.txt).
* [evans.py](evans.py) uses those integers and 448-bit Arb balls to enclose both determinants. The [recorded signs](signs.txt) include endpoint error diagnostics. Pass `--verbose` for every ordinary transfer interval. Floats choose step lengths and format diagnostics. Each chosen step is enclosed in ball arithmetic and the last step ends at the exact matching point.
* [lean_boxes.py](lean_boxes.py) checks uniform contraction budgets and repeats both transfers with the wider starting errors from the [Lean bounds](../../../lean/EvansCollars.lean). It checks all 450 entries before taking determinants. [check_lean_horizon.py](check_lean_horizon.py) and [check_lean_junction.py](check_lean_junction.py) compare the Lean inputs to the symbolic calculation. These Python checks run outside the Lean kernel.
* [check_einstein_velocity.py](check_einstein_velocity.py) tests the angular Ricci projection and both radial blocks. [lean_arb.py](lean_arb.py) compares 13,600 scaled coefficients and 36 denominator coefficients against the solver at symbolic frequency. See the [symbolic results](../../../lean/results/evans-tables.txt).
* [check_lean_trials.py](check_lean_trials.py) evaluates the trial recurrences with 640-bit ball arithmetic using the Lean coefficient tables. The [recorded run](../../../lean/results/evans-trials.txt) checks all 20 residual bounds and 400 starting entries outside Lean. See the [reproduction instructions](../../../lean/EVANS.md#reproduction) for the separate kernel replay.
* The proof uses no input numerical background, frequency eigenvector or angular or radial grid from the earlier [frequency search](../qnm_axis/README.md). That search guided the choice of sector and rate. An [independent reduction](../kerr_master/README.md) with ten physical variables refined the bracket location. Its [algebra comparison](../kerr_master/crosscheck.py) checks the two derivations after the calculations.
* The [compact negative-energy data](../kerr_variation/README.md) provide an independent variational test. The resulting [conditional growth inequality](../kerr_admissibility/growth.md) does not enter this proof. A [separate audit](../kerr_admissibility/README.md) addresses gauge modes in the earlier Lorenz formulation.

## 1. Exterior and harmonics

We use the equal-spin metric of [Cardoso et al., equations (7.1)–(7.3)](https://arxiv.org/pdf/1312.5323#page=35) in a corotating Hopf chart. In the variables of that paper the mass parameter $r_M^2=2s(1+s)^2$ and spin parameter is $s\Omega_H/(1+s)$. Put
$$
 \Omega_H^2=19/14,\quad \tau=\Omega_H T,\quad
 x=r^2,\quad y=x-s,\quad u=\log y,\quad a=x+1+2s,\quad
 D=x^2+s^2(1+2s).
$$
Write $v=1-\mu^2$, $\eta=d\psi+\mu\,d\phi/2$, $\theta^0=(y/x)d\tau$,
$\theta^1=\eta+[(x^2-s^2)/D]\,d\tau$. The nonrotating Hopf angle is $\psi+\tau$. Then
$$
 g=N^2du^2+\gamma,\quad N^2=\frac{x}{4a},\qquad
 \gamma=x\left[-A(\theta^0)^2+b(\theta^1)^2+
 \tfrac14(d\mu^2/v+v\,d\phi^2)\right],\quad
 A=\frac{xa}{\Omega_H^2D},\quad b=\frac D{x^2}.
$$
Here $N$ is the lapse of the **radial** foliation. Define $\lambda=\sigma/\Omega_H$. Corotation does not shift the frequency in the neutral sector.

Use radial gauge $h_{u\alpha}=0$ on each side of the junction. Expand the tangential part as $h=x e^{\lambda\tau}\mathcal H(Q)$ in the coframe $(\theta^0,\theta^1,d\mu,d\phi)$. With $Y=(3\mu^2-1)/2$, $G=3\mu$ and $J=3/2$, the independent components are
$$
\begin{aligned}
 (\mathcal H_{00},\mathcal H_{01},\mathcal H_{11})&=Y(Q_0,Q_1,Q_4),\\
 (\mathcal H_{02},\mathcal H_{03},\mathcal H_{12},\mathcal H_{13})
   &= G(Q_2,vQ_3,Q_5,vQ_6),\\
 (\mathcal H_{22},\mathcal H_{23},\mathcal H_{33})
   &=(YQ_7/v+JQ_8,\ JvQ_9,\ vYQ_7-Jv^2Q_8).
\end{aligned}
$$
These are the scalar, gradient, dual gradient, round base metric and trace-free Hessian harmonics and their rotations. In particular $d\mu$ and $v\,d\phi$ are globally smooth base one-forms. The apparently singular trace combination is the round base metric. The forms lift smoothly through the Hopf projection with the two phases $\psi\pm\phi/2$ of period $2\pi$. The intrinsic Ricci calculation extracts the coefficients at $\mu=1/2$ and substitutes them back at **symbolic** $\mu$ to verify all components identically. The trace and divergence tests at infinity and the gauge jet at the junction are also checked at symbolic latitude.

## 2. Radial equations and propagation of the constraints

Dots denote $d/du$. All derivatives of tensors in this paragraph are taken in the coordinate basis before moving to the coframe. Put $U=\gamma^{-1}\dot\gamma$ and let $\mathcal R$ denote the intrinsic Ricci tensor of $\gamma$. The Gauss constraint variation is
$$
 H=\delta\left(R[\gamma]-\frac{(\operatorname{tr}U)^2-\operatorname{tr}(U^2)}{4N^2}\right).
$$
For $F=\delta(\operatorname{Ric}+4g)$ integrate $F_{ij}=(H/6)\gamma_{ij}$ for tangential $i,j$. The Gauss identity gives $H=\operatorname{tr}_\gamma F_{ij}-F_{nn}$ with unit spacelike normal $n$. Thus the linearized Einstein tensor including the cosmological term, $E=F-g\,\operatorname{tr}_g F/2$, has $E_{ij}=0$ and $E_{nn}=-H/2$. Explicitly the tangential equations are
$$
\begin{aligned}
 \ddot h={}&2N^2(\delta\mathcal R+4h-H\gamma/6)
 -\tfrac12\operatorname{tr}(\delta U)\dot\gamma
 +(\dot N/N-\operatorname{tr}U/2)\dot h\\
 &+\dot h U+U^t\dot h-U^t h U,\qquad
 \delta U=\gamma^{-1}(\dot h-hU).
\end{aligned}
$$
The intrinsic variation in [reduce.py](reduce.py) differentiates the Christoffel symbols, using $\partial_{\theta^0}=\lambda x/y$ for the dual time vector on neutral fields. The moving coframe contributes $\dot\theta^0=(1-y/x)\theta^0$ and $\dot\theta^1=x[(x^2-s^2)/D]'\theta^0$, where the prime is $d/dy$. The resulting system is
$$
 \ddot Q=C(y)Q+B(y)\dot Q,\qquad
 [C\ B]=\frac{\text{polynomial matrix}}{
 y^2(5y+7)^5(5y+26)^2(125y^2+350y+1176)^4}
$$
up to a constant common scaling. There are no interior poles.

The linearized Bianchi identity first gives $\partial_u(N\sqrt{|\gamma|}\,E^u{}_i)=0$ because $N$ depends only on $u$ and $E_{ij}=0$. Once these four constants vanish it gives $\partial_u(\sqrt{|\gamma|}\,E_{nn})=0$. At the horizon the ingoing exponential on stationary slices kills all powers. At infinity the normalizable mixed variation is $y^{-2}S_0+O(y^{-3})$, with $S_0$ trace free and divergence free on the boundary. Here $U=I+O(y^{-1})$ and $\delta U=-2y^{-2}S_0+O(y^{-3})$. The variation of the intrinsic scalar curvature is $O(y^{-3})$. The leading terms of the Hamiltonian and Codazzi constraints vanish by trace and divergence respectively, so the residuals are $O(y^{-3})$ against $\sqrt{|\gamma|}=O(y^2)$. Thus **each constructed column solves all the linearized Einstein equations**.

## 3. The two sets of admissible data

### Future horizon

The exact advanced time in the $\tau$ units has $d\tau_{\rm in}=d\tau+f(y)dy$ with
$$
 f(y)=\frac{\Omega_H\sqrt{xD}}{2ay^2},\qquad
 \lambda f(y)=k/y^2+\beta/y+O(1),\qquad
 k=\lambda\sqrt{2793/16900},\quad \beta=685k/2184 .
$$
Set $d\psi_{\rm in}=d\psi-[(x^2-s^2)/D]f(y)dy$. This leaves $\theta^1$ regular. It cancels the background radial pole and gives a positive advanced cross term. Take
$$
 p(y)=e^{-k/y}y^\beta,\qquad
 V=\frac1{p(y)}
 \begin{pmatrix}Q\\ y\dot Q/(k+y)\end{pmatrix}.
$$
Then $e^{\lambda\tau}p(y)$ equals $e^{\lambda\tau_{\rm in}}$ times a nonvanishing smooth factor. The transformed equation is $y^2 V'=M(y)V$ with
$$
 M=\begin{pmatrix}
 -(k+\beta y)I & (k+y)I\\
 y^2 C/(k+y) & yB+[yk/(k+y)-k-\beta y]I
 \end{pmatrix}.
$$
It is analytic at zero. In the following $M_j$ are power series coefficients. Define
$$
 L=I+M_0/k,\quad Z=L^4,\quad P=Z(I+L)/2,\quad
 W=\big[(I-Z)(I+L+L^2+L^3)+(Z-P)/2\big]/k .
$$
The exact checks give $L^6=L^4$, $P^2=P$, $\operatorname{tr}P=5$, and $PM_1P=0$. Thus $P$ projects onto $\ker M_0$ and $W$ inverts $-M_0$ on its complement and vanishes on the kernel. The principal minor of $P$ on zero-based rows $4,5,6,8,9$ is $1/48$. Take those five columns for $V(0)$.

For the formal expansion $V=\sum c_n y^n$, at degree $n\ge1$ solve
$$
 -M_0c_n=\sum_{j=1}^n M_j c_{n-j}-(n-1)c_{n-1}.
$$
First use $W$ on the right to find $(I-P)c_n$. Projection of the **next** equation determines $nPc_n$ uniquely, since $PM_1P=0$. The first solvability condition is the same identity. The implementation clears the positive denominator before doing these operations. Section 4 constructs the actual solution with these asymptotics, without assuming convergence of this series.

The first four rows of $P$ vanish. Row zero of $WM_1P$ also vanishes, identically in frequency. Consequently the extracted $Q_0/p$ is $O(y^2)$ and the three $Q_i/p$ for $i=1,2,3$ are $O(y)$. These cancel respectively two and one factors of the simple pole of $\theta^0$ in the ingoing chart. All other coframe factors are regular. This gives smooth ingoing metric data with the five independent spatial trace-free leading amplitudes.

### Conformal infinity

Use $z=1/y$ and $V=z^{-2}(Q,\dot Q)^t$. Then
$$
 z V'=M(z)V,\qquad
 M(z)=-2I-\begin{pmatrix}0&I\\ C(1/z)&B(1/z)\end{pmatrix},\qquad
 M_0=\begin{pmatrix}-2I&-I\\0&0\end{pmatrix}.
$$
Take $V(0)=(q,-2q)^t$ with $\mathcal H(q)$ transverse and traceless in the limiting boundary coframe, including the time factor. In the order used in the code the trace and four divergence conditions have minor $4617/28$ in columns $0,2,5,8,9$. Assign the other five components the standard basis. The series recursion uses $(nI-M_0)^{-1}=(I+M_0/(n+2))/n$ for every $n\ge1$. This produces the normalizable response $h_{ij}=O(1/y)$ with fixed conformal metric. Indeed the compactified metric variation starts at fourth order in $1/r$. The radial gauge fixes the radial metric in this region, so the same background change of radial coordinate puts it in Fefferman–Graham form.

## 4. Error bounds for actual solutions

The code makes a constant diagonal change $V=S\widetilde V$ on each side for scaling. It uses the products of coframe weights $(1,2,1/2,1/2)$ at the inner end and $(1,1,1/2,1/2)$ at the outer end, repeated for the second block. The trace and both base shears have the same weight. These invertible similarities preserve all the algebraic identities used above. Norms below are maximum absolute row sums.

### Singular ends

In the scaled coordinates clear denominators to write $M=B(t)/f(t)$, reusing the letters here for polynomials, with $f(0)=1$ and nonnegative coefficients. Set $t=y/v_*$ or $z/v_*$ on $[0,1]$, with $v_*=8\cdot10^{-6}$ or $1/16$, respectively. Include this substitution in $B,f$. The differential operator is $\mathcal D=v_*t^2\partial_t$ or $t\partial_t$. For the degree-$d$ polynomial $T$ obtained by the recursion let
$$
 R=BT-f\mathcal D T,\qquad
 \rho=\sum_{j>d}\|R_j\|,\qquad \eta_*=\sum_{j\ge1}\|B_j-f_j M_0\|.
$$
The omitted coefficients of $R$ vanish by construction. All higher coefficients are included. At either end, $\|\exp(M_0 w)\|\le K$ for $w\ge0$. For the inner end use
$$
 K=\|P\|+\|Z-P\|+\sum_{j=0}^3\|L^j(I-Z)\|.
$$
Indeed $L$ has eigenvalues $1,-1$ on $Z$ and is nilpotent of index at most four on $I-Z$. Each $e^{-kw}(kw)^j/j!$ is at most one. At infinity take $K=\|I+M_0/2\|+\|M_0/2\|$.

The remainder $e=\widetilde V-T$ solves
$$
 (\mathcal D-M_0)e=[(B-fM_0)e+R]/f .
$$
In the inner case invert the left side by integration from zero with kernel
$\exp[M_0(1/r-1/t)/v_*]\,dr/(v_*r^2)$ for $0<r<t$. In the outer case the kernel is $\exp[M_0\log(t/r)]\,dr/r$. In the norm $\sup_{0<t\le1}\|e(t)\|/t^d$, the first map from a forcing bounded by $C t^{d+1}$ has bound $KC/(dv_*)$ and the second has bound at most $KC/d$. Since $f\ge1$, the contraction bound for the norm of the remainder is
$$
 \frac{\rho}{d\,b_*/K-\eta_*},\qquad
 b_*=v_*\text{ at the horizon},\qquad b_*=1\text{ at infinity}.
$$
The code verifies positive denominators, using $d=130$ and $116$. The endpoint remainder bounds are below $1.1\cdot10^{-49}$ and $1.7\cdot10^{-55}$ respectively for both frequencies.

This also gives existence and continuity throughout the interval between the rates. There $k$ stays positive, $K$ and $\eta_*$ are bounded, and we may choose arbitrarily large $d$ uniformly. The integral maps are continuous in frequency, with uniformly bounded kernels after the indicated weights. In the inner semigroup the exponential-polynomial factors are uniformly continuous in $k$ even over $w\ge0$ on compact positive $k$ intervals. Solutions built with larger degrees coincide by uniqueness in the smaller weighted space, since their differences vanish at zero and the homogeneous propagators are bounded. Thus the solution has asymptotics to all orders. Differentiating the remainder equation costs at most two powers per derivative at the inner end, giving smooth one-sided limits of every derivative. This justifies the horizon cancellations in Section 3.

### Ordinary intervals

For each step from $x_0$ to $x_0+h$ in the relevant argument $y$ or $z$, substitute $x_0+ht$ and write the fundamental matrix equation $g(t)Y'=A(t)Y$, $Y(0)=I$, with $g(0)=1$. Both coefficients are polynomials and $g\ge1$ by positivity of its coefficients. For the Taylor polynomial $T$ of degree $d$, the residual $AT-gT'$ has vanishing coefficients below degree $d$. Write the full remaining polynomial as $\sum_{i>d}r_i t^{i-1}$. Variation of constants and Gronwall bound the endpoint error by
$$
 \|Y(1)-T(1)\|
 \le \exp\left(\sum_j\|A_j\|\right)
       \sum_{i>d}\frac{\|r_i\|}{i}.
$$
The implementation enlarges every entry by that amount. The interval matrix products are evaluated in a balanced tree in radial order. At the matching point $y=z=1$, undo $S$ and the inner momentum scaling. The common positive factor $p(1)$ in all five inner columns can be omitted.

## 5. Matching in the physical space

Work at $y=1$ with 20 entries $(Q,\dot Q)$. Denote the five inner and five outer columns by $X,Y$. Both have rank five by the independent leading data and ordinary uniqueness away from the ends. Let $G$ have five columns from Lie derivatives by residual radial gauge displacements $\xi=U_*\,\partial_u+V_*$. The gauge equations are
$$
 \partial_u(NU_*)=0,\qquad \dot V_*=-N^2\gamma^{-1}d_{\rm tan}U_* .
$$
Use arbitrary values at the match with $U_*=a_0Y_2$, $Y_2=(3\mu^2-1)/2$, and
$$
 V_*=(a_1Y_2,\ a_2Y_2-\mu a_4\,3\mu/2,\ a_3v\,3\mu,\ a_4\,3\mu)
$$
in $(\tau,\psi,\mu,\phi)$ coordinates, all with the same exponential. The tangential variation is $U_*\dot\gamma+\mathcal L_{V_*}\gamma$. Its derivative uses the two equations above. The minor of $G$ in rows $0,2,5,6,9$ equals $36782585/54205632$.

All 15 columns satisfy the constraints. To test a linear combination for zero, retain all of $Q$ and drop entries $0,1,2,5,9$ of $\dot Q$. Indeed when $Q=0$ the only remaining constraint terms are, up to nonzero factors,
$$
 \nabla_j B^j{}_i,\quad \operatorname{tr}(U B),\qquad
 B=T-I\operatorname{tr}T,\qquad T=\gamma^{-1}\dot h.
$$
The determinant of these five expressions in the dropped variables at $\mu=1/2$, after suppressing the time factor, is $87723/7688$. Both minors are constant in $\lambda$. Thus vanishing of the retained entries implies vanishing of the entire jet. There is no frequency-dependent pivot or change of orientation in this test.

**Gauge exclusion.** A torus-invariant pure gauge can always use a torus-averaged generator. No time separation of that generator is required. On either end radial gauge forces the two displacement equations above. The fibre component of a Lie derivative is
$$
 h_{\psi\psi}=y(1-s^2(1+2s)/x^2)U_* .
$$
At the horizon this coefficient has a simple zero and at infinity it grows like $y$. The decay of our data at either end forces $NU_*=0$, hence $V_*$ is independent of $u$. At the inner end its tangential Lie derivative is rational in $y$ at each fixed angular position and time. Decay faster than every power makes it identically zero. At infinity it must annihilate the limiting boundary metric. In nonrotating coordinates any Killing field of the round Einstein cylinder is time independent. Indeed its time component is independent of time and the spatial part is Killing at every time. The mixed equations make the time derivative of that spatial part the gradient of the time component. A Killing gradient on the compact sphere is zero. Hence the bulk Lie derivative is stationary and cannot be a nonzero perturbation proportional to $e^{\sigma T}$.

Consequently neither end plane intersects the gauge plane nontrivially. A dependence of the 15 columns must involve both ends and gives matching physical data. To see that a global smooth perturbation results, extend the intervening gauge generator over a small neighborhood of the match by its radial equations. Equality of the corrected jets implies equality on that neighborhood by ordinary uniqueness. Multiply the generator by a radial cutoff equal to one near the match and zero closer to the end, and add its Lie derivative on that side. This preserves the Einstein equations, leaves both end conditions unchanged and glues the tensors smoothly. The gauge exclusion on either untouched end rules out a globally pure gauge.

## 6. The sign test

Let $\Delta(\sigma)$ be the determinant of the retained rows of $[X\ Y\ G]$. It is continuous and real throughout the bracket by the constructions above. The [interval calculation](signs.txt) gives the following outward rounded enclosures.

| $\sigma$ | Enclosure of $\Delta(\sigma)$ |
|---|---|
| $0.00282020163615369383$ | $(9.9102998887863612\pm0.0000000000000001)\,10^{-8}$ |
| $0.00282020163615369385$ | $(-1.39454474217375997\pm0.00000000000000001)\,10^{-7}$ |

The enclosures have opposite signs. The intermediate value theorem supplies a zero strictly between the endpoints. Section 5 turns it into the asserted physical growing metric perturbation.

### Sensitivity check

A second run with the same interval algorithm and different subdivisions gave $(9.91029988878636119\pm 0.00000000000000005)10^{-8}$ and $(-1.394544742173759972\pm 0.000000000000000001)10^{-7}$, respectively. To reproduce this supplementary test change the precision to 512 bits and the two starting radii to $0.0000078$ and $1/18$. Use degrees 134 and 123 at the singular ends. On the inner leg take relative step $\min(0.15,5400y)$ below $0.00008$ and $0.22$ thereafter, with degree 220 below $0.0001$ and 152 above. On the outer leg take relative step $0.135$ and degree 109. Shorten the last step on each leg to finish at one. This test shares the proof code. The independent calculation with a different choice of dynamical variables is [here](../kerr_master/README.md).
