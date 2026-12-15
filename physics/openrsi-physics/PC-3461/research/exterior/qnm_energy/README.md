# Where a growing biaxial gravitational mode can lie

**Conditional result for the global problem, 14 December 2026.** On an exact circular vacuum exterior with the regularity and end conditions below, every physical growing gravitational mode preserving both rotations has
$$
 \omega=i\gamma,\qquad \gamma>0
$$
in the convention $e^{-i\omega T}$. A search on the positive imaginary axis thus targets **all** growing separated modes in this symmetry sector under those hypotheses. This statement gives no exclusion on that axis. It allows damped oscillations, growth that breaks a rotation and nonmodal behavior including polynomial growth at an extremal horizon.

The proof adapts the reflection and kinetic energy method of [Prabhu and Wald, §4 and in particular (4.28)](https://arxiv.org/pdf/1501.02522#page=26). Their asymptotically flat, nondegenerate setting does not cover these ends. Here we use torus connection variables and need only the quadratic identity on individual growing modes. We give the end and gauge arguments explicitly. This note is a mathematical argument for a class of exact backgrounds. The [numerical exteriors](../finite/README.md) do not establish the hypotheses as theorems. The argument has not been formally verified.

## Hypotheses and conventions

Assume the exact exterior has $\operatorname{Ric}(g)=-4g$ and the [stationary circular form](../nonlinear/method.md) on its open domain
$$
 g=-N^2 dT^2+s_{AB}dy^A dy^B+
 \Phi_{ab}(d\varphi^a+\beta^a dT)(d\varphi^b+\beta^b dT).
$$
The two base variables are radial position and latitude. Use the spherical period lattice, a simply connected strip of regular torus orbits and smooth rods. The functions depend only on $y$, the lapse $N$ is positive and the two matrices are positive definite off the rods. In the repository convention $\varphi=(\psi,\phi)$ and $\beta=(W,V)$. The $T$ slices have complete spatial metric $h$, second fundamental form $K=\tfrac12\mathcal L_n h$ for future unit normal $n$, and $\operatorname{tr}_h K=0$ since the shift is purely axial. Only the mixed components of $K$ can be nonzero.

Use a cylindrical extremal end and a conformally compact asymptotically locally AdS end. More precisely assume the following ordinary bounds, including enough frame derivatives to take the displayed equations and the local elliptic estimates below.

* The slice including the rods has bounded geometry. Curvature, $K$ and $D\log N$ are bounded with bounded derivatives, where $D$ is its spatial connection. At the cylindrical end, the near-horizon radial variable is $r=\rho/\Gamma(\mu)$ to leading order, with $\Gamma>0$, $N\asymp r$ and a uniformly regular limiting geometry in $\log r$ and the compact angular directions. The leading advanced coordinate satisfies $v=cT-1/r+O(|\log r|+1)$ with $c>0$. Coordinate conversion and its derivatives cost at most powers of $r^{-1}$ and logarithms. These are the usual behaviors of the [ingoing chart](../qnm_ingoing/README.md) after passing to stationary slices. The $-1/r$ sign follows by putting $v=cT-1/r$ in $2\,dv\,dr-r^2dv^2$. The compensating shifts of the angles leave invariant amplitudes independent of the angles.
* Near infinity use a geodesic defining function $w$ of $h$, so $h=w^{-2}(dw^2+h_w)$ with $h_w$ tending to a regular positive metric, $N\asymp w^{-1}$ and smooth leading lapse and angular shifts in the compactification. The conformal source may include differential rotation. Subleading logarithms are harmless with these bounds.
* The perturbation is a smooth solution of the linearized vacuum equations, invariant under both rotations, with time dependence $e^{\lambda T}$ where $\operatorname{Re}\lambda>0$. Require smoothness at the future horizon in advanced coordinates and fixed conformal metric with normalizable falloff at infinity. Specifically, in a source-preserving gauge the spacetime metric variation and its needed derivatives in a regular physical frame are $O(w^4)$, allowing subleading logarithms. This is the falloff used by the [global tensor pencil](../qnm/README.md). Gauge changes smooth at the future horizon and trivial at conformal infinity are regarded as unphysical.

The ingoing factor $e^{\lambda v/c}$ makes the fields and their derivatives on a stationary slice decay faster than any power at the cylindrical end. This step is specific to growth. At infinity the induced metric and the extrinsic curvature variations have physical size $O(w^4)$, and the perturbations of lapse and shift have size $O(w^3)$ in scalar and spatial norm. Products of two variations with one factor $N$ or $|D N|$ are integrable since the spatial volume is $O(w^{-4})\,dw$ times a smooth angular measure. The corresponding surface terms vanish since spatial areas grow as $O(w^{-3})$. For example the boundary terms from the spatial scalar curvature Hessian have size at most $O(w^{-3}w^{-1}w^8)$. Pairings with lapse and shift variations are bounded by $O(w^{-3}w^3w^4)$ at the surface. No horizon or fixed-source boundary quadratic term is needed in the integrations by parts. Equivalently one can take symmetric cutoffs in the spatial proper distance and take their limits. The rods are smooth interior points of the full slice.

## Odd Hessian

For nearby rotation-invariant spatial metrics, allow a spatial connection $A$ and write
$$
 h=s_{AB}dy^A dy^B+\Phi_{ab}(d\varphi^a+A^a)(d\varphi^b+A^b).
$$
The background has $A=0$. Let $\mu=\sqrt{\det h}$ in these coordinates, independent of $A$. Denote by $(p_s,p_\Phi,J)$ the canonical momentum densities paired respectively with $(s,\Phi,A)$ in $\pi^{ij}\delta h_{ij}$, where $\pi^{ij}=\mu(K^{ij}-h^{ij}\operatorname{tr}K)$. They are obtained by transforming $\pi$ to the coframe $(dy,d\varphi+A)$. Its diagonal blocks are $p_s,p_\Phi$ and its mixed block is $J_a^A\Phi^{ab}/2$. Thus the ADM Hamiltonian density at the fixed background lapse and axial shift is, up to a divergence and a common positive factor,
$$
 \frac{N}{\mu}
 \left[|p_s|^2+|p_\Phi|^2+\tfrac12 s_{AB}\Phi^{ab}J_a^A J_b^B
       -\tfrac13(\operatorname{tr}_s p_s+\operatorname{tr}_\Phi p_\Phi)^2\right]
 -N\mu(R[h]+12)+J_a^A\partial_A\beta^a .
$$
Here the norms contract both contravariant momentum indices against their respective metrics. The shift term follows because its spatial Lie derivative changes only $A$ by $d\beta$. For the scalar curvature the full dependence on the connection is
$$
 R[h]=R[h|_{A=0}]-\tfrac14\Phi_{ab}(dA^a)_{AB}(dA^b)^{AB}.
$$
Indeed one may set $A=0$ at the point by angular translation. Simultaneous angular inversion makes the curvature even in the connection jets and the only possible terms there are quadratic in first derivatives. In orthonormal base and fibre coordinates their contraction gives the expression above. [check.py](check.py) verifies this from the coordinate Ricci formula for arbitrary first derivatives and verifies the three canonical momentum identities symbolically.

Under reversal of time and both angles, momenta acquire a time reversal sign. Odd data are $P=(a=\delta A,\delta p_s,\delta p_\Phi)$, and even data are $Q=(\delta s,\delta\Phi,\delta J)$. This parity has no dependence on the choice of even or odd **latitude** harmonic. The background is fixed, the symplectic form is odd, and the Hamiltonian is even. Both parts of a constrained perturbation are separately constrained by covariance. Denote the second variation at the stationary data by $\mathcal E$. Its odd part is
$$
 \mathcal K(P)=\mathcal E(\bar P,P)
 =2\int_\Sigma N\left[|b|^2+|d|^2
  -\tfrac13|\operatorname{tr}b+\operatorname{tr}d|^2
  +\tfrac14 \Phi_{ab}\overline{(da^a)_{AB}}(da^b)^{AB}\right]d\operatorname{vol}_h ,
 \quad b=\delta p_s/\mu,\quad d=\delta p_\Phi/\mu .
$$
The letter $d$ acting on a one-form denotes the exterior derivative. Neither the cosmological term nor the axial shift contributes an odd Hessian.

## Removing the trace

Write $G[f,Y]$ for the infinitesimal data change induced by normal and tangential displacements $f n+Y$. For a compactly supported displacement the Hamiltonian Hessian pairs it to zero against every constrained perturbation. To see this, differentiate the bracket of the fixed stationary ADM generator with the constraint smeared by $(f,Y)$. The bracket is a constraint by the hypersurface deformation algebra, so its first variation in a constrained direction vanishes. The term containing the first derivative of the stationary generator vanishes by stationarity. This proves the pairing identity without imposing a temporal gauge on the mode.

The trace of $K$ varies under a normal displacement as $-L f$, where
$$
 L=-D^iD_i+|K|^2+4 .
$$
This follows from normal expansion with $\operatorname{Ric}(n,n)=4$ in our convention. Equivalently the stationary lapse solves $L N=0$. Choose $f$ solving $L f=\delta(\operatorname{tr}K)$ and add $G[f,0]$ to $P$. This stays in the odd sector. Since $\operatorname{tr}\pi=-3\mu\operatorname{tr}K$, the negative square then vanishes.

Here are the end details for this gauge choice. The source belongs to $L^2(h)$, and the quadratic form of $L$ dominates the $H^1$ norm on the complete slice. The weak solution in $H^1$ exists uniquely, is invariant under both rotations and is smooth by elliptic regularity. Uniform interior estimates on fixed proper balls give decay of $f$ and its first two derivatives at the cylindrical end, using the decaying source and vanishing local $L^2$ mass. At infinity
$$
 L(w^3)=(4+|K|^2+o(1))w^3
$$
because $\Delta_h w^p=p(p-3)w^p+o(w^p)$. A sufficiently large multiple of $w^3$ bounds both signs of each real component of $f$. Compare at a finite inner boundary of the end and test the weak equation with the positive part of the excess, which belongs to $H^1_0$ there. Interior estimates give the same $O(w^3)$ bound on frame derivatives. In particular the gauge data and the derivatives entering the Hessian are square integrable with weight $N$. For example the induced change of $A$ is $-(f/N)d\beta$ since $2NK=-\mathcal L_\beta h$, and its curvature norm is controlled by $|K|(|Df|+|f||D\log N|)$. The other odd data involve at most two derivatives of $f$ with bounded coefficients in physical frames. Cutting $f$ off at the two ends therefore extends the compact displacement identity to this $f$ by convergence in the quadratic form.

Consequently $\mathcal K\ge0$. Equality forces both transformed momentum blocks and $da$ in the transformed data to vanish. On the simply connected orbit strip the remaining connection variation is a gradient $d\chi^a$, a spatial change of angles. Smoothness at each rod follows in ordinary Cartesian polar charts, since components against the collapsing axial field lose its squared radius before division by the axial metric. Equivalently the angular primitive extends smoothly and evenly in the transverse polar radius. Thus the original $P$ is pure initial-data gauge.

## Frequency and rigidity

Use the complex bilinear canonical form $\Omega(x,y)=\int(p_x q_y-q_x p_y)$, with all three canonical pairs included. Let $B$ be the linearized ADM generator at fixed background lapse and shift. It exchanges parities, and $\mathcal E(x,y)=\Omega(x,B y)$. The actual evolution of the mode differs from $B$ by constraint generators for its perturbed lapse and shift. Their pairings vanish by the linearized constraints and the end estimates above. Hence if $c_1=\Omega(\bar P,Q)$,
$$
 \mathcal K(P)=\lambda c_1,\qquad
 \mathcal U(Q)=\mathcal E(\bar Q,Q)=-\lambda\overline{c_1}.
$$
Both Hessians are real. If $\mathcal K>0$ these identities force $\lambda^2$ real. Since $\operatorname{Re}\lambda>0$, $\lambda$ is positive real and $\mathcal U=-\mathcal K<0$. The argument requires neither spectral completeness nor a choice of self-adjoint extension for a wave operator.

For clarity, the equality case gives a spacetime gauge perturbation. If $P=G[f_0,\chi^a\partial_{\varphi^a}]$, the constraint bracket shows that $BP$ is a pure spatial displacement, horizontal and given up to sign by $N D f_0-f_0 D N$. This uses $[\beta,\chi]=0$, $\beta(f_0)=0$ and $\chi(N)=0$. The even part of the evolution then gives $Q=G[0,Y]$ where $\lambda Y$ equals this horizontal displacement plus the horizontal shift variation. The bounds above give $Y=O(w^2)$ in spatial norm and decay down the cylinder. Choose the constant in $\chi$ to make its value at the conformal end zero. Such a constant exists because the normal-gauge connection variation and original connection variation have integrable radial derivatives of the primitive and vanishing tangential limits there. In regular boundary coordinates $a=O(w^4)$ for the original data and $(f_0/N)d\beta=O(w^4)$.

Subtract the Lie derivative along $e^{\lambda T}(f_0 n+\chi+Y)$. This kills all canonical data on every slice. The remaining lapse and shift variation $(\ell,Z)$ must obey $G[\ell,Z]=0$. Its trace equation is $L\ell=0$. The lapse variation subtracted above is $e^{\lambda T}(\lambda f_0+Y(N))$ by stationarity and axial invariance. It decays at both ends because $|DN|\lesssim N$, and so does the original lapse variation. The maximum principle gives $\ell=0$. The remaining $Z$ is a spatial Killing vector decaying at infinity, since the shift variations from the displacement there are bounded by a constant times $|Y|+|\chi|+N|Df_0|+|f_0||DN|$ in physical norm. In geodesic coordinates the radial Killing equation gives $Z^w=w c(\text{angles})$ and decay makes $c=0$. The mixed rows give $\partial_w Z^{\rm tangential}=0$, so $Z=0$.

The resulting gauge vector vanishes at conformal infinity. Its apparent behavior in stationary coordinates at the throat does not impose an extra horizon restriction. In a smooth advanced chart the inhomogeneous Killing equation $\mathcal L_Xg=\delta g$ and its first derivatives give a linear transport system for $X$ and its antisymmetric first derivative along each affine radial line. The coefficients involve the smooth connection and curvature and the source involves $\delta g$ and its first derivatives. Transport over the finite radial distance to the future horizon extends $X$ smoothly there. This proves rigidity for the physical mode quotient.

## Implication for a stability test

An actual growing separated mode requires a negative direction of the real **even** Hessian on constrained data. In the variables above this is a two-variable variational test with even variables $\delta s,\delta\Phi,\delta J$. The axial constraint gives $\partial_A\delta J_a^A=0$, so one can write each current variation locally as $\epsilon^{AB}\partial_B Y_a$. One still has to impose the scalar Hamiltonian constraint, the regular end and rod conditions and remove horizontal spatial gauge. Kinetic positivity alone does not supply any bound on this remaining Hessian.

Run the algebra checks locally with Python and SymPy.

~~~sh
python3 -B check.py
~~~

## Numerical check using the new global modes

[mode_check.py](mode_check.py) reads the four [growing, invariant mode archives](../qnm_axis/modes.csv) and integrates the odd ADM Hessian **before** imposing the auxiliary maximal-slice gauge. It also computes the symplectic pairing independently. These two quantities involve different contractions and would disagree in general for unconstrained trial data. They use the same metric modes. This checks the dynamics without resolving the eigenproblem by a second independent method.

First pass from advanced coordinates to stationary slices by setting the differentials of the three original Killing coordinates to
$$
 dX^I=d\widetilde X^I-(G^{-1})^{IJ}g_{JA}\,dy^A ,
$$
where $G$ is the three-dimensional Killing block. Circularity makes the correction exact on the strip. Recover $v=\widetilde T+F$ by integrating from the conformal boundary, including the angular offset there. Here $\partial_{\widetilde T}=\partial_v$ and the growing amplitude acquires $e^{\lambda_v F}$ with $\lambda_v=C\gamma$. In the stationary chart use $2NK=\partial_{\widetilde T}h-\mathcal L_\beta h$ and vary this formula with all lapse and shift contributions. The factors in $\mathcal K$ and the pairing are per unit coordinate angle volume with $16\pi G_{\mathrm{Newton}}$ suppressed. The mode normalization in each archive is arbitrary.

For real modes the integrand of $c_1$ in the original ADM variables is $\sum_{ij}\epsilon_i\epsilon_j\,\delta\pi^{ij}\delta h_{ij}$, with $\epsilon=(1,1,-1,-1)$ in base and angular order. The script uses Gauss quadrature in latitude and in $\log z$ on panels covering $e^{-14}\le z<1$. The omitted near-horizon tail is exponentially attenuated in stationary coordinates. At the last two resolutions the following relative differences between the odd Hessian and $\lambda_v c_1$ are stable. The [raw table](modes.csv) includes the positive and negative terms before cancellation.

| $\tau$ | $\gamma$ | $\mathcal K$ | $\lvert\mathcal K/(\lambda_v c_1)-1\rvert$ |
|---:|---:|---:|---:|
| Kerr | 0.00282020 | $1.9294\,10^{-13}$ | $2.24\,10^{-9}$ |
| $+0.10$ | 0.00268250 | $1.5103\,10^{-13}$ | $2.57\,10^{-9}$ |
| $-0.10$ | 0.00295988 | $2.4494\,10^{-13}$ | $4.34\,10^{-9}$ |
| $+0.25$ | 0.00248009 | $1.0331\,10^{-13}$ | $1.07\,10^{-9}$ |

The absolute values depend on the arbitrary normalization. The positive result differs significantly from zero relative to the terms in the sum. The kinetic term of an exact pure gauge mode with these end conditions would vanish. Integration of the actual data is a numerical consistency check, with no certified error bound. Run the check after the four mode archives have been generated.

~~~sh
python3 -B mode_check.py > modes.csv
~~~

### Independent evaluation of the even potential

[even.py](even.py) evaluates the other Hessian directly from the even initial data. It uses the original canonical variables with $h_\epsilon=h+\epsilon q$, $\pi_\epsilon=\pi+\epsilon p$ where $q$ has just the diagonal blocks and $p$ just the mixed blocks. The time-dependent solution determines these data, but the potential evaluation itself uses no growth rate or odd Hessian. All three contributions in the ADM Hamiltonian are retained, including the shift term. The integral of the second derivative is $\mathcal U$.

For details put $V=h^{-1}q$, $t=\operatorname{tr}V/2$, $s_2=t^2/2-\operatorname{tr}(V^2)/4$. The volume ratio is $1+\epsilon t+\epsilon^2 s_2+O(\epsilon^3)$. Expand $\pi_\epsilon h_\epsilon/\mu=A_0+\epsilon A_1+\epsilon^2 A_2$. All these matrices have trace zero. With the common factor $2N\mu$ taken out, the momentum and shift terms give
$$
 \operatorname{tr}\left(A_1^2+2A_0 A_2-2tA_0 A_1+(t^2-s_2)A_0^2\right)
 +\frac{p^{ij}}{N\mu}\,(\mathcal L_\beta q)_{ij}.
$$
For the curvature term set $P_1=(t\,1-V)h^{-1}$, $P_2=s_2 h^{-1}-VP_1$. Write
$$
 B^k{}_{ij}=\tfrac12 h^{kl}(D_iq_{jl}+D_jq_{il}-D_lq_{ij}),
 \qquad Z^k{}_{ij}=-V^k{}_l B^l{}_{ij}.
$$
The connection difference is $\epsilon B+\epsilon^2 Z+O(\epsilon^3)$. Put $L_i=D_i\log N$ and
$$
 \mathcal D(B,P)=-(D_k+L_k)P^{ij}\,B^k{}_{ij}+(D_j+L_j)P^{ij}\,B^k{}_{ki},
$$
where the derivatives act on $P$ alone. Integrating by parts once, the quantity to subtract from the preceding momentum and shift expression is
$$
 P_2^{ij}R_{ij}[h]+12s_2+
 h^{ij}\left(B^k{}_{kl}B^l{}_{ij}-B^k{}_{jl}B^l{}_{ki}\right)
 +\mathcal D(B,P_1)+\mathcal D(Z,h^{-1}).
$$
The code obtains the background spatial Ricci tensor from the stationary evolution equation
$R_{ij}[h]=N^{-1}(D_iD_jN+\mathcal L_\beta K_{ij})-4h_{ij}+2K_{ik}K^k{}_j$.
The stationary exterior is only numerical in the non-Kerr cases.

| $\tau$ | $\mathcal U$ | Relative cancellation $\lvert 1+\mathcal U/\mathcal K\rvert$ |
|---:|---:|---:|
| Kerr | $-1.9294\,10^{-13}$ | $1.87\,10^{-6}$ |
| $+0.10$ | $-1.5103\,10^{-13}$ | $2.52\,10^{-6}$ |
| $-0.10$ | $-2.4494\,10^{-13}$ | $1.77\,10^{-6}$ |
| $+0.25$ | $-1.0330\,10^{-13}$ | $1.19\,10^{-5}$ |

This provides evidence for a negative potential direction already at Kerr, with the expected cancellation of total canonical energy for an exponentially growing real mode. In particular the even potential and total canonical energy are different quantities. An exact negative-energy initial datum would require the constraints to hold exactly or a bound on projecting the trial datum to the constraint surface. The table does not supply that bound.

## Compatibility with earlier stability work

The [Kerr control](../qnm_axis/modes.csv) has $s=r_+^2/L_{\rm AdS}^2=7/5$, equal spins, and angular labels $(\kappa,m)=(2,0)$ in the scalar-derived gravitational sector. Several older results might be confused with an exclusion here.

* [Durkee and Reall, pp. 15–16 and 18–19](https://arxiv.org/pdf/1012.4805#page=18) distinguish the **asymptotically flat** five-dimensional case from AdS. In AdS their five-dimensional $\kappa=2$ near-horizon eigenvalue violates the effective Breitenlöhner–Freedman bound only on a small interval. The [project's exact evaluation](../../durkee_reall.py) gives $3/7<s<5/9$, far from $7/5$. On p. 18 the authors explicitly leave room for an instability of the full $m=0$ exterior over a larger range. A throat sufficient condition cannot rule out a global unstable mode outside that interval.
* [Cardoso et al., §§7.3–7.4 and 8](https://arxiv.org/pdf/1312.5323#page=39) reported only superradiant instabilities in their numerical study. Their displayed five-dimensional onset curves concern $(0,m)$ and $(1,m)$. Their radial horizon factors involve $1/\Delta'(r_+)$ in (7.33), which becomes singular at exact extremality. These plots and the summary of what was found are not a mode-stability theorem for $(2,0)$ at exact extremality. The present purely imaginary candidate carries no azimuthal momentum.
* [Hollands and Ishibashi](https://arxiv.org/abs/1408.0801) give sufficient criteria via negative canonical energy, with additional results for rotating AdS backgrounds. This does not imply a converse criterion or compute the present growing frequency. The positive potential of the [separate homogeneous Kerr squashing sector](../qnm_kerr/README.md) applies to $j=0$ only.

This focused check of apparent conflicts does not establish priority.
