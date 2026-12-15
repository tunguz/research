# Kerr control — can a growing root be gauge or a constraint violation?

For the equal-spin extremal Kerr–AdS₅ control, **every nonzero growing continuum solution of the reduced tensor equation in the biaxial $j=2$ sector with the stated end conditions is a physical linearized Einstein perturbation.** The proof below uses positivity of a massive vector energy after integration over the angles. It does not require a positive gravitational energy. The endpoint check at $\sigma\simeq0.00282020$ uses [saved numerical data](../qnm_axis/axis_0.0.npz). The [radial-gauge matching calculation](../kerr_evans/signs.txt) treats existence separately, in a different gauge.

A separate [exponential growth estimate](growth.md) uses compact constrained data with negative gravitational energy and no frequency input.

## Background, angles and ends

Use $L=1$, $s=R_+^2=7/5$, $q=1-\mu^2$, $\eta=d\psi+\mu\,d\phi/2$,
$\hat g=(d\mu^2/q+q\,d\phi^2)/4$. In the notation of [Cardoso et al., (7.1)–(7.8)](https://arxiv.org/pdf/1312.5323#page=35), let
$$
 \Omega_H=\sqrt{1+1/(2s)},\quad M_0=2s(1+s)^2,\quad a=s\Omega_H/(1+s),
 \quad d=M_0a^2=s^2(1+2s).
$$
The metric, in the nonrotating boundary clock $T$, is
$$
 g=-N^2dT^2+dR^2/D+R^2\hat g+R^2 B(\eta-\Omega dT)^2,
 \quad B=1+d/R^4,\quad N^2=D/B,\quad\Omega=M_0a/(R^4+d),
$$
$$
 D=1+R^2-M_0(1-a^2)/R^2+d/R^4
   =(R^2-s)^2(R^2+1+2s)/R^4 .
$$
Thus $D>0$ outside a double horizon. Set $dr_*=\sqrt B\,dR/D$, $r_*(\infty)=0$, $C v=T+r_*$,
$d\psi_{\rm in}=d\psi+\Omega dr_*-\Omega_H Cdv$,
$d\rho=C\,dR/\sqrt B$, $\rho(R_+)=0$, $\rho=Az/(1-z)$,
$C=2\sqrt{2s(1+s)}(2/s-1/(1+s))$.
Then $g_{v\rho}=1$, $g_{vv}=C^2(R^2-s)^2/(2sR^2)$ and $g_{v\psi_{\rm in}}=C\Omega_H(R^2-s^2/R^2)$. [endpoints.py](endpoints.py) checks these identities exactly. The positive sign of $g_{v\rho}$ gives the advanced chart. For $\Re\sigma>0$, an ingoing $e^{C\sigma v}$ amplitude decays faster than powers on fixed $T$ slices as $r_*\to-\infty$. The outgoing branch carries $e^{-2\sigma r_*}$ relative to it, up to powers. Zero azimuthal momenta eliminate any frequency shift.

On $S^3\subset\mathbb C^2$, use $Z_1=\sqrt{(1+\mu)/2}\,e^{i(\psi+\phi/2)}$, $Z_2=\sqrt{(1-\mu)/2}\,e^{i(\psi-\phi/2)}$. The two phases have independent period $2\pi$. The primitive shrinking circles are $\frac12\partial_\psi\mp\partial_\phi$ at $\mu=\pm1$. The basis of [pencil.py](../qnm/pencil.py) is globally smooth. Indeed $\eta=\Im\sum \bar Z_i dZ_i$, $\hat g$ is the pullback of a round metric, and the spin-one factors are $d\mu,q\,d\phi$ times polynomial derivatives. Both one-forms are smooth on the base, with $q\,d\phi=x\,dy-y\,dx$ for $x+iy=\sqrt q\,e^{i\phi}$. The spin-two tensors are trace-free quadratic products of the same forms. Equivalently these angular factors are gradients, their Hodge duals and trace-free Hessians of $P_2(\mu)$ and their duals. This places all components in angular degree 2 under the lifted base rotations. The scalar eigenvalue on $\hat g$ is $24$, corresponding to $(\kappa,m)=(2,0)$.

Assume a smooth ingoing perturbation at the future horizon and $h=(1-z)^2 H$ with bounded smooth $H$ in compact coordinates at infinity. It fixes the boundary metric. The compact metric variation starts at fourth order. On stationary slices, orthonormal components of $h$ and its needed covariant derivatives are $O(R^{-4})$ at infinity. At the inner end the exponential suppression dominates all frame factors and derivatives. Only finite differentiability sufficient for the integrations below is needed.

## Excluding growing constraints

Assume $h$ is an exact separated solution with $e^{\sigma T}$ time dependence, $\Re\sigma>0$, in this sector. Allow the trace modification $\alpha\le 8/5$ with real constant $\alpha$, including $0$ and $1/2$ used in the two resolution tests,
$$
 \Box h_{ab}+2R_{acbd}h^{cd}+\alpha g_{ab}h^c{}_c=0 .
$$
Any biaxial scalar with these time and decay properties solving $(\Box-m^2)f=0$, $m^2\ge0$, vanishes. On a $T$ slice with spatial metric $k$, multiplication by $\bar f$ and integration gives
$$
 \sigma^2\int |f|^2 N^{-1}\,dV_k
   =-\int N(|df|_k^2+m^2|f|^2)\,dV_k .
$$
The shift acts trivially. The equality is impossible for nonzero $f$ and $\Re\sigma>0$. The trace therefore vanishes by $\mathrm{Ric}=-4g$ and $m^2=8-5\alpha$.

Write $V_b=\nabla^a h_{ab}$. With zero trace the reduced equation gives $\delta(\mathrm{Ric}+4g)_{ab}=\nabla_{(a}V_{b)}$. Applying the linearized contracted Bianchi identity to its trace reversal yields $(\Box-4)V_b=0$. For $F=dV$ and $u=\nabla^b V_b$ this implies
$$
 \nabla^a F_{ab}=8V_b-\nabla_b u,\qquad (\Box-8)u=0 .
$$
Thus $u=0$ and $V$ solves Proca with mass squared 8.

### The Proca estimate

For any such Proca field let $n$ be the future unit normal to the stationary slice, $E_i=F(n,\partial_i)$, $c=V(n)$, $b=V(\partial_\psi)$ and $F_k,V_k$ the spatial restrictions. Use $|F_k|^2=\bar F_{ij}F^{ij}/2$ with spatial indices. For complex fields sum the energies of the real and imaginary parts. The energy from the Killing field $\partial_T=Nn-\Omega\partial_\psi$ is
$$
 \mathcal E=\int \left\{\frac N2\left[|E|^2+|F_k|^2+8(|c|^2+|V_k|^2)\right]
               -\Omega'\Re(\bar b E^R)\right\}dV_k .
$$
Indeed $\iota_{\partial_\psi}F=-db$, and the Gauss law is $\operatorname{div}_k E=-8c$. Thus the original shift contribution is $\Omega\operatorname{div}_k\Re(\bar b E)$ before integration by parts. The Proca stress tensor is divergence free, so $\mathcal E$ is conserved. The decay above, or even $O(R^{-3})$ in orthonormal components of $V,F$ at infinity, kills both the radial boundary term and the energy flux through the two radial ends on any finite interval of $T$.

Set $p=R\sqrt B$. The fibre contribution to $|V_k|^2$ is $|b|^2/p^2$. The horizontal-fibre magnetic components alone give $|F_k|^2\ge |d_{S^2}b|_{\hat g}^2/(R^2p^2)$. Since $\partial_\psi$ commutes with the lifted rotations, $b$ is a scalar of degree 2. Integration over the angles replaces $|d_{S^2}b|^2$ by $24|b|^2$. Completing the square in $E^R/\sqrt D$ costs
$D p^2 (\Omega')^2/N^2=(RB\Omega')^2=16\Omega^2$
in the coefficient of $N|b|^2/(2p^2)$. The remaining coefficient is strictly positive. For $x=R^2-s\ge0$,
$$
 (R^4+d)^2(8+24/R^2-16\Omega^2)R^2
 =8x^5+80x^4+\frac{51296}{125}x^3+\frac{849856}{625}x^2
     +\frac{10010112}{15625}x+\frac{33191424}{78125}.
$$
Consequently the energy is positive definite. Conservation contradicts its $e^{2\Re\sigma T}$ scaling unless $V=0$. This proves the full linearized Einstein equations and transversality. The proof uses biaxial symmetry, angular degree, the Kerr metric and the sign of the growth rate. It makes no analogous assertion for deformed exteriors.

### Excluding pure gauge

Suppose $h=\mathcal L_Xg$. Project $X$ onto the same angular degree and torus weight, using the compact isometry group. This preserves the identity. One can also take $X$ to be a separated growing field with sufficient end decay, as follows.

Set $K=\partial_T+\Omega\partial_\psi$, and use $A,B$ here for angular indices. With $k_{AB}$ the angular metric,
$$
 h_{\psi\psi}=(p^2)' X^R,\qquad
 h(K,K)=-(N^2)'X^R-2N^2\partial_T X^T ,
$$
$$
 h(K,\partial_A)=-\Omega' k_{\psi A} X^R
 +k_{AB}(\partial_T X^B-\Omega\delta_\psi^B\partial_T X^T)
 -N^2\partial_A X^T .
$$
These identities first fix $X^R$ by division away from the isolated zero of $(p^2)'$ and then by continuity. They fix $\partial_T X^T$, and after one time derivative, $\partial_T^2 X^B$. Hence $Y=\sigma^{-2}\partial_T^2 X$ has the required time dependence and $\mathcal L_Y g=h$. The formulas give $Y^R=O(R^{-3})$ and $Y^T,Y^A=O(R^{-4})$ at infinity. Therefore $Y$ and $dY^\flat$ are $O(R^{-3})$ in orthonormal components. At the inner end division introduces at worst powers multiplying the decaying exponential. Zero trace and divergence of $h$ now imply $\nabla\cdot Y=0$ and $(\Box-4)Y=0$. The identical Proca argument gives $Y=0$, proving the claim.

## Independent endpoint diagnostics

For a horizon graph $z=\epsilon f(\mu)e^{\lambda v}$ with $\lambda=C\sigma$, the linear null condition gives $f=-h_{vv}/(2A\lambda)$ at $z=0$, with the common exponential suppressed. The Hopf fibre squared length there varies by
$$
 I=h_{\psi\psi}+f\partial_z g_{\psi\psi}.
$$
An infinitesimal torus gauge adds $2A\lambda X^z$ to $h_{vv}$ and $X^z\partial_z g_{\psi\psi}$ to $h_{\psi\psi}$, cancelling exactly. The fibre component of the horizon deformation tensor is $\lambda I/2$. The angular drift has $\mu$ component $-4q(h_{v\mu}+A\partial_\mu f)/s$. Its divergence plus $\lambda/2$ times the angular trace of $h_{AB}+f\partial_z g_{AB}$ must vanish by linearized Raychaudhuri on a degenerate vacuum horizon.

At infinity let $J$ be the fibre component minus half the horizontal trace of the spatial variation of the fourth Fefferman–Graham coefficient on the unit Einstein cylinder. In the round frame it equals the same anisotropy of $(A/C)^2H$ at $z=1$. Indeed $1/R\sim (C/A)(1-z)$, and removing the radial component of the perturbation changes the leading tangential response only by a multiple of the boundary metric. The tangential coordinate correction starts one order later. This difference eliminates the trace correction.

[The script](endpoints.py) uses the endpoint tensor coefficients and an independent Chebyshev extrapolation at infinity, without importing a solver. With the archive's normalization and unit $L^2(d\mu)$ scalar harmonic it gives $I=1.64534259\times10^{-5}$, $J=4.54433723\times10^{-6}$ and $I/J=3.62064369$. The absolute expansion divided by the magnitude of $\lambda I/(2p_+^2)$ is $5.15\times10^{-10}$. These checks test the stored eigenvector. They give no error bound on the distance to an exact mode.

Run from this directory using NumPy and SymPy.

~~~sh
python3 -B endpoints.py
~~~

## Checks against earlier results

[Durkee and Reall, §3.4](https://arxiv.org/pdf/1012.4805#page=18) explicitly discuss how the full exterior could have an $m=0$ instability outside the narrow $\kappa=2$ interval found by the throat criterion. [Cardoso et al., §§7.3–8](https://arxiv.org/pdf/1312.5323#page=39) report only superradiant instabilities in their survey. Figures 15 and 16 concern $(0,m)$ and $(1,m)$, and their ingoing power in (7.33) is singular at extremality. Their reported samples do not settle this sector. [Hollands and Ishibashi](https://arxiv.org/abs/1408.0801) give sufficient instability conditions through canonical energy. I found no independent published frequency for this precise extremal sector in the targeted search.
