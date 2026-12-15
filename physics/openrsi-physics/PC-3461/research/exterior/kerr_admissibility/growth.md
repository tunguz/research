# An exponential growth estimate from a compact negative direction

**Conditional evolution statement.** Consider real, biaxial vacuum perturbations on the exact Kerr control. Start from smooth compactly supported, constrained even data $Q_0$ with $\mathcal U(Q_0)=-a<0$, and zero odd data. For any smooth reflecting solution of the linearized equations in the class below, the odd kinetic energy obeys
$$
 F(T)=\mathcal K(P(T))\ \ge\ a\sinh^2(\sqrt a\,T/c),\qquad T\ge0 .
$$
The constant $0<c<\infty$ depends only on $Q_0$ and the stationary background. This applies on the interval of regular evolution. It gives an exponential lower bound for global evolution, with no inference of a discrete eigenvalue or the measured frequency.

We use the [odd Hessian and trace removal argument](../qnm_energy/README.md#odd-hessian) with its conventions for $\mathcal K,\mathcal U,\Omega,B$. Use $T$ for the stationary time normalized at the round boundary, including in the lapse $N$ and Hamiltonian. All integrals below use the same normalization per angular period and with the same Newton constant suppressed. The calculation follows the reflection idea of [Prabhu and Wald](https://arxiv.org/pdf/1501.02522#page=28). Their asymptotically flat bifurcate-horizon theorem does not directly apply here. The estimate below uses a bound on a single initial-data functional in place of a self-adjoint spectral construction.

## Evolution hypotheses

Take stationary slices down the complete throat. Assume smooth normalizable perturbations with fixed conformal metric, and the same frame decay at infinity as in the [energy note](../qnm_energy/README.md#hypotheses-and-conventions), locally uniformly on bounded time intervals including the needed derivatives. At the cylindrical end take perturbations vanishing sufficiently far down the throat on each bounded interval, as expected by finite propagation from compact data, or decaying there faster than any power of $R-R_+$. These conditions also apply to lapse and shift variations with the powers specified in the energy note. They suffice for the integrations by parts below. This calculation does not prove well-posedness of the reflecting gravitational initial-boundary value problem.

Let $P(T),Q(T)$ be odd and even data. Each obeys the constraints. On these slices $\mathcal K(P)+\mathcal U(Q)$ is conserved. Indeed the ADM Hessian $\mathcal E(x,y)=\Omega(x,By)$ satisfies $\mathcal E(Bx,x)=0$ by antisymmetry of $\Omega$. Perturbed lapse and shift contribute constraint generators with zero pairings against constrained data. Their Hessian pairings vanish as well by stationarity and the constraint bracket. The compactly supported identities extend by radial cutoffs, since the surface terms at infinity have area $O(R^3)$, one possible lapse factor $O(R)$ and two perturbations $O(R^{-4})$ in spatial frames, or one lapse/shift perturbation $O(R^{-3})$ and one data perturbation $O(R^{-4})$. At the inner end there is no flux on finite stationary time intervals. Smooth rods are interior points. In particular the argument uses no slice ending on a finite advanced-time cut of the horizon.

## A bounded functional on odd data

Use orbit coordinates $y^1,y^2$ and write the even data as $Q_0=(s_0,\Phi_0,J_0)$, perturbations of the base metric, angular metric and current density. The axial linearized momentum constraints imply
$$
 J_{0a}^{1}=\partial_2 Y_a,\qquad J_{0a}^{2}=-\partial_1 Y_a .
$$
The primitive exists on the simply connected orbit strip. It is constant along each rod since the normal component of the smooth current density vanishes there. The constants coincide by compact radial support. Choose zero, so that $Y$ also vanishes outside a compact radial interval. In a regular polar chart of distance $r$ to a rod the current density is $O(r)$, from the volume density times smooth momentum contracted with the axial field. Thus $Y=O(r^2)$.

Apply linear maximal-slice trace removal to $P$, and let $b,d$ be the resulting momentum blocks divided by $\mu=\sqrt{\det h}$. Let $A^a$ denote the resulting variation of the torus connection and $f^a=(dA^a)_{12}$. The trace removal preserves $\mathcal K$ by the constraint bracket and the cutoff argument in the energy note. It preserves $\Omega(P,Q_0)$ since $Q_0$ is compact and constrained. Thus
$$
 \mathcal K(P)=\int \left[2N\mu (|b|^2+|d|^2)
                  +\frac{N\mu}{\det s}\Phi_{ab}f^af^b\right]d^2y ,
$$
$$
 \Omega(P,Q_0)=\int \left[\mu(b:s_0+d:\Phi_0)-Y_af^a\right]d^2y .
$$
The second line uses integration by parts of $-A^a_A J^A_{0a}$. Rod terms vanish by smoothness and $Y=0$. Consequently $|\Omega(P,Q_0)|\le c\sqrt{\mathcal K(P)}$, with
$$
 c^2=\int \left[\frac{\mu}{2N}(|s_0|^2+|\Phi_0|^2)
             +\frac{\det s}{N\mu}\Phi^{ab}Y_aY_b\right]d^2y .
$$
Here the background base and angular metrics contract the indicated pairs. The worst stream term at a rod is $O(r^{-1}r^{-2}r^4)=O(r)$, so $c$ is finite. It cannot vanish for nonzero data.

## Growth by differentiation

By polarization, $\mathcal K(P_1,P_2)=\Omega(P_1,BP_2)$, while $\mathcal U(Q)=\Omega(Q,BQ)$. Put $W=\Omega(P,Q)$. The evolution equations modulo constraint generators give
$$
 W'=\mathcal K(P)-\mathcal U(Q)=2F+a,\qquad
 W=\Omega(P,Q_0)+\mathcal K(P,Z),\qquad Z(T)=\int_0^T P(t)\,dt .
$$
The second identity follows by integrating the even evolution $\dot Q=BP$ modulo gauge at fixed $P(T)$ in the pairing. Define
$$
 S=c^2+2\Omega(Z,Q_0)+\mathcal K(Z).
$$
The functional bound implies $c^2+2\Omega(Z+uP,Q_0)+\mathcal K(Z+uP)\ge0$ for all real $u$. The discriminant gives $W^2\le SF$. Thus
$$
 S'=2W,\qquad S''=4F+2a,\qquad SS''-(S')^2\ge2aS .
$$
Initially $S=c^2$, $S'=0$. Hence $S'>0$ for $T>0$. Integrating the last inequality after multiplication by $2S'/S^3$ gives $(S'/S)^2\ge4a(c^{-2}-S^{-1})$. Consequently $S\ge c^2\cosh^2(\sqrt a\,T/c)$ and $F\ge(S')^2/(4S)\ge a(S/c^2-1)$, as claimed.

To apply the estimate to a piecewise trial one must first obtain smooth compact initial data with the exact constraints and strictly negative potential. The constant $c$ refers to those data. Both $a$ and $c^2$ scale quadratically in their amplitude.

## Applying the estimate to the compact Kerr trial

For the two [compact trials](../kerr_variation/README.md#conditional-growth-bound), [rate.py](rate.py) independently interpolates both tables and evaluates $c^2$ directly on 126 panels using Arb ball integration. It also checks the stream primitives and angular factors symbolically. All integrands are rational functions, so complex ball evaluation supplies the required holomorphic extension away from poles. In the trial notation $N\nu=x/8$ and the angular integral of $P^2$ is $2/5$. The factor 2 relating a quadratic Taylor coefficient to a second derivative therefore gives $\mathcal U=I/10$.

For the optimized trial [rate.txt](../kerr_variation/rate.txt) I obtain $c^2\in[1992.7711162,1992.7711164]$. The [potential calculation](../kerr_variation/certify.py) gives $-\mathcal U>0.000950887$. Both bounds are strict after rounding $c^2$ up to $1992.772$. The functional $c^2$, like the potential, is continuous in the five trial inputs in $H^1$ on a slightly enlarged compact interval. There thus exist **smooth compact constrained data** with both strict bounds. For these data, provided the evolution hypotheses hold,
$$
 \mathcal K(P(T))\ge 0.000950887\,\sinh^2(0.0006907\,T) .
$$
This lower bound does not identify the initial data with an eigenvector.

Use python-flint and SymPy, with assertions enabled, to replay both integrals from this directory.

~~~sh
python3 -B ../kerr_variation/certify.py
python3 -B rate.py
~~~
