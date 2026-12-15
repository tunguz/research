# Physical Einstein residual and radial angular-momentum test

[gram.py](gram.py) evaluates the vacuum equations independently of the reference metric and of the coordinate gauge used by [the solver](deturck.py). The two tests here check equations and normalizations. Passing them does not imply existence of an exterior.

## Circular equations

Set the AdS radius to one. Assume an orthogonally transitive stationary biaxial exterior on the spherical cover. Use the metric
$$
 g=G_{AB}\,d\xi^A d\xi^B+h_{ij}\,dx^i dx^j,
 \qquad \xi=(t,\psi,\phi).
$$
All coefficients depend only on two base coordinates $x^i$. Here $G$ is the three-Killing Gram matrix, distinct from the scalar near-horizon warp of the other notes. Work on open principal orbits with $h$ and the axial block positive definite, $\det G<0$. Put $\rho=\sqrt{-\det G}$, $\sigma=\log\rho$, $A_i=G^{-1}\partial_iG$. Let $D$ be the connection of $h$.

In addition to the Christoffel symbols of $h$, the only nonzero symbols up to index symmetry are
$$
 \Gamma^A{}_{iB}=\tfrac12(A_i)^A{}_B,\qquad
 \Gamma^i{}_{AB}=-\tfrac12 h^{ij}\partial_jG_{AB}.
$$
Substitution in the Ricci tensor gives the following two blocks of $\mathcal E=\operatorname{Ric}+4g$ and zero mixed block.
$$
 \begin{aligned}
 \mathcal E_{AB}&=4G_{AB}
 -\tfrac12 h^{ij}\left(D_iD_jG+(\partial_i\sigma)\partial_jG
                  -(\partial_iG)G^{-1}\partial_jG\right)_{AB},\\
 \mathcal E_{ij}&=(K_h+4)h_{ij}-D_iD_j\sigma-\tfrac14\operatorname{tr}(A_i A_j).
 \end{aligned}
$$
Here $K_h$ is the Gaussian curvature. For the implementation,
$2D_i D_j\sigma=\operatorname{tr}(G^{-1}D_iD_jG-A_iA_j)$. Derivative indices precede matrix indices in **einstein**. It accepts arbitrary batches of values, first derivatives and second derivatives in the same smooth coordinates. **normalized** uses the timelike unit vector orthogonal to the axial orbits and orthonormal spatial vectors. Its maximum absolute component is a frame-dependent diagnostic. Evaluate in the open domain since the formula inverts both blocks directly.

In isothermal coordinates $h=e^{2\nu}(dz^2+d\theta^2)$ the Gram equations become $\sum_i(\partial_i A_i+\sigma_i A_i)=8e^{2\nu}I$. Their trace gives $\Delta_{\rm flat}\rho=12e^{2\nu}\rho$. The two extra base equations $\mathcal E_{z\theta}=0$, $\mathcal E_{zz}-\mathcal E_{\theta\theta}=0$ must still be enforced when using just the base trace for an elliptic solve. The physical checker uses all components in an arbitrary gauge.

For the [Kerr metric](../matching.md#2-background-and-harmonic-gauge) with $x=r^2$, $s=r_+^2$, $B=(x-s)^2(x+1+2s)$ and $\mu=\cos\theta$, one has $dz=dx/\sqrt B$, $e^{2\nu}=x/4$. Set $c=1+3s$ and take $z=0$ at infinity. Then $x-s=4c\,e^{\sqrt c z}/(1-e^{\sqrt c z})^2$. For [non-Kerr horizon data](axes.py), the leading strip metric instead has $e^{2\nu}=c\Gamma$, $d\theta=-d\mu/\sqrt{cQ}$, $c=(\int_{-1}^1 Q^{-1/2}d\mu/\pi)^2$. The leading static throat radius is proportional to $e^{\sqrt c z}$. This relation alone does not guarantee a regular Taylor series in the latter variable for a globally chosen strip. For example, the local conformal change $w\mapsto w+a e^{kw}$ with $w=z+i\theta$, real $a$ and positive integer $k$ preserves the rods and induces powers $k/\sqrt c$ of the leading radius.

## Angular momentum

The Gram equation in divergence form is
$$
 \partial_i(\sqrt{\det h}\,\rho\, h^{ij} A_j)
 =8\sqrt{\det h}\,\rho\, I.
$$
Its time-to-angle entries have zero source. In base coordinates $(u,\mu)$ with $u$ increasing outwards, define
$$
 J_m(u)=-\int_{-1}^1\sqrt{\det h}\,\rho\, h^{uj}
     (A_j)^t{}_{m}\,d\mu,\qquad m=\psi,\phi .
$$
These are constant on smooth exterior annuli between the same two axes. The flux through each shrinking rod tends to zero by smoothness. For example, in proper polar radius the axial Gram pairing with the collapsing rotation is quadratic in radius, the time row of the inverse is bounded, and $\rho$ vanishes linearly. The integrand is the Komar angular density integrated over the torus and rescaled by $4G_5/\pi$ in unit-radius conventions. This follows by raising the indices of $d(m^\flat)$ and using the angular period cell of area $4\pi^2$. The sign gives positive angular momentum for positive Kerr spin. **spin_density** returns the two integrands in this convention.

In the [primitive basis](axes.py), $J_\psi=j_-+j_+$ and $J_\phi=(j_--j_+)/2$. At Kerr the two integrands are $Ma$ and $Ma\mu/2$, with $Ma=\sqrt{2s^3(1+2s)}(1+s)$. In the static throat the corresponding integrands are $\sqrt{bEF}\, b k/\Gamma$ and $C$ times that function. The second integral vanishes for the reflection-symmetric examples. The first gives $20.715422635$ for $\tau=-6$ and $22.176821691$ for $\tau=4$. Matching the total to the seed size fixes a useful comparison scale, with no implication that a solution has Kerr angular velocity. Conservation is necessary and cannot by itself distinguish an exterior from the spin-matched Kerr metric.

## Tests

Run from this directory with assertions enabled.

~~~sh
python3 -B gram_check.py
python3 -B gram_direct.py
~~~

* [gram_check.py](gram_check.py) checks all reduced equations at arbitrary Kerr size by exact SymPy identities, including both angular densities. The array test at twelve points gives maximum absolute orthonormal residual below $4\cdot10^{-12}$. It also recovers the manufactured nonzero tensor $\mathcal E=2g$ after doubling just the base metric.
* [gram_direct.py](gram_direct.py) builds the full five-dimensional Christoffel symbols and their derivatives using jets of both metric blocks. It compares all components directly on eight sample points of each throat and on variations with mixed base term and nonconstant shifts. The sampled jets use Cauchy quadrature in each variable. The two throat residuals are below $3\cdot10^{-11}$ in the orthonormal frame. The deliberately deformed metrics give order-one errors. The two tensor calculations agree within $8\cdot10^{-14}$ in the chosen coordinates. Two cuts per throat reproduce the angular charges using 24-node Gauss–Legendre quadrature.
* The same script tests the solver's Einstein–DeTurck tensor and gauge vector on 54 deterministic random jets, each evaluated both with itself and with a different jet as reference. It computes $\xi^a=g^{ij}(\Gamma^a{}_{ij}-\bar\Gamma^a{}_{ij})$ with all five indices available and subtracts $\tfrac12\mathcal L_\xi g$ from the physical residual. The maximum coordinate discrepancy was below $3\cdot10^{-13}$. This check shares the metric jet construction with the solver and independently verifies the subsequent tensor operations.

Only the symbolic Kerr identities use exact arithmetic. The remaining numbers are floating-point diagnostics.
