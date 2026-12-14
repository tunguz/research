# Transverse rotation at the round boundary

All six [fixed-depth roots](hunt.md) show a nonzero coefficient of the **first allowed** transverse shift at infinity. Thus none looks close to the vanishing condition in the [restricted obstruction](obstruction.md) at the accuracy of this diagnostic. These are finite-cut numerical solutions with a curvature mismatch. This calculation neither produces a smooth global exterior nor excludes one.

## Results

Here $x$ is the solver's squared radial variable and $\mu$ the round angular label. In the notation of the obstruction note its angular $x$ corresponds to our $\mu$ at infinity. We measure $V_2$ in $V=V_2(\mu)/x^2+o(x^{-2})$. The right column is the root mean square over $d\mu/2$ on $[-1,1]$ at the finer resolution. Root IDs increase with the clock at each depth.

| $\tau$ | depth | ID | $V_2(1/2)$ at 44 × 10 | $V_2(1/2)$ at 52 × 12 | RMS |
|---:|---:|---:|---:|---:|---:|
| −6 | 7.2 | 0 | −0.00680744 | −0.00680734 | 0.00801283 |
| −6 | 7.2 | 1 | +0.03566653 | +0.03566659 | 0.04095788 |
| −6 | 7.2 | 2 | −0.04356903 | −0.04356918 | 0.05058684 |
| +4 | 6.75 | 0 | −0.00458252 | −0.00458253 | 0.00516172 |
| +4 | 6.75 | 1 | +0.03017769 | +0.03017767 | 0.03492965 |
| +4 | 6.75 | 2 | −0.04550131 | −0.04550130 | 0.05250931 |

## Frame and extraction

In units $L=1$ the angular terms in [the solver](../deturck.py) are
$$
 b[d\psi+H(d\phi+V\,dt)+W\,dt]^2+Fq(d\phi+V\,dt)^2,\qquad q=1-\mu^2.
$$
The boundary time already has unit lapse in the representative $g/x$. Passing to $\psi'=\psi+W_\infty t$ removes the constant Hopf rotation and leaves $V$ invariant. The fitted clock rescales the inner data only. In either frame,
$$
 V=\frac{G_{t\phi}-H G_{t\psi}}{G_{\phi\phi}-H G_{\psi\phi}},\qquad H=G_{\psi\phi}/G_{\psi\psi}.
$$
In the nonrotating frame $G_{t\phi}-H G_{t\psi}\sim qV_2/(4x)$ wherever $V_2\ne0$. With the same boundary representative and angular labels, $x/r_{\rm FG}^2\to1$. Hence a leading $V_2/x^2$ gives the same coefficient of $r_{\rm FG}^{-4}$ in a regular FG expansion.

The solver uses $z=1-s/x$, $V=\Omega_0(x^2-s^2)v/(x^2+s^2(1+2s))$, and $\Omega_0=\sqrt{(1+2s)/(2s)}$. With $v(1)=0$ and $d_j=\partial_{\log z}^j v|_{z=1}$, the coefficients of $x^{-1}$ and $x^{-2}$ are
$$
 V_1=-s\Omega_0d_1,\qquad V_2=\tfrac12s^2\Omega_0(d_2-d_1).
$$
The endpoint derivatives use the Chebyshev interpolant in $1+2\log(z)/D$ at depth $D$. We track the spurious $V_1$ because only the boundary value is enforced. At finite resolution a tiny nonzero $V_1$ precludes interpreting $V_2$ as a literal limit of $x^2V$ for the interpolant.

## Checks

Two off-grid estimates use the Gram ratio above and the angular currents $j$ of [gram.py](../gram.py). With $u=\log(x-s)$ the current combination is
$$
 j_\phi-Hj_\psi=\sqrt{-\det G\det h}\; h^{ui}\frac{Fq}{N^2}\partial_i V
 \longrightarrow -qV_2/4.
$$
Indeed the volume factor tends to $x^2/8$ in leading order, $h^{uu}\to4$, $h^{u\mu}\to0$, $F/N^2\to1/4$, and $\partial_u V\sim-2 V_2/x^2$ for normalizable falloff. The sign uses the outward radial direction. The local transverse current can be odd even when total primitive spins agree.

We extrapolate $x^2V$ and $-4(j_\phi-Hj_\psi)/q$ by degree-five least squares in $1/x$ over 15 equally spaced values from 0.004 to 0.07. At 52 × 12 the two estimates each differ from the endpoint result by less than $9\cdot10^{-8}$ over the 24 Gauss–Legendre nodes and $\mu=1/2$. The largest sampled $|V_1|$ is below $2.3\cdot10^{-10}$. The extractions reuse the same fields and give consistency checks only. These differences are not rigorous error bounds.

Run `python3 -B hunt_stress.py` from this directory with the nonlinear solver dependencies to refine the saved roots and regenerate [the measurements](hunt_stress.csv).
