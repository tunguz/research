# Five-dimensional check of the reconstructed metric

[einstein.py](einstein.py) evaluates every component of the linearized cosmological Einstein equation on the two order-one backgrounds. It tests the time-dependent initial data, including both smoothed edges of each packet. It also checks stationary separation powers in neutral and charged sectors. The code uses double precision, exact differentiation rules for the numerical interpolants, and the saved [angular data](../spectrum/README.md). The [analytic reconstruction](hertz.md) gives the proof. The checks here provide an independent way of detecting wrong warp factors, angle signs or radial terms.

## Results

The table gives the largest absolute component of $\delta(\operatorname{Ric}+g)$ over 81 points for each packet in the locally scaled coordinates below. Degree is the maximum Jacobi index per spin channel.

| Angular degree | $\tau=-6$, sector $(0,0)$ | $\tau=4$, sector $(2,-2)$ |
|---:|---:|---:|
| 18 | $4.27\cdot10^{-5}$ | $1.27\cdot10^{-7}$ |
| 24 | $1.07\cdot10^{-7}$ | $6.56\cdot10^{-10}$ |
| 30 | $1.33\cdot10^{-10}$ | $2.14\cdot10^{-12}$ |
| 36 | $6.89\cdot10^{-12}$ | $2.17\cdot10^{-11}$ |

The last column shows the numerical floor of this differentiation procedure. Increasing the degree need not improve the fourth derivative once high coefficients are comparable to floating-point roundoff. The [full table](einstein.csv) includes the background residual, the largest magnitude of a radiative curvature component, and comparison with [the separate coframe calculation](data.py).

At degree 36 the maximum $|\delta R_{rirj}|$ is about 0.262 and 0.672 respectively, with section indices $i,j$. The size depends on normalization. Its nonvanishing is a check of the gauge argument. The coframe metric, Killing derivative and curvature agree with the data generator within $2\cdot10^{-14}$ in the scaled variables. The background satisfies $\max|\operatorname{Ric}+g|<4\cdot10^{-15}$ on these points.

Three deliberately incorrect versions at $x=0.31$, $R=1$ give much larger residuals.

| Change | $\tau=-6$ | $\tau=4$ |
|---|---:|---:|
| Omit reversal of the angular coordinates | 5.05 | 5.08 |
| Omit multiplication by $G$ | 0.533 | 0.430 |
| Add $0.02$ to the radial separation constant | 0.0283 | 0.0271 |

## Coordinates and differentiation

In the ingoing chart $(v,r,x,\phi^1,\phi^2)$ use $K=\partial_{\phi^1}$, $\eta^i=dx^i+rK^i\,dv$, and
$$
g=G(2\,dv\,dr-r^2dv^2)+\gamma_{ij}\eta^i\eta^j,\qquad
\gamma=\frac{dx^2}{A}+P(d\phi^1+\omega\,d\phi^2)^2+\frac A P(d\phi^2)^2,
\qquad A=Q/G .
$$

At each test point a constant local shear sets $\omega(x_0)=0$. On a Fourier mode it changes the second wave number to $p_2-\omega(x_0)p_1$. The program uses a separate derivative implementation for the [Fourier basis](../spectrum/fourier.py), with
$$
\frac{d^k}{dx^k}P_d^{(\alpha,\beta)}(x)=
2^{-k}(d+\alpha+\beta+1)_k P_{d-k}^{(\alpha+k,\beta+k)}(x)
$$
for $d\ge k$, and zero otherwise. It expands the section coefficients to fourth order in $x-x_0$, including $\omega'=\sqrt{K_{\rm twist}}/(GP^2)$. These four derivatives suffice because the $vv$ component of the perturbation already contains two section derivatives. All angular phase derivatives are exact multipliers.

The signs are those of the [reconstruction formula](hertz.md#1-conventions-and-formula), using the pullback by simultaneous angle inversion without conjugation. Thus the numerical labels are those of the *input* eigentensor and the final mode carries the opposite labels. Taking the real part pairs the two labels. For the section divergence we use $\det\gamma=1$ directly,
$$
 D^jY_{ij}=\partial_j(\gamma^{jk}Y_{ki})+
          \tfrac12(\partial_i\gamma^{jk})Y_{jk}.
$$
These coordinate derivatives and the independent orthonormal-frame divergences in the data generator share the angular eigensolve, but use different connection formulas.

## Time derivatives of the compact packet

Write $v_{\rm old}=T-1/R$. At a point $R_0=e^y$ take the dilation $r=R/R_0$, $v=R_0v_{\rm old}$ and multiply the perturbation by $e^{y/2}$. This leaves the background metric in the form above, puts the point at $r=1$ and keeps derivatives well scaled across the support. The scale must be held constant during differentiation. We sample
$$
x\in\{0,\pm0.31,\pm0.5,\pm0.75,\pm0.9\},\qquad
y\in\{0,\pm40,\pm79.65,\pm80.25,\pm82\}.
$$
The last two points outside the support give identically zero data. The tested packet is the cosine of frequency $\pi/160$ on $[-80,80]$, extended by zero and smoothed by convolution with the compact mollifier of [data.py](data.py). We use its envelope $z$ and first three derivatives from that file. Differentiating the mollifier twice gives
$$
z''''=-\nu^2 z''+\nu\big(\rho''(y-80)+\rho''(y+80)\big),\qquad \nu=\pi/160 .
$$

At the test point let $u_j=(\partial_y-\tfrac12)^j z(y)$ and $d_j=u_{j+2}+u_{j+1}-\lambda u_j$. These are the logarithmic derivatives of the locally normalized initial $f$, and of the radial wave operator applied to that function. Using $f_T=0$ along the initial slice, the wave equation and $\partial_r|_v=\partial_r|_{R_0T}-r^{-2}\partial_{R_0 T}$, one obtains the following ordinary derivatives of the potential $J$. Entries down the rows correspond to zero, one and two $v$ derivatives. Entries across each row correspond to increasing numbers of $r$ derivatives at fixed $v$.

$$
\begin{array}{c|ccccc}
 &0&1&2&3&4\\\hline
0&(\lambda u_0-2u_2)/c&u_1/\lambda&u_0&u_1&2u_2-\lambda u_0\\
1&-2(d_1+d_0)/c&d_0/\lambda&0&-d_0&\\
2&[(\lambda-8)d_0-8d_1-2d_2]/c&(d_1+2d_0)/\lambda&d_0&&
\end{array}
\qquad c=\lambda(2-\lambda).
$$

Since $F=J_r$ and $f=J_{rr}$, the table supplies every time and radial derivative needed for the linearized Ricci tensor. The independent power implementation used in [the symplectic check](current_check.py) differentiates $r^{-1/2+i\pi/160}$ on the central cosine interval, up to a constant normalization.

## Curvature and gauge checks

From the metric and its first two partial derivatives, the code computes the all-lower Riemann tensor in coordinates. With $\Gamma_{a,bc}=(g_{ab,c}+g_{ac,b}-g_{bc,a})/2$ it uses
$$
R_{abcd}=\partial_c\Gamma_{a,bd}-\partial_d\Gamma_{a,bc}
+g^{ij}(\Gamma_{i,ad}\Gamma_{j,bc}-\Gamma_{i,ac}\Gamma_{j,bd}).
$$
It differentiates this expression in the direction $h=\delta g$, including $\delta g^{-1}=-g^{-1}h g^{-1}$. A further inverse-metric variation enters the contraction giving $\delta\operatorname{Ric}$. No field equation, transverse identity or Bianchi reduction enters this curvature routine.

As a control, a local linear vector field $\xi^\mu=A^\mu{}_\nu(X-X_0)^\nu$ with $A^v{}_r=0$ gives a pure-gauge disturbance with $h_{rr}=0$. The program checks $\delta R=\mathcal L_\xi R$, $\delta(\operatorname{Ric}+g)=0$ and $\delta R_{rirj}=0$ within roundoff for this test. For the reconstructed field it separately checks
$$
h_{r\mu}=0,\qquad g^{\mu\nu}h_{\mu\nu}=0,\qquad
\delta R_{rirj}=-\tfrac12\partial_r^2 h_{ij}.
$$
The [general nontriviality argument](hertz.md#5-nontriviality-and-the-role-of-the-hertz-potential) excludes pure gauge analytically.

Finally, the script checks the additional local powers $r^{i\sigma-1/2+\sqrt{1/4+\lambda}}$ on both backgrounds, with the original sectors and the input labels $(1,0),(2,0),(3,1)$. Here $\sigma=-p_1$. All eight degree-36 tests have maximum residual below $3\cdot10^{-11}$. The individual stationary powers can be singular at the horizon. Only the wave packets are used as smooth compact initial disturbances. Neither these samples nor the residuals implement an exterior boundary condition or give a rigorous error estimate for the exact eigentensors.

## Replay

Run from this directory with NumPy, SciPy and Python assertions enabled.

~~~sh
python3 -B einstein.py
~~~
