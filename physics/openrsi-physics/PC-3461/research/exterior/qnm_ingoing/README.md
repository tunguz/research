# Ingoing background for the global frequency problem

[gnc.py](gnc.py) evaluates metric coefficients and partial derivatives for the [global gravitational calculation](../qnm/). The equal-spin Kerr–AdS control uses $s=7/5$. For the non-Kerr cases the input is the [outward numerical continuation](../outward/) with the horizon held at its prescribed amplitude. The $\tau=-0.1$ data were generated here with the same equations as the positive examples. Each amplitude has a different conformal boundary source.

~~~python
from gnc import Background

bg = Background(tau=-.1, degree=28, scale=4.)
g, dg, ddg = bg.jet([0., .07-.10j, .24, .7, 1.], [-.4, .4], compact=True)
gi, dgi, ddgi = bg.inverse([.25, .8], [.1], compact=True)
~~~

Coordinates are $(v,z,\mu,\psi,\phi)$, with $\rho=A z/(1-z)$, $A$ the scale, $g_{v\rho}=1$ and $\mathrm{Ric}(g)=-4g$. The first two array indices enumerate all pairs $(z,\mu)$, followed by derivative indices and finally the two tensor indices. All coordinate indices run from 0 to 4. The angular chart requires $|\mu|<1$. With **compact=True** the metric is $\bar g=(1-z)^2 g$ and derivatives include the conformal factor. This setting is required for $z=1$.

For Kerr, set **tau=0**. The radial map solves $d\sqrt x/d\rho=\sqrt{1+s^2(1+2s)/x^2}/C$, with $x(0)=s$, subtracting $\rho/C$ from $\sqrt x$ to avoid a pole. Here $C=2\sqrt{2s(1+s)}(2/s-1/(1+s))$ fixes the affine normalization. The metric functions are analytic Kerr expressions evaluated on this numerically integrated radial map. For $\tau=\pm0.1$ use angular degree 28 or 20. The less accurate $\tau=0.25$ uses degree 16.

## Time and rotation

The horizon generator is $\partial_v$. In the conformal representative with unit $\psi$ fibre, let $C$ and $Q$ denote the mean lapse and mean $g_{v\psi}/g_{\psi\psi}$, respectively, averaged with $dU/2$ for $U=2g_{\psi\phi}/g_{\psi\psi}$. Then
$$
\partial_T=(\partial_v-Q\partial_\psi)/C,\qquad
\omega_T=(\omega_v+m_\psi Q)/C
$$
for $e^{-i\omega_v v+i m_\psi\psi}$. The attributes **clock** and **rotation** store $C,Q$ and **frequency** applies this conversion. For Kerr $Q/C=\sqrt{1+1/(2s)}$. For the numerical exteriors the code uses the cut at $\rho=10^6$. [Endpoint checks](clocks.csv) reconstruct $U'$ directly from the metric derivatives and integrate in 64-point Gauss quadrature. At $\tau=\pm0.1$ the endpoint shifts in $C,Q$ are below $7.2\,10^{-11}$ and $1.1\,10^{-12}$, respectively.

## Choosing the retarded horizon branch

The leading extremal geometry in $r=\rho/\Gamma(\mu)$ takes the form
$$
\Gamma(2dv\,dr-r^2dv^2)+\gamma_{ij}(dx^i+k^i r\,dv)(dx^j+k^j r\,dv).
$$
Here $\Gamma=G/4>0$ in the non-Kerr profile conventions and $\Gamma=s/[4(1+3s)]$ for Kerr. [check.py](check.py) checks the cancellation of the meridional cross term, the constant angular shift $k$ and the radial coefficient.

For a tensor wave equation with algebraic curvature terms and fixed angular Fourier numbers, consider a radial phase $-\omega_v v+\sigma/r$. The scalar wave part contributes $-\sigma(2\omega_v+\sigma)/(\Gamma r^2)$ at leading order. The tensor connection also contributes at order $r^{-2}$ through the mixed $vr$ derivative. Its matrix is proportional to the connection along $\partial_v$ at $r=0$. The latter is nilpotent. In the stationary coordinate basis it maps $\partial_r$ into the cross-section tangent space, that space into the span of $\partial_v$, and $\partial_v$ to zero, since $\partial_r g_{vv}=0$ there. Its induced action on tensor indices is nilpotent as well. Thus the leading determinant still gives $\sigma(2\omega_v+\sigma)=0$.

The outgoing branch carries $e^{-2i\omega_v/r}$ at exponential order. For damped frequencies this exponential decays on the real exterior and all its real radial derivatives can vanish at the horizon. Smoothness on that ray alone therefore admits outgoing contamination.

Start with $\operatorname{Im}\omega_v>0$ on the real contour. To continue the retarded prescription, deform the near-horizon ray to $\arg z=\theta$ while keeping
$$
\operatorname{Im}(\omega_v e^{-i\theta})>0.
$$
The real part of the outgoing exponent is then $2\Gamma\operatorname{Im}(\omega_v e^{-i\theta})/(A|z|)+O(1)$, so boundedness in a regular ingoing frame excludes that branch. For the initial segment $z\propto1-i\kappa$ this requires $\operatorname{Im}\omega_v+\kappa\operatorname{Re}\omega_v>0$. Derivatives along a parameter $u$ use $\partial_z f=f'/z'$ and $\partial_z^2 f=(f''-z''\partial_z f)/(z')^2$ in the original tensor basis.

The non-Kerr complex path must stay within the Taylor patch $|\rho/(\rho+1.6)|\le 2/3.6$ until rejoining the real axis. This leading phase argument motivates the numerical selection. It gives no proof of exact analytic continuation or spectral completeness. Zero horizon frequency and purely imaginary damped modes require separate analysis.

## Numerical checks

With NumPy, SciPy and mpmath installed, run the following in this directory. The first command is optional and regenerates the negative-amplitude archives.

~~~sh
python3 -B negative.py
python3 -B check.py
python3 -B clock_check.py
~~~

[checks.csv](checks.csv) records maximum absolute coordinate components of $(1-z)^2(\mathrm{Ric}(g)+4g)$ on real and complex samples, plus $|\bar g^{zz}-1|$ at infinity. At $A=4$ and degree 28, for both signs of $\tau=0.1$, the real and complex residuals stay below $2.6\,10^{-10}$ and $3.2\,10^{-11}$. The complex tests include the segments through $0.07(1-1.45i)$ to $0.24$. These are sampled diagnostics.

The final interval beyond $\rho=10^6$ uses quadratic extrapolation of the regular radial coefficients in $\rho/(\rho+1.6)$. Moving the extrapolation cut to 5000 changes sampled endpoint metric values by less than $3.2\,10^{-9}$ at $A=4$ and degree 28. Unweighted second derivatives near the last cut are much less reliable. Use the leading conformal metric for fixed boundary data and evaluate differential equations on the interior.
