# The degree-one Kerr variation in the polar gauge

[linear_check.py](linear_check.py) recovers the entire pair returned by
[tilt.py](tilt.py) directly from unequal-spin Kerr–AdS. Its angular velocity
at infinity comes from the choice of stationary Killing field. The
conformal boundary is still the round cylinder.

Use the [Kerr normalization](../../../GEOMETRY.md#every-admissible-affine-solution-comes-from-kerrads)
in AdS units $L=1$. Put $s=3/5,\ c=1+3s,\ m=2s(1+s)^2,\ d=s^2(1+2s)$
and $e=md$, with scaled time $T=\sqrt e\,t_{\rm phys}$. In Boyer–Lindquist
coordinates use squared radius $R$, latitude $u=\cos 2\theta$, and for
$\sigma=\pm1$ take weights $p_\sigma=(1+\sigma u)/2$. Vary the rotations by
$$
 a^2=d/m=33/128,\quad \Xi=1-a^2=95/128,\quad
 a_\sigma^2=a^2+\sigma\Xi\delta+O(\delta^2),\quad
 x=(R+a^2)/\Xi,\quad R_+=\Xi s-a^2=3/16 .
$$
By exchange symmetry $R_+$ and the mass are stationary to first order.
The angular warp is proportional to
$\sum_\sigma p_\sigma R_+/(R_++a_\sigma^2)$.
Its fractional change is $-u\delta/s$, so in the horizon normalization
$\Lambda=-1$ with mean $s/c$ the perturbation is
$[G]_\delta=-5\mu/14$. For the tilted family with
$G'(0)=a_{\rm ray}\tau$ and $(G'''/G)(0)=\tau$, the degree-three part
$(s/c)\tau P_3/15$ already contributes $-3\tau/140$ to $G'(0)$.
Thus $\delta=-(14/5)(a_{\rm ray}+3/140)\tau$ at linear order.

## Coordinate and frame choices

Take $q=1-\mu^2$, $\eta=d\psi+\mu\,d\phi/2$ and pull back by
$$
 u=\mu+\delta q/2,\qquad
 \phi_\sigma=\psi+\tfrac{\sigma}{2}(\phi+\delta\beta T),\qquad
 \beta=\frac{2}{s^2+d}\left(\frac{\Xi}{2a^2}-\frac1s\right)
       =-\frac{625}{1584}.
$$
Here $\beta$ is the derivative of the difference of the horizon
velocities $a_\sigma(1+R_+)/(R_++a_\sigma^2)$ in scaled time. This
keeps the horizon generator fixed. The latitude change cancels the
degree-one angular trace in the three-dimensional quotient.

For clarity, set $U=R+a^2-\delta\Xi u$, $\Xi_\sigma=1-a_\sigma^2$,
$\mathcal W=\sum p_\sigma/\Xi_\sigma$. The orbit block through first
order is
$$
 -(1+R)\mathcal W\,dt_{\rm phys}^2+
 \sum_\sigma \frac{(R+a_\sigma^2)p_\sigma}{\Xi_\sigma}\,d\phi_\sigma^2+
 \frac{m\Xi^3}{U}\left(\mathcal W dt_{\rm phys}-
            \sum_\sigma\frac{a_\sigma p_\sigma}{\Xi_\sigma}d\phi_\sigma\right)^2.
$$
The meridian coefficient of $d\theta^2$ is $U/[\Xi(1+\delta u)]$.
The radial coefficient of $dx^2$ is $(1-\delta\mu/x)/(4D_0)$,
$D_0=(x-s)^2(x+1+2s)/x$.

Write $\lambda$ for the $T,\psi$ Gram matrix, $D=-e\det\lambda$ and
$b=\lambda_{\psi\psi}$. Then
$$
 [\log D]_\delta=(2+1/x)\mu,\qquad
 [b]_\delta=\left(x+1+\frac d x\left(2+\frac{\Xi}{a^2}+\frac1x\right)\right)\mu.
$$
In particular $[\log b]_\delta$ is $16\mu/3$ at the horizon and tends
to $\mu$ at infinity. The corresponding $[\log D]_\delta$ values are
$11\mu/3$ and $2\mu$, with the horizon value understood after removing
the common double zero. Taking the Schur complement and multiplying by
$D$ gives $4g_3=(1+2\delta\mu)dx^2+xD_0\,d\Omega_2^2$. This is exactly
the prescribed lapse $a=P_1$ and trace $k=0$.

The checker dualizes the resulting connections using the [twist
convention](../matching.md#1-stationary-two-killing-reduction), checks
both derivatives of the twists, then compares the whole Maison variation
in the [horizon frame](../response.md) with the degree-one solution.
The connections themselves can have simple poles as the Gram block
degenerates. The twists in this variation vanish at the horizon.

## Boundary data and uniqueness

Let $U_\infty=2g_{\psi\phi}/b$ at infinity. To first order,
$$
 U_\infty=\mu+\tfrac32\delta q,\qquad
 [g_{t_{\rm phys}\psi}/b]_\delta=\frac{\sqrt e\,\beta}{2}\mu
       =-\frac{168}{125c\sqrt e}\mu .
$$
Equivalently the connection coefficient in front of $-q\,d\phi$ is
$C_{\rm tilt}=-3/4$, and the pole of the frame entry is
$\lim_{t\to1}(1-t)W_{12}=168/125$, with $t=(x-s)/(x-s+c)$.
After division by $b$, writing the angles as
$(\psi,\phi+\delta\beta T)$ and using $U_\infty$ as latitude gives
the unit round cylinder to first order. Thus no physical deformation
of infinity is required by this harmonic alone.

The coefficients quoted here are unique **in the displayed gauge and
frame** among smooth horizon-frame solutions of the degree-one system.
The horizon linear system in [tilt.py](tilt.py), with the Gram symmetry
and the mixed and angular trace constraints, fixes the constant vector
uniquely. Its indicial matrix has no positive integer eigenvalue. Hence
the Taylor recurrence fixes all higher coefficients. A flat difference
vanishes by the bounded-coefficient estimate in logarithmic radius of
[the linear response](../response.md). Changing the rigid frame or
latitude changes the raw boundary entries. The warp perturbation alone
does not specify these coordinate choices.

Run from this directory with assertions enabled.

~~~sh
python3 -B linear_check.py
~~~

