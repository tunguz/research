# Independent transfer for the neutral Kerr mode

The biaxial $j=2$ gravitational sector of the extremal equal-spin Kerr–AdS$_5$ solution at $r_+^2=7/5$, in units of the AdS radius, gives the growing frequency

$$
e^{\sigma t},\qquad
\sigma\simeq 0.00282020163615369383830852185 .
$$

This is a **numerical** result of two-sided shooting with all five constraints and all five gauge directions eliminated. There is no use of Lorenz collocation, stored eigenfunctions, or other perturbation solvers in the computation. The last digits are given for comparison between implementations. The Taylor truncation and finite cutoffs here have no rigorous error bounds. The separate [interval calculation](../kerr_evans/) addresses that question. An optional [symbolic audit](crosscheck.py) compares the underlying differential equations after the fact.

## Independent derivation

Put $s=7/5$, $y=x-s$ with $x=r^2$, $u=\log y$, $a=x+1+2s$, $c=s^2(1+2s)$, $H=x^2+c$ and $E=\sqrt{2s(1+s)^2c}$. The exterior metric is $N^2du^2+h$, with $h$ given by the orthonormal coframe
$$
\theta^0=A\,dt,\quad \theta^1=D(\eta+C\,dt),\quad
\theta^2=R\,d\mu/\sqrt{q},\quad \theta^3=R\sqrt{q}\,d\phi,
$$
$$
q=1-\mu^2,\quad \eta=d\psi+\tfrac12\mu\,d\phi,\quad
N=\tfrac12\sqrt{x/a},\quad A=y\sqrt{a/H},\quad
D=\sqrt{H/x},\quad C=-E/H,\quad R=\sqrt{x}/2 .
$$

Use $e=\operatorname{diag}(-1,1,1,1)$, $\dot\theta=L\theta$, with dot denoting $\partial_u$. The diagonal of $L$ consists of the logarithmic derivatives of $A,D,R,R$, its sole off-diagonal entry is $L_{10}=D\dot C/A$, and $K=(L^T e+eL)/(2N)$. All orbit indices are moved with the timelike orbit metric. The spacelike radial normal gives the following evolution and constraints, including a general radial shift $V$ for the linearization.
$$
\begin{aligned}
\dot h &=2NK+\mathcal L_V h,\\
\dot K &=N(\operatorname{Ric}(h)+4h-\operatorname{tr}(K)K+2Kh^{-1}K)
          -\nabla^2N+\mathcal L_V K,\\
0&=\operatorname{Scal}(h)+12-(\operatorname{tr}K)^2+\operatorname{tr}(K^2),\\
0&=\nabla^b K_{ba}-\nabla_a\operatorname{tr}K .
\end{aligned}
$$
The first two lines refer to coordinate components. Differentiating a matrix of components in the coframe requires subtracting $L^T M+ML$ from the corresponding right side.

[derive.py](derive.py) uses $Q=\delta h$, $P=\delta K-e\,\operatorname{tr}_e(\delta K)$, so $\delta K=P-e\,\operatorname{tr}_e(P)/3$. In particular the trace in this definition uses the fixed background. The lapse and shift perturbations are $n=\delta N$, $X_a=h_{ab}\delta V^b$. For $Y=(3\mu^2-1)/2$, the amplitudes of each symmetric tensor are ordered as

$$
01,\ 11,\ (22+33)/2,\ 03,\ 13,\ 00,\ 02,\ 12,\ (22-33)/2,\ 23.
$$

Each scalar coefficient multiplies $Y$, each mixed base component multiplies $\sqrt q\,Y'$, and the final two multiply $qY''/2$. These are the neutral scalar, vector and traceless tensor harmonics on the base two-sphere. They arise by taking its gradient, dual gradient and symmetric trace-free derivatives. In particular the polar-axis factors are fixed by the smooth angular harmonics. The orbit connection uses $p=D/(2R^2)$ and $\ell=1/R$. The time frame derivative acts by $z=\sigma/A$ since the Hopf charge vanishes. To obtain $\delta\operatorname{Ric}$, the script differentiates
$$
\delta\Gamma_{abc}=\tfrac12(\nabla_bQ_{ca}+\nabla_cQ_{ba}-\nabla_aQ_{bc}),
\qquad \delta\operatorname{Ric}_{ab}
=\nabla^d\delta\Gamma_{dab}-\nabla_b\delta\Gamma^d{}_{ad}.
$$
It checks all projected coefficients as identities in $\mu$ before writing [generated.py](generated.py).

## Physical phase space

Write the five linear constraints as $C_0 Z=0$ for $Z=(Q,P)$, and evolution as $\dot Z=F Z+G(X,n)$. The columns of $G$ give precisely the gauge directions in the data on one orbit. Indeed displacing the orbit by a tangential vector and a normal scalar changes its first and second fundamental forms by their Lie derivatives and normal deformation formulas, the terms proportional to the shift and lapse in the above evolution. This also follows by differentiating the radial evolution after changing the radial flow at a fixed slice. Normal derivatives of a spacetime gauge vector do not affect the induced data. Thus $C_0 G=0$. The radial Bianchi identities propagate the constraints. With independent coordinate conditions $JZ=0$ one gets
$$
(X,n)=-(JG)^{-1}JF Z,\qquad
Z_{\rm new}=[I-G(J_{\rm new}G)^{-1}J_{\rm new}] Z_{\rm old}.
$$
Each gauge is local in the orbit data. A smooth interpolation of the displacement between two overlap slices gives a global representative. A pure gauge projects to zero.

* At the inner end set $Q_{0a}=0$ for all four orbit indices and $P_{11}+P_{22}+P_{33}=0$. Solve the constraints for $Q_{11}+Q_{22}+Q_{33}$ and the four $P_{0a}$. The surviving five components of each tensor are $11-(22+33)/2$, $13$, $12$, $(22-33)/2$ and $23$.
* At the outer end set the last five listed $Q$ amplitudes to zero and solve for the corresponding five $P$ amplitudes. The first five of each are the state.

[endpoints.py](endpoints.py) checks the two determinants in each chart symbolically. In the outer chart these are $8K_{00}\ell^4$ and $288K_{00}\ell^4$, nonzero since $\dot A/A=1+y/(2a)-xy/H>0$. In the inner chart substitution of $s=7/5$ leaves rational functions in $y,z$ whose numerators and denominators have positive coefficients after removal of a fixed sign. This holds for every $y,z>0$. [transfer.py](transfer.py) also checks all twenty evolution components after reconstruction, and the derivative of the change of gauge, by complex-step differentiation.

## End conditions

In the inner chart rescale the surviving state to $W=(Q_{\rm tf},P_{\rm tf}/z)$, where the subscript denotes spatial trace-free components. The symbolic check gives
$$
\dot W=Nz\begin{pmatrix}0&2I\\I/2&0\end{pmatrix}W+O(y)W .
$$
Here $Nz=\sigma\,\dot r_*$, $dr_*/du=N/A$ and $r_*\to-\infty$. The ingoing five-plane has $P_{\rm tf}/z\sim Q_{\rm tf}/2$ and common exponential $e^{\sigma r_*}$. In $y$ after removing that exponential the two blocks satisfy $f'=O(1)(f,g)$, $g'=-2\sigma r_*'g+O(1)(f,g)$ with primes now in $y$. The first equation integrates from an arbitrary $f(0)$ and the second uses the kernel $\exp[-2\sigma(r_*(y)-r_*(t))]$ on $0<t<y$. The kernel is bounded by one and has integral $O(y^2)$, giving a contraction near zero. Repeated integration by parts using $1/r_*'=O(y^2)$ gives successive smooth asymptotics. The complementary homogeneous term blows up. The shift obeys $X_i=O(y)$ for spatial indices and $X_0,n=O(y^2)$ after removing the exponential. In advanced coordinates $\theta^0=A\,dv-N\,du$, the Hopf coordinate absorbs the radial part of $C\,dt$ and $du=dy/y$. The shift and lapse orders therefore allow regular ingoing metric components. The combined exponential is $e^{\sigma v}$.

At infinity the outer ten-dimensional evolution matrix has limit $M_\infty$ with $M_\infty^2=-2M_\infty$, trace $-10$, and
$$
\det (M_\infty)_{QP}=
(\sigma^2+12)(\sigma^2+32)(\sigma^4+44\sigma^2+512)/24576 .
$$
The last five columns span the eigenvalue $-2$ subspace. This is the reflecting, fixed-source solution decaying as $x^{-2}$ in the coframe. The slow exponent is zero and carries boundary metric data. The rescaled outer coefficients are analytic at $1/\sqrt{x}=0$, with no resonance obstructing the fast subspace.

## Numerics and reproducibility

[shoot.py](shoot.py) integrates bases in $u$ with DOP853 and repeated QR using positive diagonal factors. [shooting.csv](shooting.csv) varies both cutoffs, overlap location, matching radius and local tolerance. The inner start is at $y=\sigma\sqrt{2s^3(1+s)}/(2(1+3s)w)$, and the outer at $u=U$. The early runs also use $Q_{\rm tf}=0$ at the finite inner start as a check on the suppression of the complementary solutions. For the run with $w=30$, $U=16$ and match $u=-2$, the oriented matching determinant goes from $+4.15957452\cdot10^{-6}$ at $\sigma=0.0028$ to $-4.06916754\cdot10^{-6}$ at $0.00284$. At the fitted root the two smallest singular values are about $0.134$ and $1.8\cdot10^{-16}$.

[taylor.py](taylor.py) instead derives the reduced coefficient functions symbolically, computes local Taylor series in Arb, and reorthogonalizes at each step. The [order 43](taylor43.txt) and [order 50](taylor50.txt) runs give $0.00282020163615369383830852185036$ and $0.00282020163615369383830852184992$. The logs show iteration, trial frequency and determinant. Midpoints are deliberately taken during this calculation. The displayed Arb radii describe printing of these numbers only. **They give no enclosure of the continuum frequency.**

From this directory, using Python with NumPy, SciPy, SymPy and python-flint, run

~~~sh
python3 derive.py
python3 endpoints.py
python3 transfer.py
python3 shoot.py
python3 taylor.py --order 43 --step .32 --iterations 3 --initial .00282020163615369384 --w 40 --U 24 --bits 192
python3 taylor.py --order 50 --step .31 --iterations 3 --initial .00282020163615369383830852 --w 46 --U 28 --bits 228 --transition=-6.35 --match=-1.65
python3 crosscheck.py
~~~

The last command audits [the separate coordinate reduction](../kerr_evans/reduce.py). It converts the zero-shift, unperturbed-lapse states by a matrix $T$ into the orthonormal $Q,P$ data. For the coordinate formulation's Hamiltonian modification $-\delta\mathcal H\, h/6$ to the Ricci evolution, trace reversal adds $+N e\,\delta\mathcal H/2$ to $\dot P$. With this term included it checks $\dot T+T M_{\rm coord}-M_{\rm ADM}T=0$ in all 400 entries for symbolic radius and growth parameter. At $y=1$ the change of basis between the two pure-gauge maps has determinant $-3\sqrt{266}/190$. The five derivative components dropped from the coordinate junction have ADM constraint minor $-57760\sqrt{24738}/63$. The script checks equality of the two constraint row spaces on derivative data, all exported gauge coefficients and annihilation of the gauge data by the full constraints. This audit does not check the interval remainder estimates.
