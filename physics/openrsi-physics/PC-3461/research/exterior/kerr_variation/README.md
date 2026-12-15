# A negative canonical energy certificate for extremal Kerr–AdS₅

**Result.** At $s=7/5$ there exist smooth, compactly supported, reflection-even
biaxial $j_{\rm angular}=2$ linearized vacuum initial data with strictly
negative canonical energy. The proof uses exact elimination of the constraints
and a computer-assisted sign bound for a one-dimensional integral. It uses no
quasinormal frequency, spectral eigenvector, or numerical background.

Under the [regular reflecting evolution hypotheses](../kerr_admissibility/growth.md),
some such data have odd kinetic energy bounded below by
$a_0\sinh^2(0.0006907\,T)$ with $a_0>0$ in stationary boundary time.
This bound does not identify an individual separated mode or prove
well-posedness of the gravitational initial-boundary value problem.
The result concerns the equal-spin Kerr exterior alone.

## Spatial initial data

Use the [even ADM variables](../qnm_energy/README.md) and
[Kerr conventions](../qnm_kerr/README.md), with AdS radius one. Write
$$
\begin{gathered}
 x=r^2>s=7/5,\quad d=s^2(1+2s),\quad e=2ds(1+s)^2,\quad
 X=x/4,\quad Y=x+d/x,\quad f=4(x-s)^2(x+1+2s)/x,\\
 N=\sqrt{f/(4Y)},\quad \beta^\psi=-\sqrt e/(x^2+d),\quad
 \beta^\phi=0,\quad
 \mu=\cos\theta,\quad Q=1-\mu^2,\quad P=(3\mu^2-1)/2,\quad V=3\mu Q.
\end{gathered}
$$
A prime denotes an $x$ derivative. In particular $\partial_\mu V=-6P$.
Use the following path to take variations at $\epsilon=0$:
$$
\begin{aligned}
 h={}&\alpha^2 dx^2+X e^{2\epsilon bP}
 \left[\frac{(d\mu+\epsilon L V\,dx)^2}{Q}+Q\,d\phi^2\right]
 +Y e^{-4\epsilon bP}
 \left[d\psi+(\mu/2+\epsilon D V)d\phi\right]^2,\\
 &\alpha=f^{-1/2}e^{\epsilon aP},\qquad
 \nu=\sqrt{\det h}=\alpha X\sqrt Y .
\end{aligned}
$$
The path has no spatial torus connection over $(x,\mu)$. Put both diagonal
canonical momentum blocks to zero. For the mixed momenta use
$J_a^A=2\pi^{Ab}\Phi_{ba}$ where $\Phi$ denotes the torus metric. In row order
$x,\mu$ and column order $\psi,\phi$ choose
$$
 \frac{J}{-\sqrt e}=
 \begin{pmatrix}
   1+\epsilon jP & \epsilon l V\\
   \epsilon j' V/6 & \epsilon(3Q^2/4)(l'+j'/12)
 \end{pmatrix}
 \begin{pmatrix}1&\mu/2\\0&1\end{pmatrix}.
$$
Here $j$ is a current profile. At $\epsilon=0$ these expressions reproduce
the stationary data since $J_\psi^x=-(\nu/N) fY(\beta^\psi)'=-\sqrt e$.
Both column divergences vanish exactly, using
$\partial_\mu(3Q^2/4)=-V$. The two horizontal momentum constraints vanish by
block structure and torus invariance. These fields are smooth at the rods.
For example $V\,d\phi$ and $V\partial_\mu$ are smooth on the base sphere.
The current densities use the regular volume element $d\mu\,d\phi\,d\psi$,
the vertical generator $\partial_\psi$ and the horizontal rotation
$\partial_\phi-(\mu/2)\partial_\psi$. The inverse torus metric in
$\pi^{Ab}$ cancels at most one $Q$ in the horizontal current, leaving a
smooth coefficient of the horizontal rotation and, in the $\mu$ row, an
additional factor $Q$ on $\partial_\mu$. All variations are built from $P$,
its gradient and its dual on the two-sphere.

Let $s_{AB}$ be the horizontal $(x,\mu)$ block. In units suppressing a positive
constant the fixed lapse and shift ADM Hamiltonian density on this path is
$$
 N\nu(\mathcal W-R[h]-12)+J_a^A\partial_A\beta^a,\qquad
 \mathcal W=\frac{s_{AB}\Phi^{ab}J_a^A J_b^B}{2\nu^2}.
$$
Only the linearized scalar constraint $\delta(\mathcal W-R[h])=0$ remains.
Stationarity and compact support allow the Hessian to be evaluated on a
path solving the constraints to first order only. The shift term is affine
on this path.

## Eliminate the constraint

Define
$$
 u=\frac1{2x},\quad v=\frac{Y'}{2Y},\quad k=2u+v,\quad
 g=\frac{Y}{8X^2},\quad W=\frac{e}{2X^2Y^2},\quad H=2/X-g+12-W.
$$
In the radial foliation let $\gamma$ be the metric at $dx=0$,
$\xi=\epsilon LV\partial_\mu$, and
$M=\gamma^{-1}(\partial_x\gamma-\mathcal L_\xi\gamma)/2$.
Its trace is $K=k+6\epsilon LP$. The scalar curvature formula is
$$
 R[h]=R[\gamma]-\frac{\operatorname{tr}(M^2)+K^2}{\alpha^2}
 -\frac2\alpha(\partial_x-\xi)(K/\alpha)-\frac2\alpha\Delta_\gamma\alpha .
$$
For clarity, with $B=\epsilon bP$ the angular curvature is
$$
 R[\gamma]=-\frac{e^{-2B}}{X}\partial_\mu(Q_\mu+2Q B_\mu)
 +\frac4X\partial_\mu(Q e^{-2B}B_\mu)
 -g e^{-8B}(1-12\epsilon DP)^2 .
$$
These terms follow respectively from the curvature of the two-sphere base,
the varying circle radius, and the curvature of its connection. Direct
substitution gives
$$
\begin{aligned}
 \delta\mathcal W/P &=2W(j+2b),\\
 \delta R[h]/P &=(2H+12/X)a-4f(u-v)b'+2kf a'\\
 &\quad -16b/X+g(8b+24D)-12f[L'+(u+k)L]-6 f'L .
\end{aligned}
$$
These quotients denote coefficients of the harmonic.
The identity $H=f(2u^2+v^2+k^2+2k')+kf'$ follows from the seed.

The useful combination is **$m=a-6L/k$**. The derivatives of $L$ cancel.
Use any five smooth compactly supported profiles $m,b,D,j,l$ and set
$$
\begin{aligned}
 S={}&2W(j+2b)-2Hm+4f(u-v)b'-2kf m'-8gb
          +(16b-12m)/X-24gD,\\
 T={}&-12(H+6/X)/k+12fk'/k+12f(u+k)+6f',\\
 L={}&-S/T,\qquad a=m+6L/k .
\end{aligned}
$$
This imposes the Hamiltonian constraint $S+TL=0$ pointwise. At $z=1/x$,
$$
 T=\frac{-168(5859375+27000000z+85203125z^2+67032000z^3+
 294079625z^4-115279213z^6)}{125(125+931z^2)(375+931z^2)} .
$$
It is strictly negative since $0<z<1$. Also $k>0$ throughout.
Thus no boundary condition has been traded for a missing constraint.

## Quadratic coefficient

Normalize angular integration by $\langle F\rangle=\tfrac52\int_{-1}^1 F\,d\mu$,
so $\langle P^2\rangle=1$, $\langle V^2/Q\rangle=6$ and
$\langle Q^2\rangle=8/3$. As $N\nu_0=x/8$, after dropping an overall positive
factor the energy is
$$
 I=\int_s^\infty x(\mathcal M-\mathcal A-\mathcal R)\,dx .
$$
Here the terms are the quadratic coefficients of
$e^{\epsilon aP}\mathcal W$, $e^{\epsilon aP}(R[\gamma]+12)$, and the
remaining curvature after integration by parts. They are
$$
\begin{aligned}
 \mathcal M &= W\left[\frac{(a+4b)^2}2+2j(a+4b)+j^2+\frac{6Y}X(l-D)^2
 +f\left(\frac X6(j'+6L)^2+\frac{3Y}2(l'+j'/12)^2\right)\right],\\
 \mathcal A &=\frac{a^2-16ab-20b^2}{X}
   -g\left[\frac{(a-8b)^2}2-24D(a-8b)+144D^2\right]+6a^2,\\
 \mathcal R &= \frac H2a^2-6f'aL+f\left[
   4(u-v)ab'-6(b')^2-\frac{3Y}X(D'-L/2)^2
   -12b'L+6L^2+24(u-v)Lb-12uaL\right].
\end{aligned}
$$
In particular the $\Delta_\gamma\alpha$ integral vanishes at each radius.
The radial expression follows by integrating the normal derivative of
$K/\alpha$ by parts, leaving the angular average of
$$
 f e^{-\epsilon aP}\big[K^2-\operatorname{tr}(M^2)+2(N'/N)K\big].
$$
The linear coefficient of $\operatorname{tr}(M^2)$ is
$[4(u-v)b'+12uL]P$ and the averaged quadratic coefficient is
$2(b'+3L)^2+12L^2+4(b')^2-24(u-v)Lb+3Y(D'-L/2)^2/X$.
The constant terms simplify using
$H=f(k^2-2u^2-v^2+2kN'/N)$.
The raw Hamiltonian integrand before radial integration by parts differs
from the one above by $2[x f(ka^2/2-6La)]'$ in the same normalization.

## Compact test and rigorous sign

The trial is specified entirely by [trial.txt](trial.txt) and the following
rule. All decimal entries are rationals. On $x=s+2^n(1+t)$,
$-14\le n\le 11$, $0\le t\le1$, interpolate the five columns
$(x^2m,x^2 b,x^2 D,j,l)$ by degree at most four at $t=0,1/4,1/2,3/4,1$.
Use rows $4(n+14)$ through $4(n+14)+4$ with zero-based numbering.
The last row is $(1,0,0,0,0)$. Set $R_0=s+4096$.
On each of the next 100 panels $x=R_0 2^n(1+t)$,
$0\le n<100$, take $x^2m=1-(n+t)/100$ and the other four profiles zero.
Set everything zero outside these 126 panels. The long cutoff is useful
because the leading cost of changing $x^2m$ near infinity is proportional
to its squared derivative in logarithmic radius. The table was found
by minimizing a discretized quadratic form on compact radial splines
with this last profile free at $R_0$. Its discovery process plays no role
in the sign test.

[certify.py](certify.py) applies Arb ball integration to each panel via
[energy.py](energy.py). Interpolation and differentiation use rational
polynomials. Each integrand is meromorphic in complex $t$ with divisions
evaluated by ball arithmetic, so the analytic callback needs no branch
choice. The complete enclosures on python-flint 0.6.0 were

~~~text
interior [-0.02053611574 +/- 4.17e-12]
exterior [0.00641406313 +/- 6.40e-12]
total [-0.01412205261 +/- 3.54e-12]
~~~

This gives $I<-0.014$ for the **reduced** form. To pass to actual smooth
data, the five inputs extended by zero are continuous and piecewise smooth
with compact support in $(s,\infty)$. Approximate them in $H^1$ by smooth
functions supported on a fixed, slightly enlarged compact interval.
The solved $a,L$ depend linearly on values and first derivatives with
smooth bounded coefficients there. Consequently the reduced integral is
continuous in this $H^1$ topology. For all sufficiently close approximants
the energy is still negative. Reconstruct $a,L$ **after** smoothing, so
every constraint holds exactly. No curvature is evaluated on a metric
with jumps. All surface charges vanish by compact support. A gauge variation
cannot have this negative Hessian, by the stationary constraint pairing.

## Conditional growth bound

For a second trial, replace the table by [rate.txt](rate.txt) with
everything else unchanged. This trial was found by minimizing a discretized
energy quotient on piecewise quartics. With the same angular normalization,
the two stream potentials of the
[functional bound](../kerr_admissibility/growth.md#a-bounded-functional-on-odd-data)
are
$$
 (Y_\psi,Y_\phi)=-\sqrt e\left(
 -jV/6,\ -\mu j V/12-\tfrac34 Q^2(l+j/12)\right).
$$
Their $\mu$ derivatives reproduce the radial current variations, and
minus their $x$ derivatives reproduce the latitude currents. Using
$\nu_0/(2N)=XY/f$ and $\det s/(N\nu_0)=2/(fQ)$ gives the dual integral
$$
 J_*=\int_s^\infty\left[
 \frac{XY}{f}\left(4a^2+24b^2+12XfL^2+\frac{12Y}{X}D^2\right)
 +\frac{2e}f\left(\frac{j^2}{6Y}+\frac{3}{2X}(l+j/12)^2\right)
 \right]dx .
$$
Per unit angle periods with the Newton constant suppressed, the **second
derivative** of the Hamiltonian is $I/10$, since the angular integral
contributes $2/5$ and $N\nu_0=x/8$. The dual bound has $c^2=2J_*/5$.
The rate in the evolution estimate is therefore
$\sqrt{-I/(4J_*)}$. The same script encloses both forms.

~~~text
total [-0.00950887922 +/- 6.43e-12]
dual integral [4981.927790781 +/- 4.35e-10]
conditional growth rate bound [0.000690773957 +/- 2.25e-13]
~~~

The additional integral is also continuous under the compact $H^1$
smoothing above. Thus smooth initial data exist for which
$a_0=-I/10>0$ and $\sqrt{a_0}/c>0.0006907$. The stated kinetic energy
lower bound follows on the interval of regular evolution. The number
$0.0006907$ is a lower bound from a trial, with no assertion of optimality.

## Reproduction and additional checks

Run these commands from this directory with python-flint and SymPy installed.

~~~sh
python3 -B certify.py
python3 -B tensor_check.py
~~~

[tensor_check.py](tensor_check.py) verifies the two rational identities for
$H$ and the polynomial for $T$ symbolically. It also computes the four-dimensional
spatial Riemann contraction directly for rational test jets at $x=9/5,3,43$
and five latitudes each. It solves the unsimplified constraint for $j$,
checks the linear scalar constraint in coordinates, and compares the
angularly averaged raw quadratic coefficient with the reduced formula
including the radial divergence. These finite checks are safeguards against
transcription errors. The general angular reduction is the calculation
above. The sign certificate relies on Arb and the stated ADM argument,
and has not been formalized in Lean.
