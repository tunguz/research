# Quadratic folds of the AdS ray projection

This note strengthens the critical point conclusion of
[ADS_RAY_MULTIPLICITY.md](ADS_RAY_MULTIPLICITY.md). Keep all
notation there, especially the first-axis coordinates
\(X=-\log(LJ),\ H=\log(J/L)/6\), the angular band and the two
outward angle integers \(k_L,k_R\).

**Theorem.** Fix \(K_0\) strictly between 0 and \(K_*=32/729\).
At all sufficiently large orders \(n\), for **each** sign of
\(W(0)\) the projection to \(L,J\) on the component containing
the affine resonances has at least \(n-C(K_0)\) distinct
nondegenerate folds. These can all be taken on
\(X=X_d(K_0)\), with
\[
 |K-K_0|=o(e_n(K_0))\quad\text{along the long-wing limit (1) below},
 \qquad |H-H_d(K_0)|=O(e_n(K_0)),
\quad
 e_n(K_0)=\exp\!\left(-\frac{\pi(n+1)\gamma}{2\omega}\right).
\]
Here a fold means a point with local analytic coordinates in source
and target in which the projection is \((u,v)\mapsto(u,v^2)\).
The count refers to fold **points** on the indicated section. We
do not count different connected portions of the critical set.

The proof identifies the exact periodic factor from central scattering,
then proves convergence through two derivatives in the relevant
parameters. The [symbolic checks](verify_ads_folds.py) concern the
algebra in the first two sections.

## 1. Monodromy and the quadratic form of the central mode

Use the central matrix \(D_c\) and positive form \(I(\theta)\)
from [the two-sided calculation](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities).
Write \(k=\omega/\gamma\), and let \(\rho\) be the inner product of
the two unit vectors in the directions of the columns of \(D_c\).
We claim
\[
 \boxed{\displaystyle
 |\rho|=\operatorname{sech}(\pi k),\qquad
 I(\theta)+I(-\theta)=c_0\left(|D_c e_\theta|^2+
                                      |D_c e_{-\theta}|^2\right)}
\]
for a positive \(c_0\) depending on \(K\) and the chosen rotation basis.
Here \(e_\theta=(\cos\theta,-\sin\theta)\).

For the first assertion use the scalar reduction
[at the central orbit](ADS_RAY_MULTIPLICITY.md#3-nonzero-reflection-in-the-central-linear-equation).
In this section \(t=\gamma s\). Write
\[
 V=\operatorname{sech}^2 t,\quad a=\tanh t,\quad
 D=k^2-V/4,\qquad Y''+D Y=0,\qquad Y=\sqrt{\cosh t}\,\Delta F .
\]
Let \(P_+\) and \(P_-\) be the transfers from central coordinates
to the free vectors of \((Y,Y'/k)\) at \(+\infty\) and
\(-\infty\), with the clockwise rotation of angle \(kt\)
removed. By the conformality argument in that reduction, \(P_+\)
differs from \(D_c\) by left multiplication by a scalar times
an orthogonal matrix. By parity of the central column solutions,
\[
 P_-=J P_+J,\qquad J=\operatorname{diag}(1,-1).
\]

Put \(B=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\),
\(S_\pm=P_\pm^{-1}B P_\pm\), and \(c=\cosh(\pi k),\
s_1=\sinh(\pi k)\). In the coordinate \(z=(1-\tanh t)/2\),
\(t=\tfrac12\log((1-z)/z)\) changes by \(-\pi i\) and \(+\pi i\)
on positive loops about \(0\) and 1 respectively, based along
the real interval. The corresponding continuation matrices on
the central data are
\[
            M_0=c\,\mathrm{Id}-i s_1 S_+,\qquad
            M_1=c\,\mathrm{Id}+i s_1 S_- .
\]
Indeed in the independent local Frobenius basis the continuation
acts by the multipliers of the two traveling waves, since the
other factors in the Frobenius solutions are single-valued
analytic units. On the free vectors these multipliers act by
the indicated complex changes in the angle \(kt\).

We have \(S_-=-J S_+ J\). Upon rescaling the two initial columns
to make their free vectors unit, \(S_+\) equals, up to an overall
sign,
\[
          \frac1{\sqrt{1-\rho^2}}
            \begin{pmatrix}\rho&1\\-1&-\rho\end{pmatrix}.
\]
The rescaling just conjugates both continuation matrices by
the same diagonal matrix. Thus
\[
 \operatorname{tr}(M_0 M_1)
   = 2 c^2-2 s_1^2\frac{1+\rho^2}{1-\rho^2}
   = 2-4s_1^2\frac{\rho^2}{1-\rho^2}.
\]
At infinity both eigenvalues are \(-1\) by the indicial
calculation for (7) of the multiplicity proof. The trace is
therefore \(-2\), proving the first formula.

For the second formula take central vector \(e_\theta\).
The integral \(I(-\theta)\) supplies the negative half of the
corresponding whole-line integral by the same parity relation.
Since the variation of \(v\) in that integral is
\((\Delta F)_s\), we have
\[
 \frac{I(\theta)+I(-\theta)}{3\gamma}
   = \int_{\mathbb R} V(Y'-aY/2)^2\,dt
   = \int_{\mathbb R}\big[(k^2+5/4)V-2V^2\big]Y^2\,dt .
\]
For the second equality integrate by parts, using
\(V''=4V-6V^2,\ (Va)'=3V^2-2V\) and the equation.
All boundary terms vanish by exponential decay of \(V,V'\)
and boundedness of \(Y,Y'\). Now
\[
 \begin{aligned}
 \left[a''Y^2-2a'YY'+2a(Y'^2+D Y^2)\right]'
    &=(a'''+4a'D+2aD')Y^2\\
    &=4\big[(k^2+5/4)V-2V^2\big]Y^2 .
 \end{aligned}
\]
At the two infinities the bracket tends to
\(\pm2k^2 |P_\pm e_\theta|^2\) respectively. This proves the
second formula, using \(P_-=J P_+J\) and conformality.

## 2. Shape of the limiting periodic factor

Let \(\alpha,\beta>0\) denote the column lengths of \(D_c\).
Define the increasing angle \(t=t(\theta)\) of
\((\alpha\cos\theta,\beta\sin\theta)\) in ordinary counterclockwise
orientation, with \(t(0)=0\). Now \(t\) is an angular coordinate.
Put \(N=\alpha^2\cos^2\theta+\beta^2\sin^2\theta\).
Then
\[
  t'=\alpha\beta/N,\qquad
  |D_c e_{\pm\theta}|^2=N(1\mp\rho\sin 2t).
\]
For \(\Psi=\psi(\theta)+\psi(-\theta)\), (12) of
[the angle calculation](FIXED_K_TAIL.md#4-phase-and-scale-at-the-outer-axis)
gives
\[
 \frac{d\Psi}{dt}=
     \frac{2\rho\sqrt{1-\rho^2}\sin 2t}{1-\rho^2\sin^2 2t}.
\]
Integrating and inserting section 1 into
[the amplitude formula (4)](ADS_RAY_MULTIPLICITY.md#2-the-first-mode-amplitude)
yields a positive constant \(C_0\) such that
\[
 \boxed{\displaystyle
 M_K(\theta)^2=C_0(1+\rho\sin 2t)
   \exp\!\left[-\frac1k\arctan
       \frac{\rho\cos 2t}{\sqrt{1-\rho^2}}\right].}
\]
For \(x=2t\) the derivative of the log of the right side is
\[
   \rho\,\frac{(1-\rho\sin x)\cos x+
              k^{-1}\sqrt{1-\rho^2}\sin x}{1-\rho^2\sin^2 x}.
\]
There is no zero at \(\sin x=0\). The remaining equation is
\[
             \cot x-\rho\cos x=-k^{-1}\sqrt{1-\rho^2}.
\]
Between successive multiples of \(\pi\) the left side decreases
from \(+\infty\) to \(-\infty\) with strictly negative derivative,
since \(|\rho|<1\). Also \(\rho\ne0\) by section 1. Thus there
is one nondegenerate maximum and one nondegenerate minimum of
\(M_K\) in each period of length \(\pi\) in \(\theta\).
In particular \(\theta=0,\pi,2\pi\) are regular values of the
parameter in the sense that \(M_K'\) is nonzero there.

## 3. Uniform derivatives after magnification

We show that the convergence in (12) of
[the multiplicity proof](ADS_RAY_MULTIPLICITY.md#5-intersections-and-their-count)
holds in \(C^2\) in the same coordinates on compact parameter
rectangles. Use
\[
   k_L+k_R=n+1,\qquad k_R\to\infty,\qquad k_L-k_R\to\infty ,
                                                              \tag{1}
\]
\(e=e_n(K_0),\ K=K_0+s e\), and a fixed parity of \(k_L\).
It is enough to obtain uniform bounds on small complex neighborhoods
for the two **scaled** coordinates
\[
                    \frac{X-X_d(K_0)}{e},\qquad
                    \frac{H-H_d(K_0)}{e} .                   \tag{2}
\]
Indeed uniform convergence on real rectangles and Cauchy bounds
on three derivatives imply uniform convergence with two derivatives
on smaller real rectangles by finite differences. Any desired
rectangle can first be enlarged slightly.

### Complex parameter bounds for the two wings

At real base parameters use the real solved lengths
\(T_i^0\) and central amplitude scale
\(\epsilon=(e^{-\gamma_0 T_L^0}+e^{-\gamma_0 T_R^0})^{1/2}\),
\(\gamma_0=\gamma(K_0)\). Allow small complex changes in
\(T_i-T_i^0,\ \delta/\epsilon,\ s,\theta\). On each wing use
the real interval \(0\le t\le T_i^0\) with the time in the
equations rescaled by \(T_i/T_i^0\). We write \(T^0,T\) on a
single wing. The bounds (9) and the complex parameter argument
of [FIXED_K_TAIL.md](FIXED_K_TAIL.md#the-central-boundary-problem)
then hold with \(\gamma_0,T^0\) in the weights. To check the
additional change in \(K\), both \(\gamma,\omega\) differ from
their real base values by \(O(e)\), and \(n e\to0\).
Thus the scalar exponential weights are comparable, imaginary
rotation angles are bounded and the rescaled reference
\(\tanh(\gamma Tt/T^0)\) stays in the regular complex neighborhood.
The constant propagators and their inverses after removing
exponential growth or decay stay bounded. The integrable
perturbations in the kernel estimates and the same small
contraction bounds therefore persist. The analytic end section
and its inverse data extend on fixed neighborhoods as well,
since \(K\) stays near the fixed interior value \(K_0\).

The angle equations and the divided central velocity sum used
in (2) of the multiplicity proof have bounded holomorphic
extensions in these small disks. For the latter divide by
\(\epsilon^2\), using the estimate at the crossing for \(p\).
For the former use local angles of the scaled vector
\(e^{\gamma_0 T^0/2}\Gamma(T)/\delta\), with scale zero
interpreted by the linear propagator. This vector is bounded
and its norm is bounded below at the real centers by the
invertible leading transfer. A uniform smaller disk suffices
for the analytic radial factor and angle there, subtracting
the large lifted constant. The exact angular equations may
also be composed with the fixed invertible linear change on
the terminal angle used in (11) of the tail proof. This does
not affect the uniform inverse bounds at equality.
The three solved-variable derivatives have uniformly bounded
inverse at the real centers by the triangular limiting system
in [the central charts](ADS_RAY_MULTIPLICITY.md#1-central-phase-as-a-free-parameter).
Cauchy estimates and the analytic implicit function theorem
therefore give fixed small complex neighborhoods of \(s,\theta\)
with all these bounds for the matched solutions.

### Size at the left terminal section

Here \(T^0=T_L^0\) for the final application. At the left
section the bound on \(\Gamma\) already gives
\(O(\epsilon e^{-\gamma_0 T^0/2})=O(e)\) by (1) and the two
phase equations. To obtain the same bound for the remaining
state coordinate, compare on the whole wing with the affine
outgoing orbit
\[
     (r_a(t),p_a(t),0)=
     (r_e(Tt/T^0-T),p_e(Tt/T^0-T),0)
\]
at this \(K\). It ends at the same velocity section \(p=-p_0\).
Its coefficients satisfy
\[
 |r_a-2\gamma|+|p_a|\lesssim p_0 e^{-\gamma_0(T^0-t)}
\]
on these neighborhoods, by the explicit affine formula before
(7) of the tail proof. The section size \(p_0\) is fixed small.

Use the weight
\[
                 w(t)=e^{-3\gamma_0 t/2}
                                  +\epsilon e^{-\gamma_0 t/2}.
\]
We claim \(|r-r_a|+|p-p_a|\lesssim w(t)\).
The initial \(r\)-difference is bounded and the terminal
\(p\)-difference is zero. In the difference equations from
(1), (4) of the tail proof the scalar forward coefficient for
\(r-r_a\) can be taken to be
\(-(T/T^0)(r+r_a)/2\), and the scalar backward coefficient for
\(p-p_a\) to be \((T/T^0)r/2\). Their kernels are bounded by
\(C e^{-2\gamma_0(t-u)}\) forward and
\(C e^{-\gamma_0(u-t)}\) backward. Indeed the integral of
\(|r-2\gamma|+|r_a-2\gamma|\) is uniformly bounded by the wing
and affine estimates and the integrable hyperbolic tangent
tail. Both kernels preserve \(w\) up to a fixed multiplier,
and the forward initial datum contributes at most \(Cw\).

For the remaining terms,
\[
 |G-G_a|\lesssim |p-p_a|+|\Gamma|+p_0|r-r_a| .
\]
To verify it, first change only \(p,\Gamma\), then change
\(r\) at \(p=p_a,\Gamma=0\), using that \(G=m\) along
\(p=\Gamma=0\). In the \(p\) equation the remaining terms are
bounded by \(C(p_0+\epsilon)(|r-r_a|+|p-p_a|+|\Gamma|)\)
by quadratic vanishing of \(Z\) and the explicit term
\(p_a(r-r_a)/2\). These estimates apply on the full compact
reference segment in the analytic energy coordinates. Since
\(|\Gamma|\lesssim\epsilon e^{-\gamma_0t/2}\), the claimed
weighted bounds follow by taking the weighted sup norms and
absorbing small coefficients, first in the \(p\) estimate
and then in the \(r\) estimate. The constants in the kernel
bounds remain bounded as \(p_0\) is decreased in the small
reference box.

Now \(w(T_L^0)=O(e)\) because
\(T_L^0+T_R^0=\pi(n+1)/\omega(K_0)+O(1)\) and
\(T_L^0>T_R^0\). The analytic inverse end map thus gives
\(X-X_d(K)=O(e),\ H-H_d(K)=O(e)\) on the complex neighborhoods.
For example one can recover the axis mode parameter by a
single linear projection of the section vector on its nonzero
end tangent, inverting that projection together with \(r\).
The analytic end map applied to these data agrees with the
matched solution on the real set. This proves the claimed
uniform bounds on (2) and hence the \(C^2\) convergence.

## 4. Fold count

Take \(0\le\theta\le2\pi,\ |s|\le1\). In (2) the first
coordinate converges in \(C^2\) to \(s X_d'(K_0)\), with
\(X_d'(K_0)>0\), so its zero level is a unique graph
\(s=s(\theta)=o_{C^2}(1)\). On the graph the second scaled
coordinate converges in \(C^2\) to
\[
                 (-1)^{k_L} M_{K_0}(\theta)/c_d(K_0).
\]
By section 2 this function has exactly four simple critical
points in the open interval and none at its ends. Consequently
the same is true on each exact graph for large indices in (1).
At each such critical point use the first scaled coordinate
as one local coordinate. In the second coordinate the first
angle derivative vanishes and the second does not. Solving
for the critical angle as a function of the first coordinate,
subtracting the critical value and factoring the square gives
the analytic fold normal form, after a local sign change and
an analytic square root of a positive unit.

As in the count in [ADS_RAY_MULTIPLICITY.md](ADS_RAY_MULTIPLICITY.md),
one sufficiently large constant lower bound on both \(k_R\)
and \(k_L-k_R\) suffices by the sequential statement. There
are \(n/4+O(1)\) eligible pairs for either parity of \(k_L\)
at each large order, with distinct profiles across these
charts on the open angle interval. This gives the asserted
number of folds for each sign.
