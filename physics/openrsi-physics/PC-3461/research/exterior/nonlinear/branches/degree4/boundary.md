# What the round end alone allows in degree four

**Result.** There are genuine stationary, biaxial, circular vacuum Einstein collars of round AdS infinity in which the degree-four coefficient of the outward trace of the second fundamental form has either sign, or is zero, at a prescribed sufficiently distant geodesic cut. One can hold fixed the complete energy and angular momentum **densities** at infinity during this variation. In particular one can choose constant energy and the angular Komar densities of either non-Kerr throat, under the explicit identification below. Their transverse shift is nonzero at its first free order.

The statement concerns **one end**. It gives no induced-metric matching on the cut, no continuation to a horizon, and no counterexample to a global nonexistence theorem. The [numerical mismatch](../audit.md) compares two solutions on a common induced metric close to the horizon. These collars illustrate why an argument about the sign of that mismatch needs to use more than the round conformal geometry, the angular fluxes and the energy. Even all the local Einstein equations near infinity, with those data, leave the sign free.

## A nonlinear scalar identity

Use the [rotation conventions](../obstruction.md) with AdS radius one, time $T$, $t=r_{\rm FG}^{-2}$ and $x=\cos\theta$. Let
$$
 q=1-x^2,\quad \eta=d\psi+x\,d\phi/2,\quad
 \sigma=\eta^2+\tfrac14(dx^2/q+q\,d\phi^2),\quad
 \gamma_0=-dT^2+\sigma .
$$
Write the Fefferman–Graham (FG) form and the reference AdS metric as
$$
 g=\frac{dt^2}{4t^2}+\frac{\gamma(t)}t,\qquad
 \gamma_*(t)=-(1+t/4)^2dT^2+(1-t/4)^2\sigma .
$$
For round analytic FG data let $\gamma=\gamma_*+t^2S+t^3R+O(t^4)$. The freely specified symmetric tensor $S$ is trace-free and divergence-free on $\gamma_0$. Indeed the source-determined trace and divergence cancel after subtracting the AdS coefficient. Likewise the logarithmic obstruction is zero for this source. See the [FG equations and constraints of de Haro, Skenderis and Solodukhin](https://arxiv.org/pdf/hep-th/0002230#page=7).

Use the outward unit normal $-2t\partial_t$ and $K_{ij}=\mathcal L_n(g|_{\rm cut})_{ij}/2$. Put $k=\operatorname{tr}K$, $E=S_{TT}$ and $\Delta=\Delta_\sigma$ with nonpositive spectrum. All index contractions of $S$ below use $\gamma_0$. Then
$$
 \boxed{k-k_*=-t^3 E+t^4\left(\frac{\Delta E}{12}-\frac E3+
                 \frac23 S_{ij}S^{ij}\right)+O(t^5).} \tag{1}
$$
The coefficient at $t^4$ includes the nonlinear term with the Lorentzian contraction. The identity holds at finite boundary amplitudes.

**Derivation.** Let $A=\gamma^{-1}\gamma'$ with the prime denoting $\partial_t$. In mixed indices the shape operator is $I-tA$ and $k=4-t\operatorname{tr}A$. The radial and tangential Einstein equations $\operatorname{Ric}(g)=-4g$ give
$$
 (\operatorname{tr}A)'=-\tfrac12\operatorname{tr}(A^2),\qquad
 2t A'-2A=\operatorname{Ric}(\gamma)^\sharp+
                (\operatorname{tr}A)(I-tA).
$$
For example, in unit outward distance the mixed tangential Ricci tensor equals $t\operatorname{Ric}(\gamma)^\sharp-\partial_n K^i{}_j-kK^i{}_j$. Here sharp on the Ricci tensor uses $\gamma(t)$. Temporarily write $S,R$ also for the mixed tensors using $\gamma_0$. With $L=\operatorname{diag}(1,-1,-1,-1)/2$,
$$
 A_*=L-tI/8+O(t^2),\qquad
 A-A_*=2tS+t^2B+O(t^3),\qquad B=3R-2LS-SL .
$$
Since $\operatorname{tr}(LS)=-E$, the radial equation gives $\operatorname{tr}B=E$ and $\operatorname{tr}R=-2E/3$. The $T,T$ entry of the difference of the tangential equations at order $t^2$ reads
$$
 2B^T{}_T=\Delta E/2+E+2S^T{}_T=\Delta E/2-E .
$$
Indeed the linear Ricci variation of the product cylinder has lower $TT$ component $-\Delta E/2$ by stationarity, and the background time row vanishes. Thus $R^T{}_T=\Delta E/12-2E/3$ and $\operatorname{tr}(LR)=\Delta E/12-E/3$. The $t^2$ coefficient of $\operatorname{tr}(A^2-A_*^2)$ is $4\operatorname{tr}(S^2)+6\operatorname{tr}(LR)$ because $L^2$ is scalar. Integration of the radial equation yields (1).

## Keeping the angular data fixed

Choose arbitrary real analytic functions $w(x),v(x)$ on the closed interval, even and odd respectively for reflection symmetry. Set
$$
 j=w\eta+\tfrac14 qv\,d\phi,\qquad
 S=E\,dT^2+dT\otimes j+j\otimes dT+\Pi .
$$
The one-form $j$ is regular at both axes. Its spatial dual is $(w-xv/2)m_\psi+v m_\phi$, divergence-free since the two fields are Killing and the coefficients are constant along their orbits. Thus the remaining constraints are $\operatorname{tr}_\sigma\Pi=E$ and $\operatorname{div}_\sigma\Pi=0$.

The leading angular shifts in $d\psi+H(d\phi+VdT)+W dT$ are $V=t^2v+O(t^3)$ and $W=t^2(w-xv/2)+O(t^3)$ with $H=x/2+O(t^2)$. The [outward Komar densities](../../gram.md#angular-momentum) at infinity are
$$
 p_\psi=-w,\qquad p_\phi=-xw/2-qv/4.
$$
Indeed in $t$ coordinates the outward direction decreases $t$. The radial factors of the two angular currents are $1/(2t)+O(1)$ and $q/(8t)+O(1)$ multiplying the derivatives of $W$ plus $H$ times that of $V$, and of $V$, respectively. The second density also includes $H$ times the first. This fixes the sign by positive Kerr spin. The charges are constant across each collar by the exact Einstein equations. The pointwise densities on different radial cuts need not be conserved.

For the two [horizon profiles](../../axes.md#input-profiles-and-rods), identify the boundary base coordinate $x$ with the normalized horizon volume coordinate. This is a choice of labels for comparing end data. With $E_H,F_H,b,C,\Gamma,k_H$ as in that note, put
$$
 p=\sqrt{b E_H F_H}\, b k_H/\Gamma,\qquad
 w=-p,\qquad v=-4(C-x/2)p/q .
$$
This matches the two end densities $p,Cp$ exactly. The numerator of $v$ vanishes at both rods. Moreover $v$ cannot vanish identically. Otherwise $C'=1/2$ forces $GP^2$ constant by the twist equation. Substituting $P=\mathrm{const}\,G^{-1/2}$ into the [horizon determinant identity](../../../../../GEOMETRY.md#orbit-space-and-reduction)
$$
 (GP')'+(2G''-G'^2/G)P=0
$$
gives $(\sqrt G)''=0$, impossible for either even nonconstant warp.

For clarity, the regular horizon functions are analytic up to the axes in this application. In the horizon normalization $\Lambda=-1$ let $a$ be an axis, $z=x-a$, $Q=zQ_1$, $f=G''$, $W_H=G'''/G$. The ODEs give
$$
 \begin{aligned}
 G(z)&=G_a+zG'_a+z^2\int_0^1(1-r)f(rz)\,dr,\\
 Q_1(z)&=Q'_a+z\int_0^1(1-r)(-2+6G(rz))\,dr,\\
 W_H(z)&=-10\int_0^1 r^2 Q_1(rz)^2 f(rz)\,dr\,/Q_1(z)^3,\\
 f(z)&=f(0)+z\int_0^1G(rz)W_H(rz)\,dr .
 \end{aligned}
$$
The last map of $f$ is a contraction on the closed unit ball about $f(0)$ in the disk algebra for small disk radius. Indeed $Q'_a\ne0$ gives a uniform inverse bound, the first three formulas have uniformly bounded Lipschitz constants and the final integral has a factor $z$. The same argument applies on a real half-interval, so the smooth solution agrees with the analytic one. Regular positivity of $P$ and the rod relations now give analytic $w,v$. In the interior the ODEs are nonsingular.

## Tuning the fourth Legendre moment

For a scalar $u$ let $[u]_4=(9/2)\int_{-1}^1P_4(x)u(x)\,dx$. Take $Y=P_4(x)$ and $\lambda=80$, so $\Delta Y=-\lambda Y$. Define spatial tensors
$$
 T_Y=\frac{\nabla^2Y+(\lambda-2)Y\sigma}{2\lambda-6},\qquad
 U=\eta^2-\sigma/3,\qquad D=Y\eta^2-T_Y .
$$
The Ricci curvature of the unit three-sphere is $2\sigma$, so the Hessian divergence gives $\operatorname{div}T_Y=0$ and its trace is $Y$. The unit Hopf fibers are geodesic, hence $Y\eta^2$ also has zero divergence. Both $U,D$ are trace-free and divergence-free. Their mixed contraction is
$$
 U:D=\frac{\lambda-4}{2\lambda-6}Y=\frac{38}{77}Y .
$$
Without fixing the local energy one can include $\varepsilon Y$ in $E$ and $\varepsilon T_Y$ in $\Pi$, which leaves the total energy unchanged and tunes the $t^3$ term in (1).

Now fix the **entire** energy density to a constant $E_0$, and leave $w,v$ unchanged. Set
$$
 \Pi=E_0\sigma/3+A U+D
$$
with one free real constant $A$. Since $S_{ij}S^{ij}=E_0^2+\Pi:\Pi-2|j|^2$, $|j|^2=w^2+qv^2/4$ and $U:U=2/3$, formula (1) becomes
$$
 t^{-4}[k]_4 =
 \frac23\left(\frac{76}{77}A+\frac{282852}{5934929}-2[|j|^2]_4\right)+O(t).
 \tag{2}
$$
The rational constant is $[D:D]_4$. Thus the limiting rescaled coefficient is surjective with nonzero derivative. If $A_0$ is its zero, both $A_0+1$ and $A_0-1$ give definite and opposite signs at all sufficiently distant FG cuts. The analytic implicit function theorem also gives $A(t)=A_0+O(t)$ for which the **exact** moment is zero at that cut. This selects a possibly different collar for each cut. It does not imply a single metric on which the moment vanishes at all cuts.

The [calculation](boundary.py) checks the angular contractions and constraints, trace algebra and two exact controls, Schwarzschild-AdS and rotating equal-spin Kerr-AdS. For the [Kerr metric](../../../matching.md#2-background-and-harmonic-gauge), write $X=t r^2$, $d=Ma^2$ and $F=X^3+tX^2+(d-M)t^2 X+dt^3$. The radial equation is $X(X-tX')^2=F$ and the squared tangential volume density is proportional to $XF/t^4$. The script checks (1) directly from these expressions, including the rotational contribution $-2Md$ in $S_{ij}S^{ij}$.

The two example rows use floating-point approximations to the profiles with 80 and 128 Gauss–Legendre nodes. The existence and sign argument does not need those numerical values.

| $\tau$ | $J_\psi$ | $[\lvert j\rvert^2]_4$ | $A_0$ |
|---:|---:|---:|---:|
| −6 | 20.715422635 | 40.54832541 | 82.11542605 |
| +4 | 22.176821691 | −26.56228784 | −53.87186920 |

Even the quadratic term coming from the transverse shift alone has no fixed sign after projection. At constant $w$ and isotropic $\Pi=E_0\sigma/3$ it is $-[qv^2]_4/3$. This equals $8/105$ for $v=x$ and $-8/2431$ for $v=x^5$. The full-density construction above is stronger since it fixes $v$ too.

## Why these are actual solutions

For analytic FG data satisfying the constraints, the local convergence result of [Kichenassamy](https://doi.org/10.1016/S0001-8708(03)00145-2), in the Lorentzian AdS formulation of [Anderson, §2 after (2.10)](https://www.math.stonybrook.edu/~anderson/adsdyn3.pdf#page=4), gives a convergent Einstein solution near the boundary. We apply it only to the analytic, round, log-free case. Uniqueness of the FG coefficients preserves stationarity, torus symmetry, the reflection, and simultaneous reversal of $T,\psi,\phi$. The latter eliminates mixed terms between orbit and base coordinates, giving circularity. The Hopf tensors above are analytic in regular sphere charts, so this construction includes the rods. Compactness of $S^3$ and stationarity give a collar of uniform radial width for each fixed data set.

Here is one justification of the parameter dependence used in (2). The Taylor coefficients $\gamma_m$ at order $t^m$ are polynomials in $A$ of degree at most $m$. Indeed the free coefficient is affine, inverse metrics use a fixed invertible leading term, and the radial equations use products and angular derivatives of lower coefficients. Multiplying the tangential equation by $t$ gives an order-preserving recursion with the angular Ricci term delayed one order. The radial trace row fixes the trace at any higher trace resonance. The linear solves for the remaining coefficients involve only the background. These facts give the polynomial bound by induction.

On any compact real parameter interval containing $A_0$ in its interior, the closed sets defined by $\|\gamma_m\|_{C^2}\le B^{m+1}$ for every $m$ and positive integers $B$ cover the interval by convergence. Use a finite regular sphere atlas and a fixed time slice. By Baire's theorem one bound holds on a real subinterval of length $\ell>0$. For any compact complex parameter disk, interpolate each degree-$m$ coefficient on $m+1$ equally spaced points of that subinterval. If distances to those nodes are bounded by $R$, the resulting bound for $m\ge1$ is
$$
 B^{m+1}(Rm/\ell)^m\,2^m/m!\ \le\
 B(2eBR/\ell)^m .
$$
Consequently the series converges on a common smaller collar with two angular derivatives and analytic dependence on $A,t$. It solves the equations there term by term and permits the scalar projection and implicit-function step. Higher regularity on the open stationary collar also follows from interior elliptic regularity in a timelike stationary chart.

Run **python3 -B boundary.py** here with SymPy and NumPy. This is a written local result outside Lean. No uniform lower bound for the width of the collar or continuation to a prescribed deep wall is asserted.
