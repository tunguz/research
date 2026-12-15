# A quadratic restriction on individual exteriors near Kerr

At the order-one equal-spin Kerr seed, a nonzero deformation of the even horizon cannot have arbitrarily little effect on a **strong norm of the whole exterior**. More precisely, in the charts and norm below there are constants $C,\eta>0$ such that a smooth exact stationary biaxial Einstein exterior with a round end and the even order-one horizon satisfies
$$
                    |\tau|\le C\delta^2
          \quad\text{if}\quad |\tau|+\delta<\eta .
$$
Here $\tau=(G'''/G)'(0)$ and $\delta$ measures the deviation of the exterior from that fixed Kerr solution. In particular this excludes any sequence of nonzero departures with $\delta=o(\sqrt{|\tau|})$. No differentiability in a family parameter is used. The [family argument](../../families.md) has a stronger conclusion when a smooth family has a first nonzero horizon Taylor coefficient.

This is a local one-channel estimate. It leaves open a departure of size $\sqrt{|\tau|}$ or larger, loss of regularity or failure of the chart hypotheses. The constant is not evaluated. There is no numerical bound here for $\tau=-6$ or $+4$.

## 1. An estimate with forcing

Use the balanced 18-vector system of the [interval transfer test](../axes_transfer.md), with $s=7/5$, $L=20$, $t=(x-s)/(x-s+1+3s)$ and $x$ the squared background radius. The vector stacks $Y,P$ in row order. Use the corresponding matrix $A=A_0+u A_1+u^2 A_2$ on each half, $u=t$ at the horizon and $u=1-t$ at infinity, including the sign reversal in the latter matrix. For any two smooth vectors on $0\le u\le1/2$ put
$$
 f_i=u(1-u)v_i'-A_i(u)v_i,\qquad
 \beta=-\tfrac12(Y_H(0))_{22},\qquad i=H,O .
$$
Require $v_O(0)=0$. Then
$$
 1.7629|\beta|
 \le \|v_H(1/2)-v_O(1/2)\|_\infty+
 C_1(\|f_H\|_{C^4}+\|f_O\|_{C^4}). \tag{1}
$$

**Proof.** Work on one half. Write the Taylor coefficients of $v$ through degree three as $v_j$, with negative indices zero. The linear map to the corresponding jet of $f$ is
$$
 (jI-A_0)v_j-((j-1)I+A_1)v_{j-1}-A_2v_{j-2}.
$$
At the horizon its rank is 71 on 72 components. The kernel is one-dimensional and fixing $\beta$ removes that freedom. At the outer end set $v_0=0$ and take orders 1 to 3 jointly. The map has rank 45 on 54 components. [Exact algebra](quadratic.py) checks both statements including the amplitude normalization.

Choose a homogeneous jet at the horizon of amplitude $\beta$, and at the outer end project the joint jet orthogonally onto the kernel. On both halves the change is bounded by a fixed multiple of $\|f\|_{C^3}$ by inversion on a finite-dimensional complement. This treats the resonant outer orders together. Each homogeneous jet extends to an actual homogeneous solution $v^*$ through the midpoint by the [convergent series construction](../axes_transfer.md#the-two-local-solution-spaces). At the horizon only the exponent zero column is needed.

Subtract $v^*$ and the degree-three Taylor polynomial $p$ of $v-v^*$. The remainder $r$ is $O(u^4)$ and its defect is $O(u^4\|f\|_{C^4})$ by Taylor's theorem applied to $f-u(1-u)p'+Ap$. To get a **uniform** bound on $r/u^4$, let $l=\log u$ and $q=r/u^4$. Its equation is
$$
 \partial_l q=(A_0-4I+O(e^l))q+O(\|f\|_{C^4}).
$$
The largest real part of an eigenvalue of $A_0$ is less than $7/2$ at both ends. Thus the forward exponential of $A_0-4I$ is bounded by $C_2 e^{-\Delta l/4}$, including any polynomial factors from Jordan blocks. The same bound with a larger constant holds for the variable-coefficient propagator by variation of constants and Grönwall, since $e^l$ is integrable up to $\log(1/2)$. Send the initial $l$ to $-\infty$ using boundedness of $q$. This gives $\|q\|_\infty\le C_3\|f\|_{C^4}$. In particular the midpoint error relative to $v^*$ has this bound with another fixed constant. The [certified homogeneous gap](../axes_transfer.md) for the two $v^*$ now proves (1).

## 2. Which exterior norm is meant?

Use the spherical cover, fixed primitive rotations, stationary vacuum equations $\operatorname{Ric}=-4g$, regular axes and a smooth degenerate Killing horizon as in [stationary matching](../../matching.md). Assume the horizon belongs to the smooth local even order-one branch parameterized by $\tau$ and use its normalized volume label $\mu$ there. Use two stationary quotient charts extending slightly beyond their respective closed halves, with a common compact overlap around $t=1/2$. Each reduction uses a timelike Killing plane on its open half and the Hopf field as second generator. The fields are $\lambda,w,g_3$ of [matching §1](../../matching.md#1-stationary-two-killing-reduction). Subscripts 0 below refer to Kerr.

Take $\delta$ to bound the following finitely many $C^k$ differences from the seed for sufficiently large fixed $k$, in the compact radial variables and smooth angular patches. All factored fields must extend smoothly to the ends. Equivalently one can take the maximum of these norms. These are explicit regularity and comparison assumptions on a proposed sequence.

* In the inner chart take the first generator to be $\chi-\Omega_H(0)m_\psi$, fixing the coefficients of the horizon generator $\chi$ in this pair. Use $y=x-s$. Compare the Gram components in the $(\chi,m_\psi)$ frame divided by $y^2,y,1$ in order $\chi\chi,\chi\psi,\psi\psi$. Set each twist's horizon constant to its background value and compare the differences divided by $y^2,y$ in the $\chi,\psi$ slots. Compare the $xx,xA,AB$ blocks of $g_3$ divided by $1,y,y^2$. Use nondegenerate factored limits as at Kerr.
* In the outer chart use the nonrotating frame and round boundary with common radial gauge. Require $\lambda-\lambda_0=O(\delta/x)$, $w-w_0=O(\delta)$ after choosing constants, and $(g_3-g_{30})_{xx}=O(\delta/x^2)$, $(g_3-g_{30})_{xA}=0$, $(g_3-g_{30})_{AB}=O(B\delta/x^2)$ where $B=y^2(x+1+2s)$. These bounds apply in $C^k$ **after** removing the indicated radial powers. One may use a common Fefferman–Graham radial coordinate expressed in terms of the background $x$.
* On the overlap compare the five-dimensional metrics in regular patches and the stationary identifications, including their transition relative to the seed. Require $O(\delta)$ closeness in $C^k$. Allow a constant change of time scale and constant tilts along both torus directions of size $O(\delta)$, preserving the angular lattice and labels. Twists are determined by the metric there up to additive constants.

These strong assumptions avoid having to deduce a uniform topology of convergence from small horizon data alone.

## 3. Applying the estimate to a finite difference

In each chart take the first differential of the Maison map at the background applied to the actual differences $(\lambda-\lambda_0,w-w_0)$. Take $g_3-g_{30}$ as the base variation. Apply the **linear** degree-four polar gauge of [matching §2](../../matching.md#2-background-and-harmonic-gauge), then the [frozen triangular frame](../../response.md#compact-radial-system) and the constant balance of the transfer test. Define $P=\dot Y+[Z-\mathcal D,Y]$ with the dot in the direction of increasing $t$ on both halves. These linear operations define $v_H,v_O$ without assuming a solution family.

The factorizations above ensure smooth $v_H$ by [matching §3](../../matching.md#3-smoothness-at-the-degenerate-horizon), including the $O(y)$ radial polar displacement. At the outer end the displacement is $O(1)$ and the triangular conjugation yields $Y,P=O(1/x)$ by the [outer estimates](../axes_transfer.md#end-conditions-and-scope). Thus $v_O(0)=0$. The same arguments apply to finite differences because only the background and the linear operations just described enter.

On the overlap the difference of the two vectors at the midpoint is $O(\delta^2)$. To see this, expand the changed reduction and pullback to first order at the common background. A base diffeomorphism contributes its Lie derivative, which the unique linear polar gauge cancels in this channel. Vertical gauge translations leave the reduced fields unchanged. Twist constants have degree zero. A rigid frame change has only degrees zero and one by [matching §3](../../matching.md#3-smoothness-at-the-degenerate-horizon), including the curl of the change of the angular connection. For the twists this statement can first be applied to their differentials and then integrated in the degree-four harmonic, where there is no constant ambiguity. The quadratic Taylor remainder is uniform with enough derivatives on the compact overlap.

**Defect at each end.** On the open half the map from the linear variations to $f$ factors through the linearized reduced Einstein equations by local differential operations and angular projection. In detail, after polar gauge fixing the trace-free angular row determines the $xx$ coefficient algebraically, since its tensor harmonic is nonzero. Subtract the contributions of this coefficient, including its derivatives, from the mixed and matrix rows. The mixed row now gives $k'$ and the matrix row after this substitution is precisely the equation for $P$. The first equation holds by its definition. The linearized residual is gauge invariant at the background solution. This elimination needs no radial inverse, and division by the angular eigenvalues involves fixed nonzero numbers.

Here is a way to control apparent singular factors in that reasoning. The exact reduced residual vanishes. Its linearization on the differences equals minus its Taylor remainder. All operations in the preceding elimination and [reduced equations](../../matching.md#1-stationary-two-killing-reduction) use finite derivatives, angular projections, and smooth coefficients with at most finite radial poles after factoring the specified powers. In particular the inverses can be formed using cofactors and the nonzero factored determinants. Thus some fixed integer $N$ clears every pole in the expression for the eliminated remainder. With $k$ at least $N+4$ plus the total differential order in this calculation, ordinary Taylor estimates in the factored fields give
$$
                     \|u^N f\|_{C^{N+4}}=O(\delta^2).
$$
The Taylor estimates can be taken along the straight segment in the factored variables, whose leading determinants stay nonzero for small $\delta$. The auxiliary $f$ itself is already smooth from its definition in terms of $v$. Hence the first $N$ Taylor coefficients of $u^N f$ vanish. Taylor's integral remainder, differentiated through order four after division by $u^N$, gives $\|f\|_{C^4}=O(\delta^2)$.

Finally in the moving frame the horizon 22 entry is exactly the degree-four coefficient of $(b-b_0)/b_0$ for $b=g(m_\psi,m_\psi)$. The radial gauge displacement vanishes there and $b_0$ is constant on the section. In the frozen frame $A_0v_H(0)=-f_H(0)=O(\delta^2)$, so $Y_H(0)$ is within $O(\delta^2)$ of the lower triangular zero-mode matrix checked in [quadratic.py](quadratic.py). The change between frames is lower triangular with invertible limit. It preserves the diagonal on that kernel, so the same identification holds up to $O(\delta^2)$.

The horizon linearization gives $\partial_\tau(G'''/G)|_0=\mu$. Its triple primitive divided by $G_0$ is $\mu^4/24$ up to degree two, with Legendre coefficient $1/105$. By [the Hopf reconstruction](../../matching.md#4-the-smooth-solution-space-and-its-horizon-amplitude),
$$
        [(b-b_0)/b_0]_4=-2\tau/105+O(\tau^2).
$$
It follows from (1) that $|\tau|/105\le C_4(\delta^2+\tau^2)$. Absorb the term quadratic in $\tau$ for sufficiently small $|\tau|$.

Run **python3 -B quadratic.py** and **python3 -B ../axes_transfer.py** from this directory. They verify the finite algebra and the homogeneous gap. The inhomogeneous estimate and its application to spacetime charts are written arguments outside Lean.
