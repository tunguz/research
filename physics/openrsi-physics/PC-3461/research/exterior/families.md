# Excluding finite-order departures from Kerr at three seeds

There are two different orders in this argument. The **family order** counts powers of a parameter $\epsilon$ labeling different exteriors. The **radial order** counts powers of an affine coordinate $\rho$ in a single exterior at its horizon. The following conclusion uses uniqueness at every radial order of the *seed*, regardless of convergence of a near-horizon series away from that seed.

## Statement

Take $n=0,1,4$, with $s=r_+^2=3/5,7/5,5$ respectively in units of the AdS radius. Suppose a one-parameter family of stationary biaxial vacuum exteriors passes through the full equal-spin extremal Kerr–AdS₅ exterior at that seed. Impose the [matching hypotheses](matching.md#hypotheses-and-scope) and the following regularity.

* Use a fixed spherical cover, labelled torus and time orientation. The horizon remains a smooth degenerate Killing horizon. Its normalized data belong to the regular near-horizon class in [the bifurcation calculation](../../BIFURCATION.md).
* Require smooth dependence on $\epsilon$ in horizon-regular charts, on compact exterior sets and in a common torus-adapted conformal chart at infinity with the Einstein-static representative. This includes the generators and the identifications of the ends with the intervening exterior. It suffices to have the required finite number of family derivatives with smooth spacetime coefficients, and the falloff estimates at infinity for these derivatives.

Then every family Taylor coefficient of the normalized non-affinity $W=G'''/G$ at the seed is zero. In particular **no family analytic in the parameter in the horizon data can leave Kerr toward non-affine data there**. This statement also applies to a one-sided smooth family for which $W$ has a first nonzero derivative. It does not address a nonzero smooth $W$ flat in the parameter, an isolated exterior, or a family whose limit is singular at either end.

## 1. Compare with a moving Kerr family

Assume the first nonzero family coefficient of $W$ has order $j\ge1$. Work in the normalized volume coordinate $\mu$, preserving the labels of the two axes. For each $\epsilon$ take the affine comparison
$$
 \overline G(\mu)=G(0)+G'(0)\mu .
$$
The [explicit Kerr parameters](../../GEOMETRY.md#every-admissible-affine-solution-comes-from-kerrads) are smooth here. Keep the slope signed and the angles labelled, without sorting the two positive spins. The seed lies in the open admissible range. This gives a genuine stationary comparison family with the same round boundary and the same full exterior at $\epsilon=0$.

The identity $10G''=-QW'-3Q'W$ implies $G-\overline G=O(\epsilon^j)$, with all required angular derivatives. The Dirichlet equation for $Q$ and the [smooth section reconstruction](../../GEOMETRY.md) then give equality of the horizon data through family order $j-1$. The twist stays nonzero near the seed. Primitive periods, the choice of angular origins, and smooth axis charts can be fixed consistently. The order-$j$ coefficient of $W$ solves the homogeneous Jacobi equation of degree $n$, since all preceding coefficients vanish. Its triple primitive contributes a nonzero $P_{n+3}$ term to the difference of the warps. In the notation of [the exact response](response.md), this is $\alpha\ne0$ for the order-$j$ difference.

## 2. Match the Gaussian null gauges

Use corotating Gaussian null coordinates in each family,
$$
 g=2\,dv\,d\rho+\rho^2 F\,dv^2+2\rho h_i\,dv\,dx^i+q_{ij}\,dx^i dx^j .
$$
Here $\chi=\partial_v$ is a positive multiple of the generator with unit coefficient of asymptotic time. Its scale and the horizon cut are free. Choose the same **constant** value of $\operatorname{tr}_{q(0)}\partial_\rho q(0)$ in both families, equal to the seed value in unscaled ingoing time. For the background $b=x+d/x$, $x=r^2$, $d=s^2(1+2s)$, $D=(x-s)^2(x+1+2s)/x$. The ingoing metric of [Durkee and Reall, (3.1)](https://arxiv.org/pdf/1012.4805#page=10) has
$$
 d\rho=\frac{dx}{2\sqrt b},\qquad
 \operatorname{tr}_{q(0)}\partial_\rho q(0)=
 2\sqrt{2s(1+s)}\left(\frac{2}{s}-\frac{1}{1+s}\right)>0 .
$$
Indeed the angular volume density is proportional to $x\sqrt b$. This is a constant rescaling of the [trace-one convention](local.md#gauge-and-einstein-recursion). Positivity of the weighted mean persists by continuity. A constant boost sets its value, then changing the cut makes the trace constant. Explicitly a cut $v=f(x^i)$ changes the other null normal at the horizon to $\partial_\rho-D f-\frac12|Df|^2\partial_v$ with $D f$ the section gradient. The trace changes by $-2(\Delta f-h\cdot Df)$, by differentiating the induced metric along that normal and using degeneracy. The invariant equation reduces to the regular integral in the local note. Fix the arbitrary additive constant. These choices depend smoothly on the family parameter. Neither changes the intrinsic near-horizon data in the chosen coordinates.

It is unnecessary to assume that these null charts cover the perturbed exterior all the way to infinity. For any fixed compact radial range of the background chart the normal geodesic map and its derivatives exist for sufficiently small $|\epsilon|$ by smooth dependence on the metric and initial data. At zero the map is regular everywhere in that range. Pull back the metrics there and differentiate at zero. These variations agree on overlaps and hence exist at every finite background radius.

## 3. Flat radial variations cannot hide lower-order exterior data

We prove a linear uniqueness fact in this gauge at the seed. Suppose the stationary biaxial linearized Einstein equations hold and the near-horizon data and the fixed first trace have zero variation. By [nonresonance in every angular channel](local_seeds.md) and the [radial recurrence](local.md#gauge-and-einstein-recursion), all radial Taylor coefficients vanish. Indeed, at a first possibly nonzero radial order $p\ge1$ the linearized recurrence is homogeneous. It uses only the leading near-horizon background there, as each positive radial order of the background couples to a lower order of the variation. The trace is zero, the angular kernel is zero and then the other two coefficients are zero.

Here is why flatness suffices for a smooth variation. Let $H=(\delta F,\delta h,\delta q)$ and use only the tangential Einstein rows, with the $vv,vi,ij$ entries divided respectively by $\rho^2,\rho,1$. These give a system with smooth coefficients at $\rho=0$ in the derivatives $\rho\partial_\rho$ and the section derivatives. To see this, evaluate at $\rho=r>0$ after pulling back by $(v,\rho)\mapsto(v/r,r\rho)$, at the new radial point 1. The scaled equations have precisely those weights. Derivatives of the pulled-back coefficient fields at 1 are $r\partial_r$ and $r^2\partial_r^2$ of the originals. The metric at 1 remains nondegenerate as $r\downarrow0$.

For two tangential indices the pure second radial derivative in $\delta\operatorname{Ric}_{AB}$ is $-\tfrac12 g^{\rho\rho}\partial_\rho^2\delta g_{AB}$. All other principal terms differentiate at least once in a tangential direction. Consequently the coefficient of $(\rho\partial_\rho)^2 H$ in the weighted rows is
$$
 -\frac{g^{\rho\rho}}{2\rho^2}I=-\frac{D}{2b\rho^2}I .
$$
It has a nonzero limit and is nonzero throughout the open exterior. The seed metric in this chart is $U(2)$ invariant, with the same transitive action on every section. The system commutes with this compact group. Each isotypic subspace on section tensors has finite dimension, since on a homogeneous space the multiplicity of any irreducible representation is bounded by the dimension of the equivariant maps from that representation to the tensor fibre at one point. Projecting to each such subspace thus gives an ordinary first-order system for $(H,\rho\partial_\rho H)$ in $\log\rho$ with bounded coefficients near the horizon. A flat solution vanishes by Grönwall, projecting first and taking an arbitrarily high power of $\rho$ for that single subspace. Ordinary uniqueness continues it to every finite radius. Completeness gives $H=0$ with no uniform estimate in the harmonic degree required.

Now proceed by induction in the **family** parameter. At each $i<j$ with $i\ge1$ the order-$i$ difference of the two pulled-back metrics satisfies the linearized equations at the seed, since the lower full metric coefficients already agree. Its horizon data and first trace agree by §§1–2. Linear uniqueness gives zero difference on the entire open exterior. It follows that the order-$j$ difference also satisfies the linearized equations, this time with the nonzero $\alpha$ from §1.

## 4. Compare at fixed invariant coordinates near infinity

For a finite large radius use the scalar functions
$$
 b=g(m_\psi,m_\psi),\qquad U=2g(m_\psi,m_\phi)/b,\qquad
 q_\chi=g(\chi,m_\psi)/b .
$$
The two angular generators are those of the Hopf chart in [matching](matching.md). At the background $U=\mu$. The pair $(b,U)$ gives coordinates on the two-dimensional outer orbit space since $b'\ne0$ there. Only this outer collar is used. In particular $b'$ can vanish further in. In a common round conformal chart the inverse map in $(b^{-1/2},U)$ is regular up to the boundary since $b^{-1/2}$ agrees to leading order with the defining function and $U$ with the round orbit coordinate. At either rod one uses squared polar radius as the smooth quotient coordinate. The collapsing primitive angle fixes $U=\pm1$ there.

Because the complete lower-order metric coefficients agree in the two Gaussian null charts, the order-$j$ difference of $q_\chi$ **at fixed $b,U$** is just the linear variation at fixed $b,U$ of the order-$j$ metric difference. This is the chain rule at each finite large radius. The unperturbed $q_\chi$ is a radial function, so the variation is precisely $\delta q_\chi-(q_\chi'/b')\delta b$. Subtracting the seed's constant angular velocity along $m_\psi$ from the common generator gives the unperturbed nonrotating time and changes this expression by zero. Thus the degree-$\ell$ limit is the nonzero [fixed-circumference response](response.md#the-boundary-observable).

On the other hand, in either exterior write $\chi=A(\epsilon)(T+\Omega_\psi(\epsilon)m_\psi+\Omega_\phi(\epsilon)m_\phi)$ with $T$ nonrotating at infinity. The round boundary gives
$$
 q_\chi=A(\epsilon)(\Omega_\psi(\epsilon)+\Omega_\phi(\epsilon)U/2)+O(1/b)
$$
in the outer invariant coordinates, including the family derivatives. Taking the order-$j$ difference there and then passing to infinity gives an affine function of $U$. Its degree-$\ell$ coefficient is zero. This contradiction proves the statement. In particular the argument never interchanges a large-radius limit with an uncontrolled Gaussian null coordinate change.
