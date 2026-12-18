# Proof of the integral sign near every homogeneous bifurcation

Use the [response rule](README.md) and unit inward normalization at
whichever end is being tested. Write
\[
 l=n+3,\quad \lambda=l(l+1),\quad
 b=\frac{10}{3\lambda-8},\quad m=\frac{\lambda-6}{3\lambda-8},
 \quad \mathcal B=\frac{25\lambda}{(\lambda-1)(\lambda+4)} .
\]
In left jet coordinates \(g,p,D\), the homogeneous seed is
\[
                g=m,\quad p=2m(1-m),\quad D=p(1-2m).
\]

**Theorem.** For every \(n\ge0\), on a neighborhood of this seed
in the non-affine sheet, both choices of axis obey
\[
           W_0\dot I_L<0,\qquad
           \frac{16}{41}<\frac{\dot I_J}{\dot I_L}<\frac{25}{41}.
\]
In particular there is a locally unique analytic graph over \(g,q\)
through the seed. At fixed \(g\), \(p\) decreases and \(D\) increases
with \(q\) there. The size of the neighborhood can depend on \(n\).
This does not preclude another solution far from the seed with the
same \(g,q\).

There is also a quantitative law for the strength of the response.
As non-affine profiles tend to the seed in any direction,
\[
 -\dot I_L/W_0\longrightarrow R_n>0,\qquad
           R_n\sim\frac{729}{62500}(n+3)^5\quad(n\to\infty).       \tag{1}
\]
The formula below gives **every** \(R_n\). The limit to the seed
is taken first. No uniform neighborhood is used in this asymptotic.

## 1. A normal to the sheet

Let \(P_l\) be the Legendre polynomial normalized by \(P_l(1)=1\),
with brackets denoting the uniform average over \([-1,1]\).
Define
\[
 \beta=\frac{6\mathcal B(13\lambda-8)(2l+1)\langle P_l^3\rangle}
             {b^3\lambda(\lambda-2)^2(\lambda-6)(3\lambda-8)}.
\]
Use unit-slope inward \(W_L=\tfrac{10}3[2(1-g)(p-g)-D]\). A
normal covector to the **additional** sheet at the seed is
\[
 \begin{aligned}
 N &= d\log K+\beta\,dW_L\\
   &=\left(1-\tfrac{20}3\beta m(1-2m^2),\
            1+\tfrac{20}3\beta(1-m)p,\
            1-\tfrac{10}3\beta D\right)                         \tag{2}
 \end{aligned}
\]
in the basis \(d\log g,d\log p,d\log D\).

Here is the normalization in detail. Both differentials in the
first line vanish along the affine resonance curve at the seed by
reflection and \(W_L=0\) on the affine family. The transverse
calculation uses the [local sheet](../../../BIFURCATION.md) with
amplitude \(\epsilon\) measured on the interval \([-1,1]\).
Then \(\partial_\epsilon W_L=(2b)^3\), since the left slope is
\(2b\) there and the base mode is zero. The relative derivative
of the homogeneous angular law is
\(m\,\partial_m\log K_{\rm hom}=\mathcal B\) at this \(m\).
For odd \(l\), reflection gives \(\partial_\epsilon K=0\).
For even \(l\), equations (9)–(10) of the
[Legendre projection](../../../BRANCH_TOPOLOGY.md#the-sign-at-all-odd-orders)
give
\[
 \frac{\partial_\epsilon\langle G\rangle}{m}
  =\frac{1}{P_l'''(-1)}
    \frac{(13\lambda-8)(2l+1)\langle P_l^3\rangle}
         {(\lambda-2)(3\lambda-8)} .
\]
Indeed \(\langle(1-x^2)^3(P_l''')^2\rangle
 =\lambda(\lambda-2)(\lambda-6)/(2l+1)\) by integration by parts.
Use \(P_l'''(-1)=-\lambda(\lambda-2)(\lambda-6)/48\) and the
vanishing first derivative of the homogeneous angular gap.
This yields \(\partial_\epsilon\log K=-(2b)^3\beta\), proving (2)
by differentiation of the jet formulas.

Every component of (2) is strictly between \(4/5\) and \(5/4\).
Indeed \(\beta=0\) for odd \(l\). Otherwise \(\lambda\ge20\)
and \(0<(2l+1)\langle P_l^3\rangle\le1\) by the positive cubic
moment formula, \(|P_l|\le1\) and orthogonality. Since
\(\mathcal B\le25/\lambda\),
\[
 0<\beta\le\frac{6}{1000}\frac54\cdot13\cdot9
             \left(\frac{20}{18}\right)^2\frac1{14}<\frac{2}{25}.
\]
Use \(m<1/3,\ D<p<4/9\). In particular the fixed-ratio radial
derivative of a local defining function with this normal is
\(N_2+N_3>0\) in \(\log w\). This proves the local graph assertion.

**Angular direction.** There is a parity rule for the gradient of
\(\log K\) on this graph at the seed. Use the coordinates
\(x=\log(g/(1-g)),\ y=\log(q/(1-q))\) of the [ridge test](experiment.md).
Then
\[
 \nabla_{x,y}\log K =
 \frac{(20/3)\beta m(1-m)(3-4m)}{2+(20/3)\beta m(1-m)}
                      \,(1+m,1).
\]
It vanishes at even orders. At every odd order both entries
are strictly positive, with their ratio fixed by \(m\) alone.
Indeed the tangent equation (2) gives the two entries as
\((1-m)(1-2N_1/(N_2+N_3))\) and \((N_2-N_3)/(N_2+N_3)\).
Substitution and \(3-m-4m^2=(1+m)(3-4m)\) give the formula.

## 2. Computing the multiplier and its sign

Near the seed, the right return angle \(\tau_R\) of regular left
shots vanishes on the full affine surface \(W_L=0\). The latter is a
coordinate plane in analytic local coordinates since \(W_L\) is
linear in \(D\) with nonzero coefficient. Thus
\[
                         \tau_R=W_L H
\]
with \(H\) analytic. Its restriction to the additional sheet is
zero by continuity. To compute \(dH\) on the seed, move along the
homogeneous **affine** family with varying warp \(u\). In the radial
direction \(p\partial_p+D\partial_D\), the inputs
\((h_L,U_L,\log K)\) vary by \((-1/2,1,2)\). The
[exact homogeneous angle derivative](variation.md#an-exact-rule-at-all-homogeneous-profiles)
therefore gives
\[
 H_{\rm hom}(u)=
 -\frac{3\sqrt3\sin(\pi\nu(u))}
          {20\pi u(2-u)(3-4u)},\qquad
 \nu(\nu+1)=\frac{6-8u}{1-3u}.
\]
Indeed the radial derivative of \(W_L\) there is \(20u(1-u)/3\).
At \(u=m\), \(\nu=l\) and \(\nu'=10/[b^2(2l+1)]\). The zero is
simple. As \(N\) evaluates on the same affine tangent to
\(\mathcal B/m\), we have
\[
 dH=(-1)^n c_n N,\qquad
 c_n=\frac{3\sqrt3\,\nu'}{20(2-m)(3-4m)\mathcal B}>0 .
\]

Now take the right-inward variation in the [opposite-end formula](variation.md#all-three-derivatives-from-one-opposite-end-field).
On the non-affine sheet \(d\tau_R=W_L dH\). Moreover
\(W_R/W_L\to(-1)^{n+1}\), because the divided mode tends to the
normalized homogeneous eigenfunction of parity \((-1)^n\), both
slopes agree in the limit, and the right inward coordinate reverses
the orientation. The common volume normalization can be chosen to
make \(k_R=1\). Consequently
\[
 \boxed{R_n=2\sqrt3\,c_n(N_2+N_3)},\qquad
 \frac{\dot I_J}{\dot I_L}\longrightarrow
                    \frac{N_3}{N_2+N_3}.
\]
This proves both strict inequalities after shrinking the
neighborhood, using the strict bounds after (2). Reflection gives
the other orientation. Finally \(\beta\to0,\ m\to1/3,\ b\sim
10/(3l^2),\ \mathcal B\sim25/l^2\). Substitution proves (1).

## Checks

[Exact algebra](seed.py) checks the formulas and rational bounds.
For example \(\beta=117/14630\) and \(R_1=14.8959263\ldots\)
at the first odd order. The [floating-point check](seed_numerical.py)
compares (2) with differentiated divided shots at orders 0 through
22, with maximum component discrepancy below \(4\cdot10^{-16}\)
after normalizing each vector by its mean. On both sides of each
seed of orders 0–5 a second check varies \(q\) at fixed \(g=m\)
and evaluates the response by an interior alternating form. Maximum
relative discrepancies from the limiting (1) were below
\(9.8\cdot10^{-5}\) at offset \(10^{-5}\) and \(9.8\cdot10^{-6}\)
at offset \(10^{-6}\). These checks support the normalization.
The proof uses the analytic identities, with no sampling assumption.
