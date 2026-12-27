# From the finite gains to the whole signed spectrum

[Exact calculation](certify.py) · [Elementary enclosures](enclose.py) ·
[Receipt](certificate.json) · [Tests](test_closure.py)

This is the final scalar step. It takes the new finite gain enclosures,
the [independent high input estimates](../../spectral-reconstruction/high/README.md)
and the [independent full-output errors](../../spectral-reconstruction/time/README.md).
It assumes the fixed-clock optical equations in the
[manuscript](../../../paper/four_stage_review/spectrum.tex) and, for the
growing line only, its trial residual and normalization inequalities.
The input gains must refer to the same cut, time polynomial, signed
orientation, orthonormal basis and unit anchor as the trial. The
continuum count also requires the separate finite root count.
No trial vector data enter the contour estimates.

## Three computations

All three use the **new** finite gains. The case named published in
the receipt uses the conservative source ceilings
\[
 Z=.085351774,\qquad N_*=172.504639202,\qquad
 \epsilon=(394994827144\,10^{-18},131681778653015\,10^{-18},
            13717132509126672\,10^{-18}).
\]
Every such allowance is checked against the new source bounds.
The case named fresh uses the new values of \(Z,N_*,\epsilon\) directly.
Both apply the original comparison inequalities. The signed case also
uses the bound on the real part of the high quadratic form. It
tightens the forced resolvent by an adapted time cutoff and improves
the growing-line calculation by orthogonality. A separate matrix
argument sharpens the power estimate in all three cases.

## Projection, trace and the index argument

Use \(H=H^1([0,1];\mathbb C)\) in the anchored norm
\(\|v\|^2=|v(0)|^2+\|v_x\|_2^2\), with \(P\) the orthogonal projection
through polynomial degree 80 and \(Q=I-P\). Write \(L=2\pi\),
\(q_\lambda=\exp(T+(\lambda-2\nu)L)\) and
\(A_\sigma=-q_\lambda E_{\sigma,\lambda}(L,0)\) for evolution by
\[
 {\mathscr D}+B_fP+\sigma(N-B_fP)-\lambda,\qquad
 {\mathscr D}=-\nu x\partial_x,\quad 0\le\sigma\le1 .
\]
The scalar damping cancels in \(A_\sigma\). Write \(A=A_1\). With an
additive bulk force \(f\), split the path as \(u=p+h\), \(p=Pu\),
\(h=Qu\), and define
\[
 g=\sigma(N-B_f)p,\qquad k=g+f,\qquad
 \tau=\sqrt\nu\, h_x(t,1).
\]
Let \(\Pi_i\) select degrees 0–48, 49–64, 65–80 respectively.
All path norms below are in time \(L^2\). The high-input and
full-operator bounds are \(\|NQ\|\le Z,\ \|N\|\le N_*\).
The source comparison includes all high output modes, so
\(\|g\|\le\sum\epsilon_i\|\Pi_i p\|\).
The equations for the split path are
\[
 \begin{aligned}
 p'&=({\mathscr D}_P+B_f-\lambda)p+Pk+\sigma PNh-\sqrt\nu\, e\tau,\\
 \tfrac12(\|h(t)\|_H^2)'&=-(\lambda+\nu/2)\|h(t)\|_H^2-|\tau|^2/2
     +\Re\langle h,\sigma Nh+Qk\rangle_H .
 \end{aligned}
\]
Indeed for smooth high data the dilation paired with a low derivative
polynomial integrates to the boundary term, since the interior tests
against \(h_x\) have degree below 80. The boundary values of the
orthonormal derivatives are \(e=(0,1,\sqrt3,\ldots,\sqrt{159})\).
The high energy follows from the dilation integral on \(h\) and
\(Q{\mathscr D}P=0\).

For rough data apply the derivative isometry
\(v(r)=\sqrt{\nu x}\,u_x(x)\), \(x=e^{-\nu r}\). The free dilation
acts as \(e^{-\nu t/2}v(r+t)\), so the outgoing trace at \(r=0\)
has time norm bounded by the data norm. For an inhomogeneous path the
free Duhamel formula and Minkowski add the time \(L^1(H)\) norm of
the entire forcing. Approximation of data and entire forcing by smooth
ones gives convergence in \(C_t H\) and of the full trace in time
\(L^2\). Subtracting the finite low trace passes the integrated equations
to the limit. In this proof the trace is always this time-space limit.
The compressed free semigroup on \(QH\) is the compression of the
dilation because \(PH\) is invariant. The same argument therefore
applies to a high path with prescribed \(Qk\), which can also be
lifted to the full path with added forcing \(\sigma NQ u+Qk\).

For \(\lambda=.045,\ |z|=r=.9\), impose \(u(L)=-zu(0)/q_\lambda\).
The code checks \(r>q_\lambda\), so the high endpoint energy difference
is nonnegative. Let \((b,d)\) be the two twisted gain columns summed
with weights \(\epsilon_i\). The low equation gives
\[
 \|g\|\le b(\|Pk\|+\|\sigma PNh\|)+d\sqrt\nu\|\tau\|.
\]
For the first two calculations, use
\(\Re\langle h,\sigma Nh\rangle\le Z\|h\|^2-\|\sigma PNh\|^2/(2Z)\),
which follows by expanding \(\|\sigma QNh-Zh\|^2\) and using
\(\|\sigma Nh\|\le Z\|h\|\). Setting \(a=\lambda+\nu/2-Z>0\)
and completing the square in the integrated energy yields
\[
 \frac{\|\sigma PNh\|^2}{2Z}+\frac{\|\tau\|^2}{2}
 \le\frac{\|Qk\|^2}{4a},\qquad
 \|g\|\le c\|k\|,\qquad c^2=b^2+\frac{Zb^2+\nu d^2}{2a}.
\]
Here we used Cauchy–Schwarz first on the ellipse and then on
\((\|Pk\|,\|Qk\|)\).

In all cases the certified \(c<1\) forces \(k=g=0\) at zero force.
Energy gives \(h=0\), and twisted finite invertibility gives \(p=0\).
Thus \(zI-A_\sigma\) is injective for every \(\sigma\). To see that
this proves the full count, assume the smooth background and the
one-derivative gain of \(N:C^i\to C^{i+1}\) for every integer \(i\ge0\).
All low moments extend by integration by parts to \(C^0\), uniformly
for the finitely many bands. The bounded perturbation series converges
by factorial bounds on every such space and on \(H\), giving norm
continuity of the endpoint in \(\sigma\). Free dilation on each \(C^i\)
is contractive. The Duhamel integral gives
\[
 A_\sigma=W+K_\sigma,\qquad
 W=-q_0D_{\exp(-\nu L)},\qquad K_\sigma:C^i\longrightarrow C^{i+1}.
\]
The remainder is compact on each \(C^i\), and on \(H\) by the compact
embedding into \(C^0\) and continuous embedding \(C^1\hookrightarrow H\).
Compatibility follows by uniqueness of the mild evolution in \(C^0\).
Since \(\|W\|\le q_0<.676\), the compact alternative gives the inverse
on the circle on \(H\). The exterior projection is compact by
subtracting the free resolvent in the circle integral. Its finite rank
is constant by norm continuity. At \(\sigma=0\) the quotient by \(PH\)
is the compression of \(W\) and has no exterior spectrum. The triangular
resolvent thus has its exterior projection supported in \(PH\). Its
rank is \(81-78=3\) by the finite count. For \(|z|>q_0\), a generalized
eigenvector satisfying \((A_\sigma-z)u=v\) obeys
\(u=(z-W)^{-1}(K_\sigma u-v)\). The Neumann series preserves each
\(C^i\). Induction along the chain and in regularity gives smoothness
starting at \(C^0\). This identifies exterior generalized eigenspaces
on the different spaces. The quantitative resolvent bounds here use \(H\).

## An ellipse using the signed estimate

The new high calculation bounds \(\Re\langle h,Nh\rangle_H\) by
\(s\|h\|_H^2\) for complex high inputs, with \(0<s<Z\). Let
\(X=\|h\|,\ Y=\|\tau\|,\ B=\|\sigma PNh\|\) and, for \(X>0\),
\[
 n=X^{-2}\Re\int_0^L\langle h,\sigma Nh\rangle_H\,dt,\qquad
 c_0=\lambda+\nu/2,\quad a=c_0-s.
\]
Then \(-Z\le n\le s\) uniformly for \(0\le\sigma\le1\).
In the orthogonal output splitting, Cauchy–Schwarz on \(QH\)
gives \(B^2\le (Z^2-n^2)X^2\). This preserves the dependence
between leakage into the low modes and signed high energy.

For the homogeneous high response to a unit initial datum,
\(2(c_0-n)X^2+Y^2\le1\). For either a zero-initial response or a
twisted response,
\(2(c_0-n)X^2+Y^2\le2X\|Qk\|\).
The case \(X=0\) follows directly from these energy inequalities.
Define
\[
 t=c_0-\sqrt{c_0^2-Z^2},\quad
 n_*=\min(s,Z^2/c_0),\quad
 R_1=\frac{\sqrt{Z^2-n_*^2}}{c_0-n_*}.
\]
The first quantity bounds \((Z^2-n^2)/(2(c_0-n))\) since
\(2(c_0-n)t-(Z^2-n^2)=(n-t)^2\).
The ratio \(\sqrt{Z^2-n^2}/(c_0-n)\) has its maximum on the
allowed interval at \(n_*\), by differentiating its square.
For unsigned forward estimates simply use
\(a=c_0-Z,\ t=Z^2/(2a),\ R_1=Z/a\).

Consequently for any bulk and trace pair \((b,d)\) the homogeneous
cost of \(bB+d\sqrt\nu Y\) is at most \(H(b,d)\), and the forced
cost including \(b\|Pk\|\) is at most \(C(b,d)\|k\|\), where
\[
 H(b,d)=\sqrt{b^2 t+\nu d^2},\qquad
 C(b,d)=\sqrt{b^2+(m_1+\sqrt{m_1^2+\nu d^2/(2a)})^2},
 \quad m_1=bR_1/2 .
\]
For the latter claim complete the square about
\(X=\|Qk\|/(2(c_0-n))\), maximize the linear functional on the
centered ellipse, then combine the low and high inputs by orthogonality.
This proves the alternative twisted feedback \(c=C(b,d)\).
For all bounds \(c_0\) uses the lower scale endpoint for damping
and the trace term \(\nu d^2\) uses the upper endpoint.

## From forced paths to a resolvent bound

At \(\sigma=1\), \(\|k\|\le\|f\|/(1-c)\). In the unsigned estimate
let \(S_0,S_1\) be unweighted column sums. The preceding inequalities
give \(X\le\|k\|/a,\ B\le ZX,\ Y\le\|k\|/\sqrt{2a}\), hence
\[
 \|u\|\le U\|f\|,\qquad
 U=\frac{1/a+S_0(1+Z/a)+S_1\sqrt{\nu/(2a)}}{1-c}.
\]
For the signed version let \(\beta,\eta\) be the Euclidean norms of
the two columns instead. The low bands are orthogonal, so Minkowski in
the three-dimensional band vector gives
\(\|p\|\le \beta(\|Pk\|+B)+\eta\sqrt\nu Y\).
The ellipse and \(p\perp h\) permit
\(U=\sqrt{a^{-2}+C(\beta,\eta)^2}/(1-c)\).
Integrated full energy gives
\[
 \|u(0)\|_H\le I\|f\|,\qquad
 I=\sqrt{\frac{2(N_*U^2+U)}{(r/q_\lambda)^2-1}}.
\]
For \(v=(zI-A)^{-1}x\), subtract
\(\chi(t) E_{1,\lambda}(t,0)x/z\) from \(E_{1,\lambda}(t,0)v\),
where \(\chi(0)=1,\chi(L)=0\). The resulting initial value is
\(Av/z\), satisfying the twisted endpoint, and the force is
\(-\chi' E_{1,\lambda}(t,0)x/z\) by Duhamel. In detail, write
\(E=E_{1,\lambda}\). The cocycle identity gives exactly
\[
 E(t,0)(v-x/z)-\int_0^t E(t,s)\chi'(s)E(s,0)x/z\,ds
 = E(t,0)(v-\chi(t)x/z).
\]
This holds for every absolutely continuous cutoff with bounded
derivative and every \(x\in H\), with no domain assumption on \(x\).
At \(t=L\) the right side is \(-Av/q_\lambda\), as required.
With
\(\chi=(1-t/h)_+\), \(h=.002\), its time norm costs at most
\(D=e^{N_*h}/(r\sqrt h)\) per unit \(x\).

In the signed calculation choose instead
\[
 \chi(t)=\frac{e^{-2N_*t}-e^{-2N_*L}}{1-e^{-2N_*L}}.
\]
Contractivity of the free semigroup and Grönwall's inequality give
\(\|E_{1,\lambda}(t,0)\|\le e^{N_*t}\). For \(\|x\|=1\) the squared
cost is therefore at most
\[
 \frac1{r^2}\int_0^L|\chi'(t)|^2e^{2N_*t}\,dt
 = \frac{4N_*^2}{r^2(1-e^{-2N_*L})^2}
    \int_0^Le^{-2N_*t}\,dt
 = \frac{2N_*}{r^2(1-e^{-2N_*L})}
 \le \frac{2N_*+1/L}{r^2},
\]
using
\(e^x\ge1+x\). No large exponential needs numerical evaluation.
In either case the resolvent norm is at most \(ID+1/r\), and
the circle integral bounds the interior powers by \(r(ID+1/r)r^j\).

## Forward endpoints and the growing line

Now set \(\lambda=.715,\ \sigma=1,\ f=0\). Sum the causal gain pairs
against \(\epsilon\) to form \(b,d\), and denote the homogeneous
observations by \(o_i\). Split the high response into a homogeneous
piece and a piece driven by \(Qg\). The two ellipse estimates give
\[
 \|g\|\le g_*=
 \frac{p_0\sum\epsilon_i o_i+h_0 H(b,d)}{1-C(b,d)}
\]
for initial low and high norms \(p_0,h_0\). For \(M_0=I\) or
\(I-d_0\ell\), where \(d_0\) is the unit anchor and \(\ell=d_0^*\),
write the endpoint data as \((\|M_0 F\|,b_{M_0},d_{M_0})\).
The same reasoning gives
\[
 L_{M_0}=p_0\|M_0F\|+h_0 H(b_{M_0},d_{M_0})+g_* C(b_{M_0},d_{M_0}),
 \qquad h_e=e^{-aL}h_0+g_*/\sqrt{2a}.
\]
The high endpoint bound follows by integrating the damped norm
inequality and applying Cauchy–Schwarz to its exponential convolution.
At a vanishing norm one may first differentiate
\((\|h\|_H^2+\delta^2)^{1/2}\) with extra forcing \(a\delta\), then
let \(\delta\) decrease to zero.

For \(\ell u=1,\ \|u-d_0\|\le\Delta=4\cdot10^{-6}\) let
\({\cal P}_u=I-u\ell\), \(B_u={\cal P}_u A|_{\ker\ell}\).
Using the two pure unit inputs as columns gives the full bound \(R\)
and the componentwise bound \(M\) on \({\cal P}_uA\) from
\[
 q_\lambda\left(R_*,\ L_{I-d_0\ell}+\Delta R_*,\
 h_e+\Delta R_*\right)^t,\qquad R_*=(L_I^2+h_e^2)^{1/2}.
\]
This follows by first removing the orthogonal anchor direction,
then charging the difference between the projections to each row.
By induction \(M^j\) bounds the components of \(B_u^j\).
The code checks \(M(55,1)^t<41.25(55,1)^t\), giving
\(\|B_u^j\|\le\sqrt{3026}\,41.25^j\) by the weighted maximum norm.
For \(|z|\ge100\), summing the comparison Neumann series gives
\[
 \|(z-B_u)^{-1}\|\le K=\|(100I-M)^{-1}\|_F,\quad
 \|\ell A(z-B_u)^{-1}\|\le J=\|R(100I-M)^{-1}\|_2 .
\]

For the real trial \(D\), the additional assumptions are
\[
 m=100.15346556405219474910905,\quad
 \|r_D\|=\|(A-m)D\|\le\delta=6.104\cdot10^{-16},\quad
 |c_D-1|\le e_0=10^{-18},\quad c_D=\ell D,\quad\|D\|\le1+e_0.
\]
For \(u_0=D/c_D\), Pythagoras gives \(\|u_0-d_0\|\le
\theta_0=2\sqrt{e_0}/(1-e_0)\), and
\(\|{\cal P}_{u_0}\|=\|u_0\|\le U_0=(1+e_0)/(1-e_0)\).
For \(100\le z\le101\) put
\[
 w_z=(z-B_{u_0})^{-1}{\cal P}_{u_0}r_D,\qquad
 \Psi(z)=m+(\ell r_D+\ell A w_z)/c_D .
\]
Then \(\|w_z\|\le W=KU_0\delta\) and
\(|\Psi(z)-m|\le (1+JU_0)\delta/(1-e_0)\).
The upper bound is small enough for a fixed point \(\mu\) by
continuity. Applying \(\ell\) and \({\cal P}_{u_0}\) proves
\(Av=\mu v\) for \(v=D+w_\mu\). Now \(u=v/c_D\) has tilt at most
\(\theta=\theta_0+W/(1-e_0)<\Delta\). Triangularity in
\(\mathbb C u\oplus\ker\ell\) proves algebraic simplicity and gives
\[
 \Lambda=(\ell+\ell A(\mu-B_u)^{-1}{\cal P}_u)/c_D,\qquad
 \Lambda A=\mu\Lambda,\quad\Lambda v=1.
\]
Thus with \(P_*=U_0+W/(1-e_0)\) we have
\(\|{\cal P}_u\|\le P_*\), \(\|\Lambda\|\le(1+JP_*)/(1-e_0)\)
and \(|\Lambda D-1|\le \|\Lambda\|W\).

In the signed computation we sharpen both estimates. For any
functional \(j\) of norm at most \(J\) on \(\ker\ell\) and any
\(u=d_0+w\), \(\ell w=0\), the row of \(\ell+j{\cal P}_u\) on the
orthogonal splitting is \((1-jw,j)\). Its norm is at most
\(\sqrt{(1+J\|w\|)^2+J^2}\). Use this bound with \(\theta_0\)
for the shift of \(\Psi\) and \(\theta\) for the left functional.
This improvement requires the anchored Hilbert norm but no estimate
on the direction of the trial residual.

## A smaller power constant

Write \(M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\).
The exact rational majorant has positive entries and \(ad\ge bc\).
With \(D_*=(a-d)^2+4bc>0\), it has distinct eigenvalues
\(0\le r_-<r_+=(a+d+\sqrt{D_*})/2\).
The rank-one projection \(P_+=(M-r_-I)/\sqrt{D_*}\) has
\[
 \|P_+\|^2=\|P_+\|_F^2=1+(b-c)^2/D_*.
\]
For \(j>0\), \(M^j/r_+^j=(1-t)P_++tI\), with
\(t=(r_-/r_+)^j\in[0,1]\). Thus \(\|B_u^j\|\le\|P_+\|r_+^j\),
including \(j=0\). The component norm on the two inputs is Euclidean.
Also \(\|I-v\Lambda\|=\|v\|\,\|\Lambda\|\). Indeed in the orthogonal
splitting along \(v/\|v\|\), the functional \(\|v\|\Lambda\) is
\((1,l)\) and the complementary projection sends \((x,y)\) to
\((-ly,y)\), proving the identity. The earlier equality for
\({\cal P}_{u_0}\) follows identically.
As \({\cal P}_u A=B_u{\cal P}_u\),
\[
 A^j-\mu^j v\Lambda=(I-v\Lambda)B_u^j{\cal P}_u .
\]
Putting \(P_v=(1+e_0+W)\|\Lambda\|\) gives upper bounds
\(P_v P_*\|P_+\|r_+^j\) for this difference and
\(P_v(1+P_*\|P_+\|)\mu^j\) for the full power.
The receipt also checks the earlier comparison using \(\sqrt{3026}\)
and the triangle inequality for the complementary projection.
These are relative growth estimates. Absolute decay on the interior
uses the independent contour bound.

## Numerical results

Upper bounds are rounded outward from the receipt.

| Quantity | Published source ceilings | Fresh unsigned | Signed and sharpened |
|---|---:|---:|---:|
| Twisted feedback | .449987 | .415832 | .312931 |
| Resolvent on radius .9 | 150544875 | 109501558 | 25132456 |
| Interior prefactor | 135490388 | 98551402 | 22619211 |
| Forward feedback | .112278 | .111601 | .108837 |
| Return norm | 2008.706 | 2004.144 | 2001.794 |
| Multiplier error | 3.666e-14 | 3.617e-14 | 3.5145e-14 |
| Right vector error | 1.836e-17 | 1.817e-17 | 1.800e-17 |
| Left functional norm | 60.056 | 59.244 | 57.577 |
| Sharper power rate | 41.096 | 41.029 | 40.857 |
| Sharper complementary prefactor | 213.961 | 208.249 | 200.033 |
| Sharper full power prefactor | 274.016 | 267.493 | 257.610 |

The signed computation gives
\[
 \begin{aligned}
 100.15346556405215960413113255 &<\mu<100.15346556405222989408696745,\\
 .37396071601257405017776368 &<\gamma<.37396071601257410714996434 .
 \end{aligned}
\]
The exponent interval uses \(T/\log\mu\) with opposite endpoints
of the denominator. Even the conservative calculation fits the
unrounded comparisons in the [scope section](../../../paper/four_stage_review/scope.tex).

## Arithmetic and replay

Fractions and integers suffice. Round square roots upward by checking
the squared integer candidate on a lattice of step \(2^{-256}\).
An inverse bound from \(x/\lceil\sqrt{x}\rceil\) gives a lower square
root bound when needed. Use 64 Taylor terms after the constant for
nonnegative exponential arguments halved to at most \(1/2\), add twice
the first omitted term for the upper endpoint and square back outwards.
Use reciprocals for negative arguments. For \(\log x\) remove powers
of two, then sum \(2\sum_{j=0}^{95} z^{2j+1}/(2j+1)\),
\(z=(x-1)/(x+1)\), with tail at most \(2z^{193}/(193(1-z^2))\).
Machin's identity \(2\pi=32\arctan(1/5)-8\arctan(1/239)\) follows
by the tangent addition law with the angles in the first quadrant.
Use 64 alternating terms and the next term. The scalar file must
overlap these independent turn and weight checks. We use an outer hull
for the scalar weight bounds. Overlap is a consistency test. The
finite proof must itself have used valid weight intervals. Every
reported decimal is directed outward at 32 decimal places, with
fields ending in “lower” rounded down.

From the repository root, after the finite gains have been generated,
run

~~~sh
d=review/gain-reconstruction/closure
w=tmp/gain-reconstruction
.venv/bin/python -B "$d/certify.py" --gains "$w/fresh/gains.json" \
  --upstream review/spectral-reconstruction --out "$w/closure"
cmp "$d/certificate.json" "$w/closure/certificate.json"
.venv/bin/python -B -m pytest -q -p no:cacheprovider "$d/test_closure.py"
~~~

The ten local tests include sign-sensitive decimal rounding, rejection
of noncontractive data, projected powers, both energy ratios and an
independent decimal check of the elementary bounds. They require no
saved spectra or solver data.

