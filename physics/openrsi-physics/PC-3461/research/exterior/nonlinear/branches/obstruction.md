# A nonlinear restriction on the direction of frame dragging

**Result.** Consider a smooth stationary biaxial vacuum exterior in five dimensions with a round Einstein-static conformal boundary, in the circular class and Fefferman–Graham regularity specified below. Fix the positive-spin Hopf generator $m_\psi$ and its complementary generator $m_\phi$ as in [the horizon normalization](../axes.md). Assume nonzero total Hopf angular momentum. In the nonrotating time frame at infinity write the angular shift as $W m_\psi+V m_\phi$. With $t=r_{\rm FG}^{-2}$ and the AdS radius set to one, the following implication is nonlinear:
$$
 \boxed{ V=O(t^9) \quad\Longrightarrow\quad
    \text{the boundary stress has at least }U(2)\text{ rotational symmetry}. }
$$
Under the [interior and boundary continuation hypotheses](../../global.md#a-necessary-condition-on-the-boundary-stress), that symmetry excludes any non-affine horizon. In particular **neither of the two finite examples can have an exterior with everywhere equal local angular shifts in the two primitive planes**. This includes every possible outer root satisfying that additional restriction, regardless of its distance from Kerr. In fact at least one of the seven coefficient functions of $V$ from $r_{\rm FG}^{-4}$ through $r_{\rm FG}^{-16}$ must be nonzero. No reflection assumption enters the implication.

The distinction between local shifts and horizon angular velocities matters. In the [solver's convention](../method.md#1-unknowns-and-boundary-conditions) the two primitive shifts are $W+V/2$ and $W-V/2$. Equal total spins, equal horizon velocities and a round conformal boundary are consistent with an odd $V$ that vanishes at both radial ends but is nonzero between them. The [numerical exterior search](../README.md) allows this. The result does **not** exclude general exteriors or supply a lower bound for the measured jump. It describes what a successful branch must do.

For context, on the two saved outer pieces at depth six, the maximum absolute ninth field $|V/W_0|$ over the nodes is 0.126757 for $\tau=-6$ and 0.080949 for $\tau=4$. At the last interior radial node $z=0.99454161\ldots$, the angular maxima of $|V/W_0|/(1-z)^2$ are about $7.25\times10^{-4}$ and $8.16\times10^{-4}$. A single radial sample does not determine an FG coefficient. The data show why setting $V=0$ would change the branch search.

## 1. Setting and currents

Use $x=\cos\theta$ on the round Hopf base, $q=1-x^2$, and geodesic Fefferman–Graham (FG) defining function $\sqrt t$. The angular coordinate $x$ here refers to the FG chart rather than the near-horizon volume label. In a collar of infinity take
$$
 \begin{aligned}
 g={}&h-n\,dT^2
     +\mathcal B[d\psi+H(d\phi+VdT)+W dT]^2+\mathcal F(d\phi+VdT)^2,\\
 h={}&\frac{dt^2}{4t^2}+\frac{d}{4qt}e^E\,dx^2,\qquad
 n=\frac{p}{t}e^A,\quad \mathcal B=\frac d t e^B,\quad
 \mathcal F=\frac{qd}{4t}e^F,\qquad
 p=(1+t/4)^2,\quad d=(1-t/4)^2 .
 \end{aligned}
$$
Assume the FG coefficients are smooth in $t$ through the orders used, including the derivatives in the field equations, with regular axis expansions. In particular assume $A,B,E,F,W,V,H-x/2=O(t^2)$. These are the round FG falloffs relative to pure AdS, with the metric on the boundary fixed and the time unit and rotating frame fixed there. The calculation works with Taylor jets and does not require convergence. Use the basic trace and divergence equations of [de Haro, Skenderis and Solodukhin, (2.5) and §2](https://arxiv.org/pdf/hep-th/0002230#page=7). We state the parts used below.

Let $\rho=\sqrt{n\mathcal B\mathcal F}$. For the Riemannian base $h$, orient the Hodge star by $dt\wedge dx$. Use letters $\alpha,\beta,\gamma$ for the three weights
$$
 \alpha=\rho\mathcal B/n,\qquad
 \beta=\rho\mathcal F/n,\qquad
 \gamma=\rho\mathcal B/\mathcal F,\qquad \alpha\gamma=\mathcal B^3 .
$$
Write $Q=dW+H\,dV$, using $d$ also for exterior differentiation. The off-diagonal [Gram equations](../gram.md#circular-equations) give
$$
 dY=\alpha *Q,\qquad
 d(\beta *dV)=-dH\wedge dY,\qquad
 d(\gamma *dH)=-dV\wedge dY . \tag{1}
$$
Indeed the time-to-angle entries of $G^{-1}dG$ are $-\mathcal B Q/n$ and $-(\mathcal B H Q+\mathcal FdV)/n$, and the $\phi,\psi$ entry is $\mathcal B dH/\mathcal F+V\mathcal B Q/n$. Here $G$ denotes the three-Killing Gram matrix. The collar of the open principal interval is simply connected, so the first current has a potential $Y$. Up to orientation, its difference at the two axes is the [dimensionless Hopf charge](../gram.md#angular-momentum). The two target values are about 20.7154 and 22.1768 in the single-horizon, fixed-rod identification.

## 2. Consequences of a small transverse shift

Assume $V=O(t^9)$. For each of the three weights the radial and angular flux coefficients $\sqrt{\det h}\,h^{ii}$ times the weight are respectively $O(t^{-1})$ and $O(t^{-2})$ on compact principal intervals. Thus (1) gives $dH\wedge dY=O(t^6)\,dt\wedge dx$. If $W=t^2 w(x)+O(t^3)$, then
$$
 Y_x=w+O(t),\qquad Y_t=-q w'/2+O(t).
$$
Since $H_t=O(t)$ and $H_x=1/2+O(t^2)$, the wedge condition makes $w$ constant. Nonzero Hopf charge gives $w\ne0$. In coordinates $(t,H)$, $\partial_tY$ at fixed $H$ is $O(t^6)$. Adjusting an additive constant yields
$$
 Y=2wH+O(t^7).
$$
Substitute this in the last equation of (1). Since $*^2=-1$ on one-forms,
$\gamma *dY=-\mathcal B^3 Q$. The one-form $\gamma *d(Y-2wH)$ has both coordinate entries $O(t^5)$, so its exterior derivative is $O(t^4)$. The terms involving $\mathcal B^3 H\,dV$ and $dV\wedge dY$ are also $O(t^4)$ after differentiation where needed. Hence
$$
 d(\mathcal B^3 dW)=O(t^4)\,dt\wedge dx .
$$
Put $y=1/\mathcal B=t+O(t^2)$. The last identity says $\partial_xW$ at fixed $y$ is $O(y^8)$. This is the source of the following constants, independent of $x$:
$$
 W/w=y^2+c_3 y^3+c_4 y^4+c_5 y^5+c_6 y^6+c_7 y^7+O(t^8).
 \tag{2}
$$
In particular $W_x=O(t^4)$, so $Y_t=O(t^2)$ and $H=x/2+O(t^3)$. All coefficient identities initially proved on the open interval extend by regularity wherever limits are used.

**Why the restriction on $V$ matters.** At the level of the boundary trace, divergence and angular charges alone, the hypothesis cannot be deduced. Consider the mixed part $2\,dT\,j$ of the order-$t^2$ coefficient of the rescaled metric, with
$$
 j=w_0(d\psi+x\,d\phi/2)+\varepsilon qx\,d\phi/4
$$
and constants $w_0\ne0,\ \varepsilon\ne0$. This smooth trace-free perturbation is divergence-free. Indeed the dual of $j$ on the round sphere is $(w_0-\varepsilon x^2/2)m_\psi+\varepsilon x m_\phi$, a combination of Killing fields with coefficients constant on torus orbits. The Hopf density $j(m_\psi)=w_0$ is constant and $j(m_\phi)$ is odd, so the two spins agree. The additional term changes neither spin but gives $V=\varepsilon x t^2+O(t^3)$. This example satisfies the displayed boundary constraints. Its compatibility with a prescribed horizon is a separate global problem.

**Shorter proof for $V\equiv0$ on the two even examples.** Use the [fixed rod identification](../axes.md#input-profiles-and-rods) in which the preferred near-horizon vector is parallel to $m_\psi$. In this special case $Y=2wH+\mathrm{const}$ exactly on a collar. The identity of one-forms $dY=2w\,dH$ continues through a connected analytic principal domain reaching the horizon. Interior analyticity follows locally when the Killing span is timelike everywhere there, as explained in [the global argument](../../global.md#a-necessary-condition-on-the-boundary-stress). In the static throat chart of the rod calculation, with the notation of that note, the limiting Hopf charge density is proportional to $\sqrt{bEF}\, b k/\Gamma$ and $H'=\sqrt K/(DGP^2)$. Since $\sqrt{bEF}$ is constant, $b$ is proportional to $P$ and $\Gamma=G/4$, the ratio $Y'/H'$ is a nonzero constant times $P^3$. It must be constant. The [twist identity](../../../../GEOMETRY.md#axes-signs-and-periods) $K=2\Lambda G^2P^2+P^3$ for constant $P$ then gives constant warp since $\Lambda<0$. This proof for a single shift direction uses neither the higher FG coefficients nor a boundary Killing extension theorem.

## 3. Boundary stress and the radial recursion

Use lower case $a,b,e,f$ for the coefficients at $t^2$ of $A,B,E,F$. The vanishing of the extra order-$t^2$ coefficient of $H$ has already been proved. The trace and conservation of the FG perturbation relative to AdS now give
$$
 a+b+e+f=0,\qquad e'+\frac{q'}{2q}(e-f)=0.
 \tag{3}
$$
For the second relation take the $x$ component of the round boundary divergence. The two horizontal principal strains are $e,f$ and there is no shear between $d\psi+x\,d\phi/2$ and $d\phi$. The time-Hopf momentum term does not contribute. Put $z=(e-f)/2$. Smoothness gives $z(\pm1)=0$.

The following details specify the coefficient computation. Write $U=(A+B+E+F)/2$, $K_0=\sqrt{pd^3}$, $M=d^{5/2}/\sqrt p$, $\delta=t\partial_t$, $P_0=\delta\log p$, $D_0=\delta\log d$, and $S=\delta\log K_0$. The first flux equation in (1), with $W=w t^2 Z$, gives through degree five in $t$
$$
 \delta\!\left[M e^{U+B-A}(2+\delta)Z\right]
 +t\,\frac{M}{d}\partial_x\!\left(q e^{U+B-A-E} Z_x\right)=O(t^6).
 \tag{4}
$$
Here the factor $t^2$ in $W$ has been removed. The dropped $dV$ terms are of higher order. Substitution of (2) in (4) first gives $3c_3=0$. The next coefficient divided by two is $4c_4-2(a+3b)$. Thus
$$
 C=2c_4=a+3b,\quad a=C-3b,\quad
 e=b-C/2+z,\quad f=b-C/2-z,\quad (qz)'=-q b'. \tag{5}
$$
Here $C$ is a constant. Equation (5) follows directly from the second-order flux coefficient and (3), with no need to divide by $C$.

For a logarithmic perturbation $g_*$ and its background derivative $L_0$, define
$$
 \mathcal R(g_*,L_0)=
 \delta^2 g_*+(S+\delta U-2)\delta g_*+
 (\delta U)(L_0-1)+
 \frac{t}{d}e^{-U}\partial_x(q e^{U-E}\partial_x g_*).
$$
With
$$
 I=w^2(4t^4+8t^5),\qquad
 J=\frac{t}{d}\left[e^{A+2B-2U}(2H_x)^2-1\right]
$$
the diagonal Gram equations relative to AdS are, through degree five,
$$
 \begin{aligned}
 \mathcal R(A,P_0)&=I,\\
 \mathcal R(B,D_0)&=J-I,\\
 \mathcal R(F,D_0)+\frac t d\left[e^{-E}(q''+q'(U_x-E_x))-q''\right]&=-J.
 \end{aligned} \tag{6}
$$
In detail, the source terms in the divergence equations for the three log norms $\log n,\log\mathcal B,\log\mathcal F$, apart from the cosmological term, are respectively electric, magnetic minus electric, and minus magnetic. This follows by subtracting the off-diagonal currents times their scalar coefficients in $G^{-1}dG$. The electric contribution through the required orders is $(d/p)(\delta W)^2=I+O(t^6)$ by $c_3=0$. The radial magnetic square starts at degree six. The angular magnetic term minus its AdS background gives $J$, and the extra term on the $F$ row comes from $\log q$. The last equation of (1) yields, through degree four,
$$
 \delta^2 H+(S+\delta(U+B-F)-2)\delta H+
 \frac{t q}{d}e^{F-B-U}\partial_x[e^{A+2B-U} H_x]=0.
 \tag{7}
$$

The radial FG trace identity for the conformally rescaled tangential metric $g_t$ is
$\operatorname{tr}(g_t^{-1}g_t'')=\operatorname{tr}((g_t^{-1}g_t')^2)/2$ with $t$ derivatives in this formula only. Subtract AdS and use $\log|\det g_t/\det g_{t,\rm AdS}|=2U$. Through degree five,
$$
 \delta(\delta-1)U=-\tfrac14
 \left[\sum_{(g_*,L_0)} (\delta g_*)(\delta g_*+2L_0)-2I\right],
 \tag{8}
$$
where the pairs are $(A,P_0),(B,D_0),(E,D_0),(F,D_0)$. The term $-2I$ is the electric contribution to the trace of the squared current.

Equations (6)–(8) determine the needed coefficients successively. At degree $j=3,4,5$ first obtain $U_j$ from (8), with divisor $j(j-1)$. For (7), (6) the divisor is $j(j-2)$. It suffices to know $H$ through degree four and $F,E$ individually through degree three. At degree four only their sum enters the next radial trace, with their common background derivative. For example $U_3=-a/6$, $A_3=a/6+(q b')'$, $B_3=a/6+b-(q b')'/3$ and $H_3=q b'/6$.

## 4. Two angular identities force a homogeneous response

Set $L=(q b')'$, $P=b'$ in this section. Coefficients 3, 4 and 5 of (4), each divided by its degree, give $5c_5=0$ and the two identities
$$
 \begin{aligned}
 0&=-3C^2-40Cb+36c_6-6L+20w^2+4z^2,\\
 0&=-135C^2+540c_6+315c_7+180w^2-360Cb\\
 &\qquad +(32C+48b+4z-18)L-52qP^2-24xPz-36z^2+64z^2/q .
 \end{aligned} \tag{9}
$$
We multiplied the last two normalized coefficients by 6 and 45 and used the derivative of the first identity to eliminate $L',L''$ from the second. The exact checks in [obstruction.py](obstruction.py) generate these coefficients from (2), (4), (6)–(8) and test the homogeneous Kerr values.

At $x=1$, write $v=x-1$, $b=\sum B_i v^i$, $z=\sum Z_i v^i$, $Z_0=0$. Only finite jets are needed. Equation (5) and the first equation of (9) imply, for $i\ge1$,
$$
 \begin{aligned}
 Z_i&=-\frac{i B_i}{i+1}-\frac12\left(Z_{i-1}+\frac{(i-1) B_{i-1}}{i+1}\right),\\
 B_{i+1}&=\frac{(20C/3-i(i+1)) B_i-\tfrac23\sum_{j=0}^i Z_j Z_{i-j}}
                 {2(i+1)^2}.
 \end{aligned}
$$
Assume $P_1=B_1\ne0$. Substitute through $B_5,Z_4$ into the second equation of (9). Let $E_i$ denote the degree-$i$ coefficient of its right side divided by $P_1$, and write $D=B_0+2C/3+3/4$. Then
$$
 E_1=16(P_1-20CD).
$$
Hence $P_1=20CD$ and $CD\ne0$. After this substitution,
$$
 \frac{E_2}{CD}=\frac{80}{3}(-25C+6D-24).
$$
Put $D=25C/6+4$ in the last two coefficients to obtain
$$
 \begin{aligned}
 \frac{E_3}{CD}&=\frac{40}{81}(10250C^2+7560C-459),\\
 \frac{E_4}{CD}&=\frac{10}{243}(337250C^3+113475C^2-144045C+6561).
 \end{aligned}
$$
The two integer polynomials have no common root. Both retain their degree modulo 7. There the first gives $C^2=2$ and the second then reduces to $2C+5=0$, so $C=1$, a contradiction even over the algebraic closure. Thus their resultant is nonzero modulo 7 and therefore nonzero in characteristic zero.

As a cross-check, multiply the second identity in (9) by $q$ to clear the apparent pole, then remove the term proportional to $q$ by subtracting half the degree-one coefficient from the degree-two coefficient. This difference and the coefficients of degrees 3, 4, 5 are all divisible by $B_1$. After division the reduced Gröbner basis over the rationals in $(B_1,B_0,C)$ in graded reverse lexicographic order is
$$
 \left\{\,2C^2/3+C B_0+3C/4,\ B_1\,\right\}.
$$
The **rod** check in the script verifies both eliminations.

It remains to exclude smooth functions flat at the rod. With $B_1=0$ we have $L(1)=0$. Subtract the value at $x=1$ in the first equation of (9). On $[1-\epsilon,1]$ set $M_\epsilon=\sup |b'|$. Then $|b-b(1)|\le\epsilon M_\epsilon$ and $|z|\le\epsilon M_\epsilon$ by integrating (5) from the rod, using monotonicity of $q$ there. Thus $|L|\le (20|C|+2\sup|z|)\epsilon M_\epsilon/3$. Integrate $L=(qb')'$ and use $q\ge1-x$ there. For small $\epsilon$ this implies $M_\epsilon=0$. Ordinary uniqueness for $(b,qb',qz)$ extends the constant solution through the open interval.

Consequently $b,a$ are constant, $z=0$, $e=f$ constant, the Hopf shear vanishes and the momentum $w$ is constant. The normalizable FG data are invariant under the transitive $U(2)$ preserving the round Hopf form. The [global stress argument](../../global.md#a-necessary-condition-on-the-boundary-stress) rules out this symmetry for a non-affine horizon under its stated continuation assumptions.

## Reproduction and limits

Run **python3 -B obstruction.py** here with SymPy installed. The symbolic calculation uses rational functions and polynomial ideals, without numerical tolerances. The geometric reduction, asymptotic hypotheses and continuation steps are written mathematical arguments, without a Lean proof. The vanishing condition on $V$ is an additional assumption. A general exterior may have $V$ at any of the allowed lower orders. This result tests a whole class of branches without deciding their existence in that general situation.
