# Passage through a degenerating AdS end

This note continues [the component analysis](ADS_COMPONENTS.md). It
concerns the scalar boundary problem, with an ordered pair of axes,
at fixed finite order \(n\).

**Finiteness theorem.** The order-\(n\) family has finitely many
connected components over \(0<K<32/729\). The fixed-\(K\) spaces have
only finitely many changes of topological type. In particular the
number of components and the number of independent cycles are uniformly
bounded in \(K\), and the graph type is constant for all sufficiently
small positive \(K\). One may include the order-\(n\) affine resonances
or omit them, restrict to either non-affine sign, or identify the two
orientations when the chosen set is invariant under reflection.

This does not give the numbers or rule out additional components.
The issue addressed here is possible accumulation of changes and of
distinct components at \(K=0\). We prove that near a degenerating axis
the positive solution surface is smooth and projection onto \(K\) has
no critical points. In particular **any loss of regularity of that
projection as \(K\to0\) occurs with comparable end slopes**. The proof
does not require simplicity of the one-sided limiting matching roots.

Use \(R=Q'\), \(F=\log G,\ B=\log P,\ L=P/G,\ J=K/(G^3L^2)\),
\(a=QF'\), \(d=Q(F'+B')\), and
\[
 \nu=(\sqrt5-1)/2,\qquad \phi=1+\nu,\qquad
 \nu^2+\nu=1,\quad 1<\phi<2<\phi+\nu=\sqrt5<3 .
\]
The [symbolic companion](verify_ads_passage.py) checks algebra used
in forming the dynamical system and the linearizations.

## 1. The two sides of the long region

Reflect if needed and put the degenerating axis at \(x=0\). Write
\(k=Q'(0)\) in a fixed interval normalization. For a sequence with
\(k\to0\), we may pass to the limits described in
[sections 7–10](ADS_COMPONENTS.md#7-the-end-rescaling-and-a-second-finiteness-theorem)
of the component analysis. In particular \(K\to0\).

* At fixed \(x>0\) the limit is a singular exterior with a simple
  opposite axis where \(G,P\) vanish to first order. At \(x=0\) it
  has \(G\to1,\ Q/x^2\to2,\ R/x\to4,\ L\to0,\ J=0,\ a/x\to0\).
  Such exteriors are isolated after scaling.
* In inward distance \(y=x/k\) with \(Q\) rescaled by \(k^{-2}\),
  the limit of the regular jets at \(y=0\) gives one of three
  solutions on \(0<y<\infty\) with \(L=0\). We call these the
  half-line profiles. They have \(G\equiv1\), or \(G\) increasing
  to 1 from a zero of order \(\alpha=1,2\). Use \(\alpha=0\) for
  the constant case.
* On every intermediate scale \(x\to0,\ x/k\to\infty\), the state
  approaches \(G=1,\ Q/x^2=2,\ R/x=4,\ L=J=0,\ a/x=0\).
  Also \(d/x\to2\), by the energy with \(a/x\to0\).

### The regular shooting variables

In unit-slope coordinates at either regular axis the three jets
\[
 g=G(0),\qquad p=G_y(0)+2g(1-g),\qquad
 D=G_{yy}(0)+2(1-g)(p-g)
\]
are analytic coordinates, without imposing positivity. Use the
[regular scalar jet construction](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes).
They determine the local solution and
\[
                         K=2gpD . \tag{1}
\]
At the initial axis of each half-line profile exactly one of the
three factors is positive. Denote it by \(\theta\), with reference
value \(\theta_*\). It is \(g,p,D\) for \(\alpha=0,1,2\), respectively.
When the other two are zero, varying \(\theta\) gives the \(L=0\)
family
\[
 (QF_y)_y=2G-2,\quad Q_{yy}=6G-2,\quad
 QF_y=(R-4x_*)/3,\quad x_*=y+h_*,\quad
 h_*=(1-3\alpha)/4 . \tag{2}
\]
Here \(R=Q_y\). Indeed start with \(G=y^\alpha H,\ H(0)=c>0\),
where \(c\) varies with nonzero derivative in \(\theta\). The integral
equations for this family use
\[
 Q=y-y^2+6\int_0^y(y-z)G(z)\,dz,\qquad
 Q(\log H)_y=(\alpha-2)y+
   2\int_0^yG(z)\,dz-\frac{6\alpha}{y}\int_0^y(y-z)G(z)\,dz .
\]
They contract on a small disk by the argument of the half-line
construction, with \(H\) bounded away from zero. Differentiation
gives the scalar jet equations as in [section 4](ADS_COMPONENTS.md#4-the-two-exceptional-profiles).
Substitution at \(y=0\) gives \(\theta=c,c,2c\), respectively,
with the other two factors zero. This proves the assertion by jet
uniqueness.

On a half-line profile put \(dt=dy/Q\), \(t(\infty)=0\), and let
\(\omega=\sqrt{2C/3}\), where
\[
 C=R^2-2Rx_*-2x_*^2-\tfrac32 Q(6G-4)
      =\tfrac38(1+6\alpha-3\alpha^2)>0.
\]
The [identity for \(Z=P\sqrt{G/Q}\)](ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles)
gives, for every jet variation,
\[
 \delta Z=Ae^{\omega t}+Be^{-\omega t},\qquad
                    K_{[2]}=4\omega^2 AB , \tag{3}
\]
where \(K_{[2]}\) is the quadratic Taylor term around this profile.
In (3) \(B\) denotes a coefficient rather than \(\log P\).
The two coefficients vanish on the \(\theta\) variation. By (1)
they are nonzero multiples of the two small factors in some order,
since the product of the two linear forms is a nonzero multiple of
that product of factors. Both multiples are positive. To check the
sign it suffices to identify the coefficient of the singular
\(e^{-\omega t}\) term as \(y\downarrow0\). For \(\alpha=0\) a
variation of \(p\) with unit coefficient gives
\(\delta Z\sim y^{-1/2}\). For \(\alpha=1,2\) take a unit variation of
\(g\). Expanding
\(P=2G(1-G)+(QG_y)_y-QG_y^2/G\) gives
\(\delta P=\alpha^2/y+O(1)\), since \(\delta Q=O(y^2)\) and the only
pole comes from differentiating \(1/G\). Thus the singular term is
positive in both cases. The other sign follows by the product
identity.

Use the two linear forms from (3) on the two small factors and
multiply them both by \(\sqrt{\theta/\theta_*}\). Denote these exact
analytic coordinates by \(A_0,B_0\). Set
\[
 A_0=\tfrac{\epsilon}{2}(1+\rho),\quad
 B_0=\tfrac{\epsilon}{2}(1-\rho),\quad
 K=\omega^2\epsilon^2(1-\rho^2).
 \tag{4}
\]
Positive data have \(\epsilon>0,\ |\rho|<1\). All local estimates in
the rescaled variables will extend uniformly to the closed range
\(-1\le\rho\le1\), including derivatives.

### Intrinsic section and flow

In any positive chart use
\[
 X=R-\tfrac32 d,\quad X'=1-\tfrac32J,\qquad
 r=R/X,\quad q=Q/X^2,\quad u=a/X,\quad s=L,\quad b=K/L^2 .
\]
We work only where \(X>0,\ s>0\) and \(L\) increases, near the state
\[
                    (r,G,u,s,b)=(4,1,0,0,0). \tag{5}
\]
Here \(v=d/X=(2r-2)/3\). The energy gives
\[
 J=b/G^3,\quad
 q=\frac{r(u+v)-u^2+uv-v^2}{6G+s+J-4},\quad
 \ell=v-2u,\quad \chi=1-\tfrac32J .
\]
At (5), \(q=\ell=2\). Using time \(\tau=\log s\) gives the analytic
equations
\[
 \begin{aligned}
 \dot r&=q(6G-2-\chi r)/\ell,&
 \dot G&=Gu/\ell,&
 \dot u&=q(2G-2+s-\chi u)/\ell,\\
 \dot s&=s,&\dot b&=-2b .
 \end{aligned} \tag{6}
\]
Indeed \(Q(\log L)'=d-2a\). This describes the full energy shell
modulo translation and positive coordinate scaling. To reconstruct
one may choose \(X>0\) at a section, evolve
\(\dot X=qX\chi/\ell,\ \dot x=qX/\ell\), then use \(Q=qX^2\).
The energy uniquely determines \(Q\) locally in this chart and is
preserved by the original evolution, so this reconstruction agrees
with that evolution. The section \(s=s_0\), for small fixed \(s_0>0\),
has four variables \((r,G,u,K)\).

### The section approached from the opposite end

From the simple opposite end of an exterior, use unit-slope jets
in the reverse direction, then orient the data at the section as
in (6). At the reference jet \(g=0,\ p,D>0\). The local map of
these three jets to the four section variables is analytic by the
regular construction and transverse crossing on the left part
of the reference exterior. Its differential is injective.
A variation giving zero section data can have only the effect
of a translation and scaling in the original interior Cauchy
data, since only \(X\) and the position at the section have been
discarded. By uniqueness of the regular linearized interior equations
the same holds all the way back to the end. Continuity at that end
and its fixed position and fixed nonzero slope eliminate both
infinitesimal coordinate changes. Hence all three jet variations
are zero. This argument can also be carried out in
\((Q,R,G,G',G'',W)\), since at the section the logarithmic data
determine those six quantities by (1) of the component analysis
and differentiation of the reconstruction formula for \(P\).

Consequently the right data form a smooth analytic hypersurface
in the section. Restriction of \(K\) to it is a submersion at the
reference point by (1). The left data for \(K=0\) emerging from
the equilibrium (5) are an analytic curve in the section, as will
also follow from the coordinates below. The reference intersection
is isolated on that curve. In fact the two positive amplitudes in
[the exterior construction](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end),
with signs as there, give the local unstable solutions after a
change of coordinate scale. To check the correspondence, for \(b=0\)
one has \(X'=1\), hence \(X=x\) after translation. Along an orbit
approaching (5) exponentially in negative \(\tau\)-time,
\(\dot X/X=q/\ell=1+O(e^{c\tau})\) for some \(c>0\), so \(X/s\)
tends to a positive constant. This gives exactly a germ of (27)
of the component analysis, with the same limits. Conversely each
such exterior gives an orbit of (6). The free coordinate scaling
does not change the intrinsic section data. The strict sign of
the leading warp variation persists near the reference exterior,
so every nearby intersection gives a valid exterior with the same
count by the argument there. Finiteness in that result therefore
gives isolation here.


## 2. Analytic coordinates near (5)

The linearization of (6) in the first three variables is
\[
 \dot r=-(r-4)+6(G-1)+6b,\qquad
 \dot G=u/2,\qquad \dot u=2(G-1)+s-u .
\]
Use coordinates \((z,s,j,h,b)\) centered at (5), keeping \(s,b\)
unchanged. The eigenvalues in this order are
\(\nu,1,-1,-\phi,-2\). Normalize the eigenvectors by taking their
components in \((r-4,G-1,u)\) to be, respectively,
\[
 (6/(1+\nu),1,2\nu),\quad (3/2,1/2,1),\quad
 (1,0,0),\quad (-6/\nu,1,-2\phi),\quad (-6,0,0).
\]
We use \(V=(z,s)\), \(Y=(j,h,b)\) just in the passage calculation.
There is an analytic change tangent to these linear coordinates
such that
\[
 \begin{aligned}
 \dot z&=\nu z+N_z(V,Y),&\dot s&=s,\\
 \dot j&=-j+N_j(V,Y),&\dot b&=-2b,\\
 \dot h&=(-\phi+A(V,Y))h+E(V,j,b),\\
 |N_z|+|N_j|&\le C|V|\,|Y|,\quad |A|\le C|V|,\qquad
 |E|\le C|V|(|j|+\sqrt{|b|})^3 .
 \end{aligned} \tag{7}
\]
In particular the stable and unstable coordinate planes carry
exactly the linear flows.

Here are details of the construction, to specify the regularity at
the orders needed below. First parameterize the stable plane by an
analytic map tangent to its eigenvectors, solving the invariance
equation with the linear stable flow on the parameter space.
For a coefficient of total degree at least two the scalar divisor
is the sum of the source eigenvalues with multiplicities minus the
target eigenvalue. For the three changed coordinates \(z,j,h\)
these divisors are bounded away from zero, since the sum is at most
\(-2\) and \(-\phi>-2\). The unchanged equation for \(b\) is already
linear. The same construction on the unstable plane works since the
degree-two and higher sums are at least \(2\nu>1\). For convergence
one can use the norm of absolutely summed Taylor coefficients
weighted by the polydisk radius to the total degree. This is a
Banach algebra, and the diagonal inverse on degree at least two
is bounded by the reciprocal divisor bound. The equation for the
correction to the linear embedding is that inverse applied to the
original nonlinear terms composed with the embedding. On the ball
of corrections of norm at most the radius these terms have norm
\(O(\text{radius}^2)\) and Lipschitz constant \(O(\text{radius})\)
by their convergent series. Thus contraction gives the desired
embeddings. Their sum is an analytic change of coordinates by the
inverse function theorem. The nonlinear terms now vanish on both
coordinate planes and are \(O(|V||Y|)\).

It remains to change the \(h\) coordinate by subtracting a graph
\[
                   h=H_1(V)j+H_2(V)j^2+H_3(V)b
\]
whose invariance defect has no terms of weights 1 and 2 in \(j,b\)
of respective weights 1 and 2. Require \(H_i(0)=0\). Substitution
in the vector field, starting at weight 1, gives the operator
\[
                 \nu z\partial_z+s\partial_s+\phi-w
\]
on an unknown coefficient of weight \(w=1,2\). On series vanishing
at zero its inverse is bounded since \(\nu+\phi-2>0\).
All additional terms at a given weight involving a coefficient
of that same weight are products with analytic factors vanishing
at \(V=0\). More explicitly, the weight-one equation has corrections
from the \(j,h\) linear part of the nonlinear terms, applied to
\((1,H_1)\) and multiplied by \(1\) or \(-H_1\). Their coefficients
vanish at zero. At weight two the terms containing \(H_2,H_3\)
come from this same linear part and already known \(H_1\), or from
differentiating \(H_2 j^2\) against the \(j\) equation. The term
with the linear \(-j\) is included in the displayed operator.
Derivatives in \(V\) against nonlinear terms can only involve
lower-weight coefficients since \(\dot V-(\nu z,s)=O(|Y|)\).
Known derivatives are analytic on a smaller polydisk. Thus the same
norm argument, first for weight one and then for weight two, is a
contraction after shrinking. Subtracting the graph preserves both
plane restrictions and gives (7), with the stated estimate on \(E\)
by absolute convergence of the remaining monomials.

## 3. The incoming data

Choose a fixed large \(M\). On a finite neighborhood in \(y\) of
the incoming section to be specified, \(L/\epsilon\) extends
analytically in \(\theta,\epsilon,\rho\) at \(\epsilon=0\), since
\(L=0\) on (2). At \(\theta=\theta_*,\epsilon=0\), its value is
\[
 S(y)=\frac{\sqrt Q}{G^{3/2}}
     \left(\frac{1+\rho}{2}e^{\omega t}
          +\frac{1-\rho}{2}e^{-\omega t}\right) . \tag{8}
\]
This is the first variation (3). It is positive and satisfies
\(S(y)/y\to\sqrt2,\ S_y\to\sqrt2\) at infinity uniformly in \(\rho\)
by (25) in the component analysis, or the explicit constant profile.
Thus the crossing \(L/\epsilon=M\) in that part of the half-line
is analytic for nearby data by the implicit function theorem. No
uniqueness of earlier crossings is needed. In computing (6) there,
use \(J=K/(G^3L^2)\) and \(Q B_y=Q(F_y+(\log(L/\epsilon))_y)\).
All state variables extend analytically, and
\(s_{\rm in}=\epsilon M,\ b_{\rm in}=\omega^2(1-\rho^2)/M^2\).

At \(\epsilon=0,\theta=\theta_*\), the orbit for \(S\ge M\)
is on the stable plane of (7), with time \(\log S\). Indeed it
solves (6) by a limit on each finite subinterval, and converges
to (5). Any orbit staying sufficiently close for all forward time
with \(s=0\) has \(z=0\), since \(\dot z=(\nu+O(|Y|))z\) there.
On this plane the exact incoming values are
\[
 j_{\rm in}=6\sqrt2\,\omega\rho/M,\qquad
 h_{\rm in}=
 \begin{cases}
 -(\nu c/2)\,2^{\phi/2}M^{-\phi},&\alpha=1,2,\\
 0,&\alpha=0 ,
 \end{cases} \tag{9}
\]
where \(c>0\) is the coefficient in (25) of the half-line result.
To verify this, put \(v_Z=Q(\log Z)_y\) with the leading variation
of \(Z\) used in (8) in place of \(Z\) at zero. Then
\[
 X=x_*-\tfrac32v_Z,\qquad R-4X=3a+6v_Z,\qquad v_Z\to\omega\rho.
\]
It follows that \(S(r-4)\to6\sqrt2\,\omega\rho\). Also
\(S^\phi(G-1)\to-(\nu c/2)2^{\phi/2}\) in the nonconstant cases,
using \(a'=2(G-1)\) and the derivative estimate in the proof of
(25). The eigenvectors in section 2 and linear stable flow give
(9), since on the stable plane \(G-1=h+O(S^{-2})\).

### Transversality of the half-line data

For all real \(|\rho|\le1\),
\[
 \left.\frac{\partial z_{\rm in}}{\partial\theta}
                      \right|_{\epsilon=0,\theta=\theta_*}\ne0 . \tag{10}
\]
First consider a nonconstant half-line. Vary the initial coefficient
of (2) with \(k=1\) fixed. In the following argument \(x\) denotes
\(x_*=y+h_*\). The variation \(U=\delta Q\) with respect to \(c_0\)
in \(G\sim c_0 y^\alpha\) solves
\[
 \mathcal D U=0,\qquad
 \mathcal D=Q\partial_x^2-\tfrac43(R-x)\partial_x+6G-4 ,
\]
by the first integral (12) in the component analysis. By scaling,
\(P_0=2Q-xR\) solves \(\mathcal D P_0=-4C/3\).
Moreover \(P_0>0\) on the entire half-line. For \(x\ge0\),
\(Q-2x^2\) is positive, increasing and concave since its derivative
is \(3a>0\) and \(a'\le0\). This gives
\(P_0=2(Q-2x^2)-3xa>0\). For \(x<0\) the endpoints of this part
have positive \(P_0\). At a zero one would have \(2Q=xR\),
\(0<t_0=R/x<4\) since \(a>0\), and
\[
 C/x^2=t_0^2+(1-\tfrac92G)t_0-2>0 .
\]
Thus \(t_0+2-6G>(-t_0+2+8/t_0)/3>0\), giving
\(P_0'=x(t_0+2-6G)<0\). This is incompatible with positivity at
both ends.

For \(\mathcal W=U'P_0-UP_0'\),
\[
 \mathcal W'=\frac{4(R-x)}{3Q}\mathcal W+\frac{4C}{3Q}U .
\]
Initially \(U\) has positive leading term of order \(\alpha+2\)
by \(Q''=6G-2\), so \(U,\mathcal W>0\), and both inequalities persist
since \((U/P_0)'=\mathcal W/P_0^2\). At infinity the coefficient of
\(\mathcal W\) is \(2/x+O(1/x^2)\), so
\(\mathcal W\ge c_1 x^2\) there with \(c_1>0\).

If (10) failed, the linearized variation in the section coordinates
at \(s=0\) would stay on the linear stable plane. At fixed \(S\)
the variations of \(r,q,G,u\) would be \(O(1/S)\).
Upon reconstruction in \(y\), this gives \(U=O(y)\), \(U'=O(1)\).
Indeed \(d\log X/d\log S=q\chi/\ell=1+O(1/S)\), with variation
\(O(1/S)\), so \(\delta X=O(S)\) at fixed \(S\). The translation
in \(x_*=X+3v_Z/2\) is bounded with bounded variation there.
For the latter assertion use \(v_Z=Q B_y-(R-a)/2\), a smooth
multiple of \(X\) vanishing at (5), hence \(O(1)\) with variation
\(O(1)\). At fixed \(S\),
\[
 Q-2x_*^2=O(S),\qquad R-4x_*=O(1)
\]
with the same bounds on their variations, since \(q-2,r-4=O(1/S)\).
Changing to fixed \(x_*\) preserves those variation bounds by
\((Q-2x_*^2)'=3a=O(1)\) and
\((R-4x_*)'=6(G-1)=O(1/S)\). Hence the asserted estimates follow.
They imply \(\mathcal W=O(x)\) using \(P_0=O(x),\ P_0'=O(1)\),
contradicting the quadratic lower bound. This proves (10)
for \(\alpha=1,2\).

### The constant half-line and its subleading term

For the constant case we require the coefficient of the other
linear mode as well. At \(\epsilon=0,\theta_*=1\) the variation
\(f=\partial_\theta G\) in (2) satisfies
\[
 ((y+2y^2) f_y)_y=2f,\qquad f(0)=1 .
\]
With \(w=1+4y\) this becomes
\(((w^2-1)f_w)_w=f\). At infinity it has two independent convergent
series with leading powers \(w^\nu,w^{-\phi}\), respectively,
followed by powers smaller by even integers. Substitution for a
leading power \(p\) and coefficients \(c_0=1,c_1,\ldots\) gives
\[
 \frac{c_m}{c_{m-1}}=
 \frac{(p-2m+2)(p-2m+1)}{(p-2m)(p-2m+1)-1}.
\]
These series converge for \(w>1\) by the ratio test. Both coefficients
in their linear combination for \(f\) are nonzero. The growing term
is necessary since \(f\) is positive increasing by its equation.
For \(p=\nu\) all coefficients after the first are negative, and
the ratio is \(1-1/m+O(1/m^2)\). Thus \(|c_m|\) is asymptotic to
a strictly positive multiple of \(1/m\), by summing logarithms of
the ratios after multiplying by \(m\). That series alone diverges
at \(w=1\), contrary to regularity there.

In this case \(S=\sqrt2\,y+(1-\rho)/(2\sqrt2)\) by (8).
At fixed \(S\) the variation of \(G\) is the same \(f\), since
the reference \(G\) is constant. In particular (10) follows,
as a variation confined to the stable plane could not grow.
For later use denote the \(\theta\) derivatives of \(z,h\) along
the constant reference orbit at fixed \(S\) by \(Z_1,H_1\). Then
\[
        \lim_{S\to\infty}S^{-\nu}Z_1=c_+,\qquad
        \lim_{S\to\infty}S^\phi H_1=c_- ,\qquad c_+c_-\ne0 , \tag{11}
\]
with both constants independent of \(\rho\).

To verify the second assertion carefully, the plane
\(s=0,G=1,u=0\) maps to \(s=z=h=0\) near (5). Its dynamics in
\(r,b\) are stable, so it lies on the stable plane. There
\(G-1=h+O(S^{-2})\) along each orbit, forcing the coefficient
of \(S^{-\phi}\) in \(h\) to vanish. The two planes thus agree
locally by their dimension and identical tangent planes. The
linearized variation of \(G\) at fixed \(S\) is consequently
a linear combination of \(Z_1,H_1\) with coefficients analytic
in \(1/S\) and both equal to 1 at zero, since the reference
\(j,b\) are constant multiples of \(1/S,1/S^2\).
The \(Z_1\) equation in (7) is scalar linear with coefficient
\(\nu\) plus an analytic function of \(1/S\) vanishing at zero.
Hence \(Z_1\) is \(S^\nu\) times a function analytic in \(1/S\).
The \(H_1\) equation is
\(\dot H_1=-\phi H_1+O(S^{-3})Z_1\), giving
\(H_1=c_- S^{-\phi}+O(S^{\nu-3})\) since \(\phi+\nu<3\).
The leading and subleading powers in (11) therefore have exactly
the two coefficients of the corresponding powers in \(f\), when
expressed in \(S\). No integer decrement of \(\nu\) equals
\(-\phi\). The affine relation between \(y\) and \(S\) has
\(\rho\)-independent leading coefficient, proving (11).


## 4. The passage estimate

Fix sufficiently large \(M\) and a sufficiently small positive
\(s_0\). Translate \(\log s\) time to run from 0 to
\[
 T=\log\frac{s_0}{M\epsilon},\qquad
 s(t)=s_0 e^{t-T},\qquad b(t)=b_0 e^{-2t},\qquad
 b_0=\omega^2(1-\rho^2)/M^2 .
\]
From now on \(t\) refers only to this time. By (10), the initial
shape coordinate \(\theta\) can be replaced by \(z(0)\), leaving
the incoming conditions
\[
 j(0)=J_0(z(0),\epsilon,\rho),\qquad
 h(0)=H_0(z(0),\epsilon,\rho), \tag{12}
\]
analytic with the reference values (9) at \(z(0)=\epsilon=0\).
Prescribe \(z(T)=z_*\) in a small interval about the exterior
value. We will prove that for \(T\) sufficiently large the passage
in a small neighborhood of (5) is unique and satisfies
\[
 \begin{aligned}
 j(T)&=\epsilon\{c_j(z_*)\rho+o(1)\},\\
 h(T)&=\epsilon^\beta\{c_h(z_*)+o(1)\},\quad
 \beta=\begin{cases}\phi,&\alpha=1,2,\\
                     \phi+\nu,&\alpha=0 .
       \end{cases}
 \end{aligned} \tag{13}
\]
Here \(c_j>0,\ c_h\ne0\). The errors tend to zero uniformly together
with derivatives by \(\partial_{z_*},\partial_\rho,\epsilon\partial_\epsilon\).
All assertions apply locally in \(z_*\) and uniformly for
\(|\rho|\le1\).

### Mixed boundary problem and bounds

For the contraction introduce weighted functions
\[
 U(t)=e^{\nu(T-t)}z(t),\qquad
 J_1(t)=e^t j(t),\qquad H_2(t)=e^{\phi t}h(t).
\]
In these variables the integral equations are obtained by integrating
the following right sides backwards from \(U(T)=z_*\) and forwards
from (12), respectively:
\[
 \begin{aligned}
 U'&=e^{\nu(T-t)} N_z(V,Y),\\
 J_1'&=e^t N_j(V,Y),\\
 H_2'&=A(V,Y)H_2+e^{\phi t} E(V,j,b).
 \end{aligned} \tag{14}
\]
On a ball of radius \(d_0\) in the three uniform norms, arrange also
\(s_0,\sqrt{|b_0|}\le d_0\). Then \(|V|\le C d_0 e^{-\nu(T-t)}\)
and \(|Y|\le C d_0 e^{-t}\). By (7) the bounds for the three rows
in (14) are
\[
 C d_0^2 e^{-t},\quad
 C d_0^2 e^{-\nu(T-t)},\quad
 C d_0^2 e^{-\nu(T-t)}
      + C d_0^4 e^{-\nu T} e^{-(3-\phi-\nu)t}.
 \tag{15}
\]
The corresponding difference bounds have one fewer factor of
\(d_0\) times the distance between inputs. These follow by expanding
the analytic functions with the factors in (7), including the
weighted order of \(E\). All kernels have uniformly bounded integrals.
Take \(d_0\) small, then \(M\) large and \(s_0,|z_*|\) small so
the boundary values (9) and \(|z_*|\) are less than \(d_0/4\).
The \(z(0)\) argument in (12) is \(e^{-\nu T}U(0)\), giving
arbitrarily small additional Lipschitz constants for \(T\) large
with the section fixed. Hence (14) is a uniform contraction.
To prove uniqueness without assuming weighted bounds on the given
orbit we bound every small passage as follows.

As long as an orbit remains in a sufficiently small neighborhood,
the stable equations for \((j,h,b)\) give
\(|Y(t)|\le C|Y(0)|e^{-t/2}\) by variation of constants and
Gronwall, since the nonlinear terms have size \(O(|V||Y|)\).
Then the backwards \(z\) equation gives
\[
 \|U\|_\infty\le |z_*|+
 C(\|U\|_\infty+s_0)\int_0^T |Y|\,dt.
\]
For small data this is at most \(d_0\) after absorption, using
the small stable neighborhood. Now the stable equations again,
with \(\int |V|=O(d_0)\), give
\(\sup e^t|Y(t)|\le C |Y(0)|\) with an absolute constant.
Lastly the \(H_2\) equation uses only \(|V|,j,b\) to bound its
inhomogeneous term, so Gronwall gives the full weighted bound
for \(H_2\) as well. The incoming values now have the small sizes
in (9) up to \(o(1)\) by (12). Choosing the sizes above with
sufficient margin proves that every such small passage is the
weighted fixed point.

### Evaluation of the leading terms

For \(w=t-T\le0\) fixed, the solution tends to the unstable orbit
\[
             V_{\rm out}(w)=(z_* e^{\nu w},s_0 e^w),\qquad Y=0 ,
\]
by the first estimate in (15). For fixed \(t\ge0\) the limit is
the stable orbit (9), \(s=z=0\). These statements are uniform on
bounded subintervals of the indicated variables. In the equation
for \(J_1\), separate the term
\((\partial_j N_j)(V,0)J_1\). The remaining terms have integrals
tending to zero since they are bounded by a constant times
\(e^{-\nu(T-t)}(e^{-(\phi-1)t}+e^{-t})\), using (7).
It follows that
\[
 J_1(T)\longrightarrow
 \frac{6\sqrt2\,\omega\rho}{M}
 \exp\!\left(\int_{-\infty}^0
      (\partial_j N_j)(V_{\rm out}(w),0)\,dw\right). \tag{16}
\]
Indeed the coefficient in the scalar linear equation converges
in the outgoing coordinate and is bounded by \(C e^{\nu w}\).

For \(H_2\) the multiplier transporting the initial value tends to
\[
 \mathcal A(z_*)=
       \exp\!\left(\int_{-\infty}^0 A(V_{\rm out}(w),0)\,dw\right).
\]
The same limit holds for transport from any fixed \(t\) to \(T\).
The integral of the inhomogeneous term is \(O(e^{-\nu T})\) by
(15). Thus for the two nonconstant profiles (9) immediately gives
a nonzero limit for \(H_2(T)\), independent of \(\rho\).

For the constant profile we compute the limit of \(e^{\nu T}H_2(T)\).
First, on each bounded incoming interval, \(U(t)\) converges to
the solution of the scalar equation
\[
 U_\infty'(t)=(\partial_z N_z)(0,Y_{\rm in}(t))\,U_\infty(t),
 \qquad U_\infty(\infty)=z_* , \tag{17}
\]
where \(Y_{\rm in}\) is the stable reference orbit. This follows
from the backwards integral in (14) by the integrable bound
\(Ce^{-t}\) and the fact \(e^{\nu(T-t)}s(t)\to0\) there. For
example take limits on bounded intervals by equicontinuity and
use that bound to identify the terminal condition, which gives
a unique limit. Consequently on these intervals
\(e^{\nu T}z(t)\to e^{\nu t}U_\infty(t)\).
The \(H_2\) initial value multiplied by \(e^{\nu T}\) tends to
\((\partial_z H_0)(0,0,\rho)U_\infty(0)\), since \(e^{\nu T}\epsilon\to0\).
The scaled inhomogeneous term \(e^{\nu T+\phi t}E\) in (14) is
dominated by \(C e^{-(3-\phi-\nu)t}\). Its limit at fixed \(t\)
is the linearization in \(z\) along the stable reference orbit
applied to \(e^{\nu t}U_\infty(t)\), times \(e^{\phi t}\).
Here the derivatives in \(j,b\) at \(V=0\) vanish. The initial
term plus the integral of these limits, before outgoing transport,
is precisely the coefficient of the decaying mode in the
linearized half-line calculation.

More explicitly, \(Z_1\) of (11) is evaluated at \(S=M e^t\).
By (17) the limiting variation \(e^{\nu t}U_\infty(t)\) is
\(z_* Z_1(M e^t)/(M^\nu c_+)\). By (12) its associated \(h\)
variation has the initial value of that same multiple of \(H_1\)
of (11). Since \(A(0,Y)=0\), the integrated scaled equation is
exactly the one for \(e^{\phi t}H_1\) with the same multiple.
Applying (11) and the outgoing transport gives
\[
 \lim e^{\nu T}H_2(T)=
       \mathcal A(z_*)\frac{z_*c_-}{M^{\nu+\phi}c_+}. \tag{18}
\]
The reference \(z_*\) is nonzero. On the unstable plane the leading
term in \(G-1\) in negative time has the sign of \(z_*\) if it
is nonzero. For \(z_*=0\) the first nonzero term would be \(s/2>0\)
by the eigenvectors, impossible for the exterior. We may keep
\(z_*<0\) throughout this neighborhood.

Equations (16)–(18) give (13) using \(e^{-T}=M\epsilon/s_0\).
The corresponding uniform derivative estimates can be obtained
directly by complexifying the contraction. For clarity, take
\(|\operatorname{Im}T|<c\) with \(\operatorname{Re}T\) large and
integrate along \(t=\sigma T,\ 0\le\sigma\le1\).
Use the same analytic equations in the weighted variables,
with a fixed small complex enlargement of \(z_*,\rho\).
All estimates for the kernels hold with real parts, and their
integrals with respect to arc length gain at most the bounded
factor \(|T|/\operatorname{Re}T\). This gives holomorphic dependence
by iteration on the fixed \(\sigma\) interval. The endpoint limits
above hold uniformly there on smaller parameter neighborhoods.
In fact near each endpoint, in real distance
\(\operatorname{Re}t\) or \(\operatorname{Re}(T-t)\), the tangent
\(T/\operatorname{Re}T\) tends to 1. The same integrable estimates
control the tails. For (17) the bounded-interval argument also
applies to any converging complex parameter sequence, giving
uniformity by compactness. The linear coefficients in (11) extend
to complex \(\rho\) by the same convergent expansions and the
identity theorem. Cauchy estimates on smaller neighborhoods yield
the stated bounds for derivatives of the errors, including
\(\partial_T=-\epsilon\partial_\epsilon\).


## 5. Reduction to an irrational power

For brevity write \(z=z_*,\ j=j(T),\ h=h(T)\) at the outgoing
section. The coordinates \((z,\epsilon,\rho)\) can be changed
locally to \((z,j,K)\) at every sufficiently small
\(\epsilon>0,\ |\rho|<1\). Indeed (4) and (13) give
\[
 \det\frac{\partial(j,K)}{\partial(\epsilon,\rho)}
      =-2c_j(z)\omega^2\epsilon^2(1+o(1)).
\]
No uniform assumption that \(\rho\) stays away from the endpoints
is needed. Put
\[
 D_*=\frac{j^2}{c_j(z)^2}+\frac{K}{\omega^2}.
\]
Then \(D_*=\epsilon^2(1+o(1))\), where the error has the same
derivative control as (13). Locally \(h\) is a graph and satisfies
\[
 h=c_h(z)D_*^{\beta/2}(1+o(1)),\qquad
 \partial_j\log |h|=
       \frac{\beta j}{c_j(z)^2 D_*}+o(1/\epsilon),\qquad
                 \partial_z\log|h|=O(1). \tag{19}
\]
The derivatives are at fixed \(K\). To see the uniformity, inversion
of the displayed Jacobian expresses \(\epsilon\partial_j\) and
\(\partial_z\) in the new variables as bounded combinations of
\(\epsilon\partial_\epsilon,\partial_\rho,\partial_z\) in the old
ones. In particular the error in the first formula remains \(o(1)\)
after these derivatives. It follows that \(h_j,h_z\to0\).

### Coverage of the local description

Every sequence of matched regular profiles with the given
degeneration limits is represented above for all sufficiently late
indices. The incoming jets converge to the specified half-line
jets. The two small factors give (4) with \(\epsilon\to0\), so
the analytic crossing \(L/\epsilon=M\) persists. The outgoing
section near a fixed positive interior point is the one from the
simple right germ. Between the two sections the state stays in
the small neighborhood used for (7) and \(L\) increases. To check
this uniformly, a sequence of candidate points of failure can
have bounded \(y=x/k\), intermediate scale, or \(x\) bounded away
from zero. In the first case take a convergent subsequence of
\(\rho\). Formula (8) and the analytic extension at \(\epsilon=0\)
give the incoming stable orbit on compact \(y\) intervals past
the chosen large-\(M\) crossing. In the second case the intermediate
limit is precisely (5), and in the third case the limiting exterior
is in the same neighborhood up to the small-\(s_0\) section.
In all three cases \(\ell>0,\ X>0\) and the state is small, a
contradiction after choosing the sections with strict margins.
The uniqueness in section 4 now applies.

Conversely, a nearby match with \(\epsilon>0,\ |\rho|<1\) produces
a regular positive profile. On the initial fixed unit-slope piece,
\(Q>0\) up to the crossing except at the simple axis by analytic
dependence. At the crossing \(G,P>0\). The argument following
(17) of the component analysis applies verbatim on this piece.
A first zero of \(P\) where \(G>0\) contradicts \(K>0\), while
a first zero of \(G\) from the crossing side forces \(P<0\) near
that zero. The endpoint values are positive by (1), (4) and the
positive \(\theta\). The same reasoning applies from the right-hand
section, since the right jets have \(p,D>0\) and \(K>0\).
The intervening positive solution follows from (6) and its
reconstruction with \(X>0\). The coordinate scales and positions
are adjusted uniquely to align the sections and then normalize
the full interval. Each local passage and matching chart is
analytic at positive data. The inverse on the matched family is
also analytic there by recovery of the jets and the transverse
sections. Thus local regularity in these charts gives regularity
in the original ordered profile space. The count and sign are
locally constant at non-affine regular profiles. No fixed-order
affine resonances can occur with \(k\to0\) by their simple limits.

### An analytic critical-point test

The following elementary test allows an arbitrarily multiple
exterior root. Let \(N(v,j,K)\) be real analytic near zero, with
\(N(v,0,0)\) having an isolated zero at zero. Suppose
\(K>0,\ d_*^2=a j^2+b K\), \(a,b>0\), and \(\beta>0\) is irrational.
There is no sequence tending to zero with
\[
 \begin{gathered}
 c\,d_*^\beta\le |N|\le C\,d_*^\beta,\qquad
 vN_v/N\to0,\\
 jN_j/N-\beta a j^2/d_*^2\to0 ,
 \end{gathered} \tag{20}
\]
for fixed \(0<c<C\).

**Proof.** Let the isolated root have multiplicity \(p\).
Then \(|v|^p=O(d_*^\beta+d_*)\) since the analytic difference
\(N(v,j,K)-N(v,0,0)\) is \(O(d_*)\). Consequently we may replace
\(N\) by a Taylor polynomial \(P\) of sufficiently high degree.
The remainder and each of its three Euler derivatives
\(v\partial_v,j\partial_j,K\partial_K\) are
\(o(d_*^\beta)\) on the sequence. In particular (20) still holds,
with possibly adjusted positive constants.

Pass to limits
\[
 a j^2/d_*^2\to\lambda\in[0,1],\qquad KP_K/P\to\tau
\]
allowing either infinity for \(\tau\). For **any** two positive
rationals \(d_-<\beta<d_+\) there is a real analytic arc with
the same limits of these quantities, \(vP_v/P\to0\),
\(jP_j/P\to\beta\lambda\), and
\[
                d_*^{d_+}\le |P|\le d_*^{d_-}.
\]
This is the real semialgebraic curve selection lemma applied to
the graph of the four ratios with \(K>0,\ d_*>0\), also using
the equation defining \(d_*\) and these last inequalities.
For an infinite limit take the reciprocal of that ratio and
retain its sign. All limits are imposed by selecting an arc to
the corresponding point in the closure of the graph. Every
set here is semialgebraic since the two exponents are rational,
and the original sequence witnesses the closure condition.
Only the usual power-series form of curve selection is used.
Equivalently, select a semialgebraic arc and use a common integer
power substitution for its convergent Puiseux expansions.

Parameterize by a positive parameter tending to zero. Divide
orders of all functions on the arc by the positive order of
\(d_*\), so \(\operatorname{ord}d_*=1\), and denote by
\(d=\operatorname{ord}P\) its rational order in \([d_-,d_+]\).
Taking logarithmic derivatives of \(P\) by the chain rule, each
nonzero coordinate contributes its order times the corresponding
limiting ratio. A coordinate identically zero contributes zero.
This follows by multiplying the ordinary logarithmic derivatives
by the arc parameter and passing to the limit. In particular
\(\tau\) is finite since \(\operatorname{ord}K\ge2\) and all other
terms have finite limits. Hence
\[
 d=\beta\lambda\,\operatorname{ord}j+\tau\operatorname{ord}K ,
\]
where the first term is zero if \(j\equiv0\). Whenever
\(\lambda>0\), \(\operatorname{ord}j=1\). If \(\lambda<1\), also
\(\operatorname{ord}K=2\), so \(d=\beta\lambda+2\tau\) is independent
of the rational bounds. Those bounds can approach \(\beta\)
arbitrarily closely, forcing \(d=\beta\), impossible. If
\(\lambda=1\), then \(d=\beta+\tau\operatorname{ord}K\). Since
\(\operatorname{ord}K\ge2\), arbitrarily close bounds force
\(\tau=0\), again impossible. This proves the test.

### Regularity of the projection

At the limiting intersection in the section \(s=s_0\), the right
hypersurface has defining differential nonzero on the three
coordinates \((z,j,h)\), since \(K\) is a submersion on it.
If one of its \(z,j\) partials is nonzero, substitution of the
left graph (19) preserves a nonzero partial for all nearby positive
matches. Otherwise write the right hypersurface as
\[
                        h=N(z-z_0,j,K)
\]
with \(z_0\) the reference value. The root in \(z-z_0\) at \(j=K=0\)
is isolated by section 1. If the two derivatives at fixed \(K\)
of the scalar residual both vanished along a sequence of matches,
(19) would imply (20) with \(v=z-z_0\),
\(a=c_j(z_0)^{-2},\ b=\omega^{-2}\). Freezing the positive
coefficient of \(j^2\) at its limiting value does not change
these estimates. Both possible values of \(\beta\) in (13) are
irrational, so the test excludes this. Thus the matched set is
a smooth surface and projection onto \(K\) is a submersion there.

The argument was for a sequence tending to a chosen end limit.
By contradiction and the subsequence results in the component
analysis, there is therefore a uniform \(\delta_0>0\) at fixed
order such that **every** profile with smaller normalized inward
slope below \(\delta_0\) has this local regularity. Decrease
\(\delta_0\) if necessary so only one end can have such a small
slope, and no order-\(n\) affine resonance is present there.

## 6. Gluing the finite descriptions

Write \(k_{\min}\) for the smaller of the two inward slopes in
the fixed interval normalization. In the region \(k_{\min}<\delta_0\)
this is smooth because the slopes differ. Choose a regular value
\(0<\delta<\delta_0\) of \(k_{\min}\) on this surface by Sard's
theorem. The boundary \(k_{\min}=\delta\) lies in a comparable-slope
strip since both normalized slopes are bounded above. It is
definable by the jet argument of the component analysis. The
critical values of \(K\) on this smooth boundary form a finite
set. Indeed the boundary and the projection are definable, hence
so is the critical set, using the tangent spaces in the jet
embedding. Its image has measure zero by Sard's theorem and is
therefore finite by o-minimality. One may reduce to the two
possible choices of the smaller slope separately. Take \(K_0>0\)
below all strictly positive critical values there.

On \(0<K<K_0,\ k_{\min}\le\delta\) the projection is a proper
submersion, including on its boundary, by the preceding regularity
and [compactness away from zero](COMPACTNESS.md). It is a product
over this interval. Indeed locally choose smooth vector fields
lifting \(\partial_K\), tangent to the boundary there, and combine
by a partition of unity. The flow between any two parameter values
exists by properness on the intervening compact strip. Each fiber
is a compact one-dimensional manifold with boundary, possibly
empty, and has finitely many components.

On \(k_{\min}\ge\delta\) use the [comparable-slope theorem](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
and definable triviality, including the boundary as a distinguished
subset. After decreasing \(K_0\) this is likewise a product.
The common boundary has finite fibers by its transversality.
The two product identifications there differ by a continuous
permutation of a finite set, constant on the interval. Matching
them at one parameter value therefore glues the products over
the entire interval. The same construction works with affine
points removed or with a specified sign, using definable
triviality compatible with the relevant subsets on the central
region. For the reflection quotient the two small-slope regions
are exchanged and one can retain just the region where the
first slope is smaller. The boundary identification is then
with its image in the definable central quotient.

Finally the [positive-strip theorem](BRANCH_TOPOLOGY.md#finitely-many-changes-away-from-zero)
gives finitely many pieces on \(K\ge K_0\). Together with the
small-\(K\) product, this proves the finiteness assertions.
