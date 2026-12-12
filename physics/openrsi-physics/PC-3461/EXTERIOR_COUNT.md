# Exactly one simple exterior at every order

An exterior is the one-sided limiting problem of
[ADS_COMPONENTS, §10](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end).
In inward volume coordinate \(x\) the left end is degenerate, of type
\(A_+\), and the right end \(x=T\) is simple, with \(G,P\) vanishing
linearly there and \(L=P/G\) having a positive limit. In the open
interval \(G,L,Q>0,\ J=0\). We work in the singular limit of
regular positive-\(K\) horizons.

**Theorem.** For every integer \(k\ge0\) there is exactly one
exterior up to positive rescaling with \(k\) interior zeros of
\(W=G_{xxx}/G\). Each root is transverse to the analytic matching
condition. With the left end first and initial negative-amplitude
magnitude fixed, increasing the positive amplitude encounters the
orders \(0,1,2,\ldots\) in sequence. If \(L(x)/x\to\sqrt2\) at
the left end and \(\beta_k=|Q_x(T)|\) denotes the right slope, then
\[
                              \beta_{k+1}>2\beta_k .
\]

This strengthens the finiteness and parity results in
[ADS_COMPONENTS](ADS_COMPONENTS.md) and [ADS_ARCS](ADS_ARCS.md)
and removes the large-order qualification on uniqueness in
[TAIL_EXTERIORS](TAIL_EXTERIORS.md). It is a computer-assisted proof.
It uses the unique connection from [TAIL_CONNECTION](TAIL_CONNECTION.md)
and a separate rational enclosure in [verify_exterior_count.py](verify_exterior_count.py).
The order argument below does not use existence of the exteriors from
positive-\(K\) continuation. In particular the enumeration does not
assume a complete picture of those branches.

## 1. Polynomial shooting coordinates

Write \(F=\log G,\ \ell=\log L,\ R=Q_x\). The equations are
\[
 R_x=6G-2,\qquad (QF_x)_x=2G-2+L,\qquad
 (Q\ell_x)_x=2-2L,\qquad Q(2F_x+\ell_x)=2(R-x)/3.
\]
The last identity follows by integration at zero. Use \(dy/dx=x/Q\),
a dot for \(d/dy\), and
\[
 b=Q/x^2,\quad a=R/x,\quad v=a-3b+\tfrac12,\qquad
 c=Q\ell_x/x,\quad z=b(L-1),\quad
 u=(a-1)/3-c/2.
\]
Then \(\dot x=bx,\ \dot G=uG,\ \dot\ell=c\) and
\[
 \begin{split}
 \dot b&=b(b-\tfrac12+v),\\
 \dot v&=-v+\tfrac23v^2-\tfrac12cv-\tfrac14c^2+\tfrac14c
                       -\tfrac32bc-z,\\
 \dot c&=-2z-bc,\\
 \dot z&=z(b-\tfrac12+v+c)+bc. \tag{1}
 \end{split}
\]
Indeed \(\dot a=b(6G-2-a)\), and the energy equation
[(1) of ADS_COMPONENTS](ADS_COMPONENTS.md#1-the-interior-and-simple-ends)
eliminates \(G\) by
\[
                  6bG=6b^2+4bv+\dot v .                         \tag{2}
\]
Conversely define \(G\) by (2) and \(L=1+z/b\). Differentiating
gives the multiplicative equations above, and substitution recovers
the original system. Thus positivity continues on each finite
interval of (1) on which the trajectory exists.

The two equilibria of interest are \(A=(2,-3/2,2,-2)\) and
\(E=(1/2,0,0,0)\). Write \(\nu=(\sqrt5-1)/2\). After time
translation the unstable surface from \(A\) is parametrized, for
the family in question, by
\[
 (b,v,c,z)=A+\tfrac18 e^{2\nu y}(-1,1-\nu,0,1)
            +\mu e^{2y}(1,0,-2,3)+O(e^{4\nu y}),\qquad \mu>0.     \tag{3}
\]
To check exhaustiveness, normalize \(x/e^{2y}\to1\) by rescaling.
In [the two-amplitude expansion](ADS_COMPONENTS.md#two-analytic-amplitudes)
the coefficient of \(x^\nu\) in \(G-1\) is negative and the
coefficient of \(x\) in \(L\) is positive. In our coordinates
the first makes the \(b\)-coefficient negative and the second is
\(2\mu\). The two eigenvectors in (3) give precisely these signs.
The eigenvalues of the linearization are \(2\nu,2,-2,-2-2\nu\).
The power series in §6 or the unstable-surface argument of the
cited construction gives the whole germ and uniqueness. Thus
\(\mu\) is a positive constant multiple of the scale-free parameter
there. One can use (3) for arbitrarily large \(\mu\) by starting
sufficiently far to the left.

Let \(\mu_*\) denote the unique \(A\)-to-\(E\) connection parameter.
Every matching parameter satisfies \(\mu<\mu_*\). Here are details
to avoid any assumption that the whole unstable surface is bounded.
On continuing the positive \(x\)-system, consider the two events
\[
     G>1\ \text{with }(3F+\ell)_x>0,\qquad (3F+\ell)_x<0.
\]
They are open in the parameter and mutually exclusive. Indeed the
latter derivative is nonincreasing by the energy identity
\((3F+\ell)_{xx}=-((3F+\ell)_x^2+3(F+\ell)_x^2)/4\).
When it vanishes the energy forces \(6G+L\le4\).
An upward crossing of \(G=1\) cannot turn back by the \(F\)
equation. Initially \(G<1\) and \((3F+\ell)_x>0\).

If neither event occurs the interval of positive \(Q\) extends
to infinite \(x\). Otherwise \(R\) is bounded with a finite limit.
The energy bounds \(QF_x,Q\ell_x\) when \(R,Q\) are bounded,
so failure to continue at a finite positive \(T\) requires
\(Q\to0\) and \(R(T)\le0\). But then \(Q(2F_x+\ell_x)\) is
bounded above by a strictly negative constant. Hence \(QF_x\)
is bounded below by a positive constant, forcing \(G\) to diverge
since \(Q=O(T-x)\). For infinite \(x\), \(Q\le2x^2\) gives
infinite length in \(ds=dx/\sqrt Q\). On the full line
\(r=R/\sqrt Q\) obeys \(r_s\le4-r^2/2\), so \(|r|\le2\sqrt2\).
The remaining state is bounded by the energy. The
[full-line classification](TAIL_ZERO.md#1-complete-limiting-trajectories)
therefore gives exactly the connection. For large \(\mu\),
translate to make the second amplitude fixed and small. The
first amplitude tends to zero, and the pure second mode has
\(G>1\) near the left end. Hence by connectedness all
\(\mu>\mu_*\) give the first event. Matching forces the second.

## 2. The terminal test and its orientation

We describe a small region in which singular shots can also be
continued to infinite \(y\). Use moduli for real or complex data.
At the cut, bound \(|b|,|v|,|c|,|z|\) by \(b_0,v_0,c_0,z_0\)
respectively, and suppose
\[
 b_0,z_0\le1/4000,\qquad v_0\le1/12,\qquad
 C=(c_0+10z_0)/(1-28b_0)<0.18.
\]
Then \(c\) tends to a holomorphic limit \(\sigma\) in holomorphic
families, and
\[
      \sup |c|\le C,\qquad |\sigma-c_{\rm cut}|\le 10z_0+28b_0 C.       \tag{4}
\]
In fact bootstrap \(|v|<0.09,\ |z|<0.001,\ |c|<0.18\).
The modulus of \(b\) decays at rate at least \(0.4\), and that of
\(z\) at rate at least \(0.22\) with forcing \(|bc|\). Thus
\(\int |z|\le(z_0+2.5b_0\sup |c|)/0.22\) and the pointwise
bound for \(z\) improves immediately. Integrating the \(c\)
equation gives (4), including the same bound at intermediate
times. The \(v\) equation points strictly inward by the triangle
inequality on all terms except \(-v\). These estimates also give
uniform exponential convergence of \(c\). The limit of \(v\) is
the unique small root \(v_\infty\) of
\[
       v_\infty=\tfrac23v_\infty^2-\tfrac12\sigma v_\infty+
                           \sigma(1-\sigma)/4
\]
by strict contraction on \(|v|\le0.09\), with exponentially
decaying perturbations.

For real shots \(x\to T<\infty\) and \(Q_x\to-T(1/2-v_\infty)<0\).
If \(\sigma\ne0\), the warp factor has exponent
\[
 G\sim g_*(T-x)^\alpha,\qquad
 \alpha=1+\frac{2v_\infty/3+\sigma/2}{1/2-v_\infty}\in(0,2).
\]
Here \(g_*>0\), \(\alpha-1\) has the sign of \(\sigma\), and
\(W\) has that same sign near the right end. Indeed the logarithmic
rates converge exponentially, as do their derivatives by (1).
Equivalently, apply \(d/dx=(bx)^{-1}d/dy\) three times and use
\((T-x)/(bx)\to1/(1/2-v_\infty)\). The leading coefficient of
\((T-x)^3W\) is \(-\alpha(\alpha-1)(\alpha-2)\).

If \(\sigma=0\), then \(v_\infty=0\), \(G/b\) and \(L\) have
finite strictly positive limits by integrability of \(c,v\).
This is exactly a match. For the analytic endpoint assertion,
use \(b\) as independent variable at the cut end, put \(H=G/b\),
\(t=b-1/2+v\), and write
\[
 \frac{dc}{db}=-\frac{2(e^\ell-1)+c}{t},\quad
 \frac{dv}{db}=\frac{6b(H-1)-4v}{t},\quad
 \frac{d\ell}{db}=\frac{c}{bt},\quad
 \frac{d\log H}{db}=-\frac{2v/3+c/2}{bt},\quad
 \frac{dx}{db}=\frac{x}{t}.
\]
The first two give \(c=O(b), v=O(b^2)\). In the integral equations
write \(c=bC_1,\ v=bV_1\) and obtain \(C_1,V_1\) by averaging the
first two right sides along \([0,b]\). For fixed bounded \(C_1,V_1\)
integrate the last three with prescribed limits at zero. Their
sup-norm Lipschitz constant in \(C_1,V_1\) is \(O(\epsilon)\)
on \(|b|\le\epsilon\), and the two averages then have the same
bound. This contracts on a closed ball about the limiting values,
both for continuous real functions and for bounded holomorphic
ones. Uniqueness gives analyticity. Since \(dx/db\to-2T\),
\(G,P\) vanish simply and analytically at the simple right axis.

Put \(d_T=L(T)-1\). It cannot vanish since the constant
\((\ell,c)=(0,0)\) would solve the same end problem, precluding (3).
The sign of \(z\) anywhere in the terminal region at a match is
the sign of \(d_T\). Indeed applying the integral estimate after
any later cut to \(c(y)=-\int_y^\infty\dot c\) gives
\(\sup|c|\le10|z_{\rm cut}|+28|b_{\rm cut}|\sup|c|\) on the
remaining tail. Thus a zero of \(z\) forces \(c=z=0\) there.
Finally
\[
  (bx)^2G_{xx}/G=(c^2+2c+4z)/6,\qquad
  G_{xx}(T)=2H(0)d_T/T^2 .
\]
The second formula uses \(c/b\to4d_T\). The identity
\((Q^3 W)_x=-10Q^2G_{xx}\) gives
\(W(T)=10G_{xx}(T)/(3|Q_x(T)|)\). Its sign is that of \(d_T\).

The scalar function \(\sigma\) is an analytic matching equation
at each of these zeros. A nonzero derivative is sufficient for
transversality also in the opposite-end formulation. In fact
the same terminal-limit function on interior states vanishes
on all nearby right germs with \(Q_x(T)=-T/2\), \(G(T)=0\),
\(G_x(T)<0\) and \(L(T)>0\). Their cut is reached by finite
analytic flow. A variation tangent to that image necessarily annihilates
the terminal limit. The matching variation with nonzero
\(\sigma'\) cannot be tangent. This applies at a moving cut
as well, since the limit is constant along flow.

## 3. The finite certificate and the saddle passage

Let \(D=2^{224}\). All integers below are literal inputs of the
certificate. Define
\[
 \begin{split}
  \mu_0 &= \lfloor27D/10000\rfloor/D,\\
  \bar\mu &=145182266094931480450125395599677187166394803083571990267724654133/D,\\
      w_* &=\lfloor D/10^{31}\rfloor/D,\qquad \mu_\pm =\bar\mu\pm w_*,
        \qquad I_*=[\bar\mu-16w_*,\bar\mu+16w_*].
 \end{split}
\]
The rational calculation in §6 gives three statements.

1. On \(0<\mu\le\mu_0\) each shot reaches \(12b+v<0\).
   This precludes matching. In fact \(a+9b<-1/2\) there, and
   while \(G\le1\) its derivative is at most \(b(4+8a-18b)<0\)
   in this region. A match would have \(G\le1\) by the maximum
   test, and \(a+9b\to-1/2\). At \(\mu_0\) the shot continues to
   the terminal region, has \(\sigma<0\) and has no \(W\)-zeros.
2. On \([\mu_0,\mu_-]\) each shot reaches the terminal region.
   At every zero of the limiting function,
   \[
                          d_T\,\sigma'(\mu)<0.                      \tag{5}
   \]
3. On the wider bracket \(I_*\) all shots are enclosed at \(y=112\)
   with the following estimates. Use \(\delta\) for the derivative
   with respect to \((\mu-\bar\mu)/(\mu_+-\bar\mu)\).
   \[
   \begin{gathered}
    |b-1/2|<5.2\cdot10^{-5},\quad 3\cdot10^{-6}<\delta b<3.2\cdot10^{-6},
    \quad |b(\bar\mu)-1/2|<10^{-7},\\
    |v|,|z|<2\cdot10^{-13},\qquad
       9\cdot10^{-13}<c<10^{-12},\qquad
       |\delta v|,|\delta c|,|\delta z|<4\cdot10^{-18}.               \tag{6}
   \end{gathered}
   \]

For the passage through the \(E\) region set \(D_1=(\ell,c)\)
and use the norm
\[
           \rho=\|D_1\|_*=(\ell^2+\ell c/2+c^2)^{1/2}.
\]
This is positive since \(\ell=c=0\) would force \(L=1\) back to
the other end. The ordinary Euclidean norm is at most
\(2/\sqrt3\) times this one. Write \(\beta=\delta b\).
While \(0.49\le b\le0.51\) after (6), we have
\[
 \begin{gathered}
  \rho<1.5\cdot10^{-12},\qquad
  -0.28\le\dot\rho/\rho\le-0.22,\qquad |v|\le5\rho,\\
  \beta>0,\qquad \dot\beta/\beta\ge0.47,\qquad
  \|\delta D_1\|_*\le15\rho\beta,\qquad |\delta v|\le50\rho\beta .    \tag{7}
 \end{gathered}
\]
For verification, the relevant subsystem is
\[
 \dot D_1=(c,-b(2(e^\ell-1)+c))=f,\qquad
 \dot v=-v+\tfrac23v^2-\tfrac12cv-\tfrac14c^2+
                 (\tfrac14-\tfrac32b)c-b(e^\ell-1)=g .
\]
At \(b=1/2\) the linear \(D_1\) block gives exactly the rate
\(-1/4\) in the displayed norm. Varying \(b\) perturbs the second
row by at most \(0.01\sqrt{5}\,2/\sqrt3<0.026\) in operator norm.
The exponential remainder and its first derivative add less than
\(0.001\) to the rate bounds in the asserted region. The upper
derivative of \(|v|\) is at most \(-|v|+1.3\rho\).
The initial inequalities follow from (6) by
\(\ell=\log(1+z/b)\) and \(\delta\ell=(\delta z-z\beta/b)/(b+z)\),
with \(\rho>7\cdot10^{-13}\) initially. Furthermore
\[
 \begin{split}
 \dot\beta&=(2b-1/2+v)\beta+b\delta v,\\
 (\|\delta D_1\|_*)^{\displaystyle\cdot}
      &\le-0.22\|\delta D_1\|_*+2.7\rho\beta,\\
 (|\delta v|)^{\displaystyle\cdot}
      &\le-0.99|\delta v|+1.3\|\delta D_1\|_*+3\rho\beta .
 \end{split}
\]
Since \(\rho\beta\) grows at rate at least \(0.19\), these give
strict inward inequalities at the cone boundaries, proving (7).

Exit on either side is transverse. At \(\mu_\pm\)
\(|b-1/2|>2\cdot10^{-6}\) with opposite signs, enough to force
exit on the corresponding sides by \(\dot b=b(b-1/2+v)\).
The two open exit sets cannot cover the interval. Any never-exiting
shot tends to \(E\), since \(v\to0\) forces \(b\to1/2\) for a
trajectory remaining in the strip. It therefore gives the unique
connection. In particular
\(\mu_-<\mu_*<\mu_+\), and the entire interval
\([\bar\mu-16w_*,\mu_*)\) exits at \(b=0.49\). The exit time tends to
infinity at its upper end.

At such an exit let \(\epsilon=\rho_{\rm exit}\).
The derivative at **fixed \(b\)**, multiplied by
\(-\dot b/\beta>0\) evaluated at this exit, gives initial
tangent data
\[
         (u_1,w)=f-\dot b\,\delta D_1/\beta,\qquad
         k_1=g-\dot b\,\delta v/\beta .
\]
The factor is held constant along the resulting variational solution.
With \(\Omega=\ell w-cu_1\), (7) gives
\[
       |(u_1,w)|_2\le2\epsilon,\qquad |k_1|\le7\epsilon,\qquad
                     \Omega\le-0.8\epsilon^2.                      \tag{8}
\]
Indeed \(|\dot b|<0.00491\) and the Euclidean error from \(f\)
is below \(0.086\epsilon\). The determinant with \(f\) equals
\(-c^2-b\ell c-2b\ell(e^\ell-1)\), which is below
\(-0.96\epsilon^2\). The \(k_1\) estimate follows from the formula
for \(g\).

## 4. Uniform transport to the right end

This step gives a single estimate for all the remaining orders.
Take a new independent variable \(\xi\), zero at exit, such that
\[
 b=\frac{1/2}{1+e^{\xi/2}/49},\quad h=1/2-b,\quad
 \frac{dy}{d\xi}=\tau=(1-v/h)^{-1}.
\]
Then \(b'=-bh,\ D_1'=\tau f,\ v'=\tau g\), where primes now
denote \(\xi\)-derivatives. Differentiating at fixed \(\xi\),
\[
 \begin{split}
 u_1'&=\tau w+\tau^2k_1c/h,\\
 w'&=-\tau b(2e^\ell u_1+w)-\tau^2 k_1 b(2(e^\ell-1)+c)/h,\\
 k_1'&=\tau(g_\ell u_1+g_c w+g_v k_1)+\tau^2k_1g/h .
 \end{split}
\]
Here \(g_\ell,g_c,g_v\) are partial derivatives at fixed \(b\).
We first prove the global bounds
\[
 \begin{array}{lll}
  E_0=(2b\ell^2+c^2)^{1/2}\le2\epsilon,&
       |\ell|\le3(1+\xi)\epsilon,& |v|\le15\epsilon,\\
  E_1=(2bu_1^2+w^2)^{1/2}\le4\epsilon,&
       |u_1|\le5(1+\xi)\epsilon,& |k_1|\le35\epsilon .
 \end{array}                                                     \tag{9}
\]
Bootstrap these bounds. Then \(h\ge0.01,\ 0.999<\tau<1.001\)
and \(\tau^2/h<102\). For integral estimates put
\(t=1+\xi,\ J_j=\int_0^\infty bt^j e^{0.01\xi}\,d\xi\).
Using \(b\le24.5e^{-\xi/2}\) gives \(J_2<700,\ J_3<4200\)
and \(\int_0^\infty\sqrt{2b}\,d\xi\le28\).
Also \(\int_0^\infty b\,d\xi=\log50\).

We have
\[
 E_0'\le 2\tau b|e^\ell-1-\ell|
        \le10 b t^2 e^{0.01\xi}\epsilon^2
\]
by cancellation of the linear mixed term and \(b'<0\).
Thus \(E_0(0)\le(2/\sqrt3)\epsilon\) improves to a strict bound
below \(2\epsilon\) throughout. Also
\(b|e^\ell-1|\le\sqrt{2b}\epsilon e^{0.01\xi}\le7\epsilon\)
and \(b e^\ell|u_1|\le14\epsilon\).
Consequently \(g\) points strictly inward at \(|v|=15\epsilon\)
and \(|g|\le24\epsilon\). The equation for \(k_1\) points inward
at \(35\epsilon\), since \(g_v\le-0.99,\ |g_c|\le0.51\),
and \(102|g|<10^{-6}\). Similarly the energy estimate
for the varied system is
\[
 E_1'\le2\tau b|e^\ell-1|\,|u_1|+
        102|k_1|(\sqrt{2b}|c|+b(2|e^\ell-1|+|c|)).
\]
The integral of the right side is bounded by
\((31J_2+102\cdot35(56+8J_2))\epsilon^2
<2.1\cdot10^7\epsilon^2\).
This improves the energy bound from (8). Integrating the
equations for \(\ell,u_1\) gives both strict linear-growth
bounds in (9). These arguments, with upper derivatives at
vanishing norms, prove (9) by continuation.

In particular \(z=b(e^\ell-1)\to0\) and all these shots reach
the terminal region of §2. At a match \(c\to0\), and
\[
 |c'|\le9bt e^{0.01\xi}\epsilon,\qquad
 \int c^2\,d\xi\le2\epsilon\int\xi |c'|\,d\xi\le18J_2\epsilon^2.
\]
The determinant satisfies the exact identity
\[
 \Omega'+\tau b\Omega
 =-2\tau b(\ell e^\ell-e^\ell+1)u_1+
             \frac{\tau^2k_1}{h}\det(D_1,f).                      \tag{10}
\]
In particular \(|\det(D_1,f)|\le24bt^2 e^{0.01\xi}\epsilon^2+c^2\).
The integrating factor is bounded by \(50^{1.001}<60\), so the
absolute integrated error in (10) after multiplication by that
factor is at most
\[
 60(46J_3+102\cdot35\cdot42J_2)\epsilon^3
 <0.011\epsilon^2.
\]
This is strictly smaller than the margin in (8).

At a match \(\Omega(\infty)=\log L(T)\,w(\infty)\):
\(c\) decays exponentially and \(u_1=O(1+\xi)\).
The limit \(w(\infty)\) is the derivative of \(\sigma\) with
the positive multiplier of §3. Indeed (9) bounds \(w'\) by
an integrable function uniformly on a parameter neighborhood
of each exit, where the multiplier is bounded away from zero.
Thus (10) proves (5) on the whole remaining interval. This
estimate controls arbitrarily small \(\epsilon>0\) without
subdivision near the connection.

## 5. Enumeration by crossings

Each shot on \([\mu_0,\mu_*)\) has finitely many zeros of \(W\).
They are simple by the linear mode equation and uniqueness, since
the \(x^\nu\) term excludes \(W\equiv0\). At the left, \(W<0\)
uniformly near any parameter by (3). At the right its sign was
computed in §2. Near a matching parameter, a sufficiently late
common tail has \(G<1/8\), by the negative logarithmic rate of
\(G\) in the terminal region and continuous dependence at a
late cut. The mode equation
\[
             (Q^4W_x)_x=(6-28G)Q^3 W
\]
precludes two zeros on that tail by integration by parts.
The same argument applies near any nonmatching parameter and
gives local constancy of the count there.

At a match with \(k\) interior zeros, all \(k\) persist up
to the fixed late cut with terminal sign \(\operatorname{sgn}d_T\).
On the lower-parameter side (5) gives
\(\operatorname{sgn}\sigma=\operatorname{sgn}d_T\).
On the upper side it gives the opposite sign. Thus there is
no extra zero just below the match and exactly one just above.
There are finitely many matches on each compact subinterval
away from \(\mu_*\), since the test is continuous and all zeros
are simple. The count starts at zero by §6. It is unbounded
as \(\mu\uparrow\mu_*\): the connection tends to \(E\), where
the potential of
[the Liouville mode](TAIL_ZERO.md#1-complete-limiting-trajectories)
tends to \(15/8>0\), and convergence on each compact piece
transfers arbitrarily many zeros by Sturm comparison.
Consequently the matching counts are exactly \(0,1,2,\ldots\),
once each. This proves the enumeration and simplicity claims.

## 6. Reproducing the finite part

Use Python 3.9 or later with assertions enabled. The first two
commands require only the standard library. The third is an
independent algebra check using SymPy.

~~~sh
python3 -B verify_tail_connection.py
python3 -B verify_exterior_count.py --jobs 12
python3 -B verify_exterior_identities.py
~~~

The new integer certificate has 111 initial parameter intervals,
bisected as needed. The accepted intervals consist of 157 low
exclusions, 1,691 terminal exclusions and 82 satisfying the
orientation test. An oriented interval need not contain a zero.
The maximum bisection depth was 13. These counts describe the
subdivision, and are not inputs to the proof.

### Incoming coefficients

All enclosures use integer multiples of \(1/D\), with floor and
ceiling division. The class `Ball` stores the midpoint
and radius. For (1) at \(A\) the linearization and eigenvectors
are explicit with
\[
 M=\begin{pmatrix}
 2&2&0&0\\-3&-4&-3&-1\\-2&0&-2&-2\\0&-2&0&2
 \end{pmatrix}.
\]
Write \(\mathcal B\) for the homogeneous bilinear part of (1)
in the order displayed in the program, with
\(\|\mathcal B\|_\infty\le4\). Use the weighted variables
\(r=e^{2\nu y},\ s=64\mu e^{2y}\) in the incoming series for
the deviation from \(A\). The linear coefficients are the vectors
of (3) times \(1/8,1/64\) respectively. At each higher bidegree,
solve
\[
       ((2i\nu+2j)I-M)C_{ij}=[\mathcal B(C,C)]_{ij}.
\]
In the linear system, adding the first and fourth rows gives the
sum of the first and fourth unknowns. Row three then gives the
third, leaving two linear equations. This is the elimination
implemented in `prepare`. No denominator is zero since
\(4\nu>2\).

Use the sum of max-norm coefficient bounds on the closed unit
bidisk. Let \(m_k\) denote the calculated degree masses through
49, \(m=\sum m_k\), and
\(r_0=\sum_{i+j>49}m_i m_j\) using just these calculated masses.
From degree 50 on, the inverse has norm at most \(1/49\), by
\(100\nu>60,\ \|M\|_\infty\le11\). The two strict checks
\[
  4(r_0+2mT_0+T_0^2)<49T_0,\qquad 8(m+T_0)<49,
       \qquad T_0=\lceil D/10^{47}\rceil/D
\]
give existence and uniqueness of the remaining tail in the
ball of radius \(T_0\) by contraction. At \(y=0\) the finite
series is evaluated in \(64\mu\) with its first derivative.
The affine model for \(\mu=m_0+w_0\zeta,\ |\zeta|\le2\)
includes the Taylor error bounded by \((128w_0)^2\) times
the sum of the absolute \(j\)-coefficients weighted by
\(j(j-1)/2\), plus \(T_0\) and the arithmetic radii. This
uses only \(|64\mu|\le1\), checked at initialization.

### Enclosing each flow step

Use a normalized step \(0\le\theta\le1\) of \(y\)-length \(1/S\).
For initial affine data \(a+d\zeta\), form vector polynomials
\(A(\theta),B(\theta)\) of degree \(m\) for the central shot and
linear sensitivity. With \({\cal F}\) denoting (1), the coefficient
recurrences before rounding are
\[
 A_{j+1}=\frac{[\mathcal F(A)]_j}{S(j+1)},\qquad
 B_{j+1}=\frac{[D\mathcal F(A)B]_j}{S(j+1)}.
\]
Let \(a_i,b_i\) be the max norms of these polynomial coefficients.
The defect in the constant and linear terms on \(|\zeta|\le2\)
has max norm at most
\[
   \frac{3m(m+1)}{2D}
   +\frac{3(a_m+2b_m)+4\sum_{i+j\ge m}(a_i+4b_i)a_j}{S}.       \tag{11}
\]
Indeed derivatives amplify the floor errors by \(j+1\).
For the omitted terms use the max-norm bounds 3 on the linear
part at the origin and 4 on the bilinear map. The quadratic
term in \(\zeta\) is dealt with in the error equation.

The implementation uses three constant rational bases \(T\)
for **errors**. They are the identity, the matrix of rows
\[
     (1,0,0,1),\quad(-27,-18,17,20),\quad(1,0,2,1),\quad
                         (27,18,43,20)
\]
near \(A\), and
\[
      (6,2,-1,0),\quad(0,1,0,1),\quad(0,0,4,0),\quad(0,0,1,8)
\]
near \(E\). In the last basis use one Euclidean bound for the
last two errors. Basis choice only affects efficiency. Changes
use absolute matrices through the original coordinates.
For \(Z=T(\text{solution}-A-\zeta B)\), use
\[
 Z'=M(A)Z+
       \frac1{2S}D^2(T{\cal F}T^{-1})[Z+\zeta TB,Z+\zeta TB]
                   +\text{transformed defect},
 \quad M(A)=T D{\cal F}(A)T^{-1}/S ,
\]
where \(T{\cal F}T^{-1}\) denotes composition.
The quadratic tensor is constant. Its entries come from the
affine Jacobian computed exactly by rational substitution.
Enclose \(TA\) by giving each positive-degree power of \(\theta\)
the interval \([0,1]\), and use \(2\sum_i|TB_i|\) componentwise
for the size of \(\zeta TB\). For each row take the upper
endpoint of the diagonal as rate \(\lambda\) and absolute
bounds on all off-diagonals. For the paired block use
\[
  \max(M_{33},M_{44})+\tfrac12|M_{34}+M_{43}|
\]
with indices starting at one and interval upper bounds. This
bounds the largest eigenvalue of the Hermitian part, including
for complex errors. Omit these internal off-diagonals from the
forcing and combine the two row forcings by a Euclidean bound.

For a proposed step supremum \(s_i\), form forcing bounds \(f_i\)
by these off-diagonal terms applied to \(s\), the absolute
quadratic tensor applied to the preceding size bound plus \(s\),
and (11) transformed by absolute row sums. Given the incoming
error \(e_i\), the endpoint is bounded by
\[
         e^{\lambda_i} e_i+\frac{e^{\lambda_i}-1}{\lambda_i}f_i ,
\]
with the continuous convention at zero. The scalar comparison
on the step is bounded by the larger of its two endpoint
values. The program requires that both be **strictly** below
\(s_i\), so continuation validates the proposed enclosure.
It uses \(|\lambda_i|\le1\), the fourth Taylor polynomial plus
\(|\lambda_i|^5/60\) as an upper bound on the exponential, and
\(1+\lambda_i/2+\lambda_i^2/4\) for the second factor. Both
follow by absolute summation of the remaining series. Failure
of the comparison requires subdivision or aborts the check.

### Parameter and order tests

A computed real parameter interval is covered by \(-1\le\zeta\le1\).
On the complex disk \(|\zeta|\le2\) the error is holomorphic
in the interior by analytic dependence and the uniform flow
bounds. Hence at each real parameter the derivative error is
bounded by the same radius by Cauchy's estimate. This applies
to (6) and, after adding the bound (4), to \(\sigma\).
For the latter test write
\(\sigma=a_c+d_c\zeta+\mathrm{error}\), with error bound \(r\),
and let \(a_z,d_z,e_z\) be the corresponding cut coefficients
and error for \(z\). Either
\[
      |a_c|>|d_c|+r
\]
excludes matching, or the certificate verifies
\[
           |d_c|>r,\quad |a_z|>|d_z|+e_z,\quad d_c a_z<0.
\]
These imply (5) at any zero inside the real interval by the
terminal sign lemma and \(w_0>0\).

The initial intervals cover \([0,\mu_0]\) by equal subdivision
up to grid rounding, then \([\mu_0,\mu_-]\) by successive
doublings of distance from \(\bar\mu\), clipping the final
interval. Coverage is checked with integers. For the narrowest
intervals, a common initial segment is enclosed only once.
When changing centers from \(m_0\) to \(m_1\) and radii from
\(w_0\) to \(w_1\), the program checks
\(|m_1-m_0|+2w_1\le2w_0\), restricts the affine expression and
adds rounding radii. This preserves the same uniform error
on the new complex disk.

Finally consider the zero-count reference \(\mu=\mu_0\).
On \(y\le0\) the incoming coefficient bounds give
\(b\ge1.862,\ v\ge-1.504\). Hence
\(a^2/b\ge(3b-2.004)^2/b>48/7\). Also \(G\le1\), since the
terminal test gives \(G\to0\) and the log equation excludes a
maximum at or above one. Thus the Liouville potential
\(35G/2-5/2-35a^2/(16b)\) is negative there, giving at most
one zero. The signs at both ends of this half-line are negative.
On \(0\le y\le20\) the program checks negativity on **every
whole step** with the polynomial
\[
 -36(bx)^3W=b(30c^2+24c+48z)+v(10c^2+20c+16z)
                  +3c^3+3c^2+12cz-6c+24z
\]
evaluated over the trial-polynomial ranges enlarged by the
validated step supremum. At \(y=20\), (4) applies and
\(|c+0.1|<0.003\). Therefore on the remaining tail
\(-0.11<c<-0.09,\ |z|<0.001\), so
\(c^2+2c+4z<0\). This gives \(G_{xx}<0\) and \(Q^3W\)
strictly increasing. Since \(\sigma<0\), \(W<0\) near the
right end, and hence on the whole tail. This completes the
order-zero check.

## 7. Separation of the opposite slopes

Normalize \(x/e^{2y}\to\sqrt2\,\mu\) so \(L/x\to\sqrt2\).
Since the right slope is \(T/2\), define
\[
 I=\int_0^\infty b\,dy,\qquad I_-=\int_{-\infty}^0(b-2)\,dy,
       \qquad \log\beta=\log(\mu/\sqrt2)+I_-+I .
\]
The incoming estimates in §6 show
\(|I_-+1/(16\nu)-\mu/2|\le0.013/(4\nu)\) since all omitted
terms have rate at least \(4\nu\). In particular the difference
of \(I_-\) for any two parameters under consideration has modulus
below \(0.02\).

### Comparisons on the finite subdivision

The same certificate integrates the \(b\) polynomial on each
step by dividing the coefficient of degree \(i\) by \(S(i+1)\).
It encloses variation by twice the absolute sensitivity
coefficients and adds the supremum error divided by \(S\).
At a terminal cut the remaining integral lies between zero and
\(2.5/4000<0.001\). Thus an interval for \(I\) is returned for
each oriented real parameter cell. For two cells in increasing
order with opposite derivative signs the certificate checks that
the later lower bound exceeds the earlier upper bound by \(0.95\).
Consecutive roots have opposite signs of \(\sigma'\) by (5)
and the change of parity. This proves the slope inequality when
both parameters are in \([\mu_0,\mu_-]\).

It also encloses \(\int_0^{112}b\,dy\) over \(I_*\) in an interval
\([H_-,H_+]\) of width below \(0.01\). Each oriented finite cell
with left endpoint below \(\bar\mu-16w_*\) has \(I<H_-+10.75\).
For a parameter in \([\mu_-,\mu_*)\), (6) and (7) imply that
\(a_+=(1/2-b)_+\) has initial value at most \(3.3\cdot10^{-6}\)
at \(y=112\) and upper derivative at most
\(a_+/2+4\cdot10^{-12}\) until exit. Hence exit takes more
than 16 additional units of time. The integral after exit is
\(\int\tau b\,d\xi\ge0.999\log50>3.90\).
Together this gives \(I>H_-+11.74\), covering the comparison
across the two ranges whenever the earlier root is below \(I_*\).

### Comparisons inside the wider bracket

For consecutive roots in \(I_*\), we show that their \(D_1\)
directions at exit are separated by at least three radians.
Use any unit Euclidean vector \(r\) and let \(P=(p_1,p_2)\)
be the reference solution
\[
 P'={\cal A} P,\qquad {\cal A}=\begin{pmatrix}0&1\\-2b&-b\end{pmatrix},
 \qquad P(0)=r
\]
in the common variable \(\xi\). The energy \(2bp_1^2+p_2^2\)
is nonincreasing, so \(|p_2|\le1,\ |p_1|\le t=1+\xi\) and
\(p_2\) converges by integrability of its derivative.
At a match set \(M=\det(D_1,P)\). Then
\[
 M'+bM=\det\big((\tau-1){\cal A}D_1+
          (0,-2\tau b(e^\ell-1-\ell)),P\big).
\]
We have \(|\tau-1|\le1600\epsilon\),
\(\int|c|\le9 J_2\epsilon\), the latter by the estimate on
\(c'\) at a match in §4. Using (9), the absolute integral of
the right side times its integrating factor is bounded by
\[
 50\left(1600(9+8)J_2+10J_3\right)\epsilon^2<0.003\epsilon.
\]
Since \(c p_1\to0\), this proves
\[
 \big|50\log L(T)\,p_2(\infty)-\det(D_1(0),r)\big|<0.003\epsilon.
\]
If the two exit directions were closer than three radians,
take \(r\) to be the angle bisector rotated by a positive right
angle. Both determinants would be positive, at least
\(\cos(1.5)\epsilon/\sqrt{1.25}>0.06\epsilon\) for the respective
exit norms. The signs of \(\log L(T)\) are opposite at successive
matches, whereas \(P\) is identical for both. This is impossible.

The exit time \(y_e\) is strictly increasing in \(\mu\) by
\(\beta>0,\ \dot b<0\) in the exit derivative formula of §3
(here \(\beta\) in (7) denotes \(\delta b\)).
The exit derivative of \(D_1\) with respect to \(y_e\) is precisely
\((u_1,w)\) in (8). The angular speed is below \(1.6\) since
\(|f|_2/|D_1|_2<1.49\) at \(b=0.49\) by the Frobenius norm
and the correction in (8) is below \(0.086\epsilon\).
Thus the exit times differ by more than \(3/1.6\).
On the common interval starting at 112, \(b\) is larger on the
later shot by (7) for every intervening parameter. The later
shot adds at least \(0.49(3/1.6)\) to that integral. The
integrals after exit differ by at most \(0.002\log50\).
Even after subtracting \(H_+-H_-\) and the allowed variation
of \(I_-\), the difference of log slopes exceeds \(\log 2\).
This proves the strict separation for all orders.
