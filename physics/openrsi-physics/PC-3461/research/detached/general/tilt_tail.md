# Bounds for the limiting slope offset past a finite cut

These estimates apply at \(K=0\) on the open rows of
[the small angular comparison](tilt_zero.md), starting at a
finite cut in the positive interior. Use [the face variables](../../../TAIL_FACES.md#1-the-finite-domain)
and reset \(t=\sqrt2\,s\) to zero at that cut. In particular
\(p=(\log(G^3L))'\) is a velocity here, distinct from the initial
jet of the same name. Put
\[
 \omega=\sqrt{15}/4,\quad u=R-1/2,\quad
 x=L-1,\quad y=(H+x/4)/\omega,\quad z_\pm=x\pm i y,\quad
 w=u-p/3+(x-2H)/12.
\]
Use independent **complex** cut data \(v=(w,z_+,z_-)\) with
\(\|v\|_\infty\le b\le10^{-4}\), and
\(d=\max(|z_+|,|z_-|)\) at the cut. Bounds stated in this norm
apply with \(2b\) in place of \(b\) for componentwise bounds
\(|w|,|x|,|y|\le b\) when \(2b\le10^{-4}\).

## 1. The stable graph and terminal values

There is a local analytic stable graph \(p(0)=P(v)\). Define on it
\[
 Z_\pm=\lim_{t\to\infty}e^{(1/4\pm i\omega)t} z_\pm(t),\qquad
 C=\lim_{t\to\infty}\left(\log\frac{q(t)}{q(0)}-t/2\right)
     =\int_0^\infty u(t)\,dt .
\]
Here \(q=\sqrt Q\), and on complex data the integral defines \(C\).
The following bounds use operator norms from the max norm, including
both arguments of the second derivative.

| Function | Absolute value at most | First derivative at most | Second derivative at most |
|---|---:|---:|---:|
| \(P\) | \(2.7 b^2\) | \(5.3 b\) | \(5.3\) |
| \(Z_\pm-z_\pm(0)\) | \(13 b d\) | \(25 b\) | \(25\) |
| \(C\) | \(6.5 b\) | \(6.5\) | \(156\) |

In particular the simpler Cauchy bound on \(DP\) is \(10.8 b\)
using the value bound on lines of radius \(b\) about the data,
when \(2b\le10^{-4}\). Two sharper approximations in value are
\[
 \left|P-\frac{8x^2-4xH+10H^2}{57}\right|\le65b^3,\qquad
 \left|C-w+\frac{H+5x/2}{12}\right|\le79 b^2,                   \tag{1}
\]
where the variables on the right of each approximation are evaluated
at the cut.

**Proof.** Write \(\mathcal Z=(p^2+pH+H^2)/3\). The system is
\[
 \begin{aligned}
 p'&=p/2+up-\mathcal Z,\\
 w'&=-w-u^2+2up/3-\mathcal Z/6+(x+2u)H/12,\\
 z_\pm'&=(-1/4\mp i\omega)z_\pm+
                 xH\pm i(x/4-u)H/\omega .
 \end{aligned}
\]
For \(D=\max(|w|,|p|,|z_+|,|z_-|)\), one has
\(|x|,|H|\le\max(|z_+|,|z_-|)\le D\). Indeed
\(H=-x/4+\omega y\) has coefficients of modulus \(1/2\) on the
two complex coordinates. Also \(|u|\le1.6D\).
Thus the quadratic terms have symmetric bilinear norms at most
\(2.6,4.2,3\), respectively, by bounding products term by term.

Use \(\|X\|=\sup_{t\ge0}e^{t/4}D(t)\) on trajectories. Integrate
\(p\) backwards with zero terminal value at infinity and the other
three coordinates forwards from the cut. With the quadratic
source bounded by a constant times \(e^{-t/2}\), the weighted
kernel bounds are \(1,2,4\), respectively. The backward kernel
for \(p\) even gives the full \(e^{-t/2}\) decay. Hence the mixed
integral map is \(X_0(v)+B(X,X)\), with \(X_0\) the linear stable
flow, \(\|X_0\|\le b\) and \(\|B\|\le12\). The ball of radius
\(M=1.01b\) is invariant since \(b+12M^2\le M\), with contraction
constant at most \(24M\). Iteration gives the analytic graph
and solution. This is the local stable graph since the solution
decays and the differential at zero is the full stable subspace.
For real data on it the energy formula in the face system keeps
\(G,L\) positive.

The integral for \(P\) is bilinear in the trajectory with norm
at most \(2.6\). After removing the rotation the two error
integrals for \(Z_\pm-z_\pm(0)\) have bilinear norm at most
\(3\int_0^\infty e^{-t/4}dt=12\). In fact the forcing of each
oscillator is bounded by \(3D\max(|z_+|,|z_-|)\), so their joint
weighted norm is at most \(d/(1-12M)\). The resulting error bound
is \(12Md/(1-12M)\le13bd\). Integration of \(u\) is a linear
map of norm at most \(6.4\) on trajectories.

With \(A=(1-24M)^{-1}\), differentiation gives
\(\|DX\|\le A\), \(\|D^2X\|\le24 A^3\). A bilinear observable of
norm \(c\) on the trajectory has first derivative at most
\(2c M A\) and second derivative at most
\(2c(A^2+24 M A^3)=2c A^3\). These bounds give the table.
For (1), \(\|X-X_0\|\le12M^2\). In the integral for \(P\) this
costs at most \(2.6(M+b)12M^2\). The linear trajectory integral
is \(\tfrac13\int_0^\infty e^{-t/2}H(t)^2dt\), the displayed
quadratic by differentiation using \(x'=H,\ H'=-x-H/2\).
In the integral for \(C\) the error is at most \(6.4\cdot12M^2\).
For the linear trajectory the integrals of \(w,H,x\) are
\(w(0),-x(0),H(0)+x(0)/2\), respectively, giving (1).

## 2. From the two complex coordinates to the offset

On a real nonconstant stable cap, \(d>0\). Otherwise the
invariant oscillator pair vanishes identically, giving the
constant shot on the stable graph. The estimates above imply
\(Z_-=\overline{Z_+}\ne0\). In local complex coordinates where
neither limit vanishes the limiting log slope offset is
\[
 \boxed{\quad B_i=\log q(0)+C
       -\frac{2}{\sqrt{15}}\frac{\log Z_- -\log Z_+}{2i}
       +\text{constant}.\quad}                                  \tag{2}
\]
In particular, for any analytic parameter on the stable cap
curve, the derivative uses the difference
\((Z_-'/Z_- - Z_+' /Z_+)/(2i)\) for the phase derivative.
This expression extends holomorphically, unlike taking the
imaginary part at a complex parameter.

To check the sign, let \(U=\log(G^3L)\) and
\(h_{\rm field}=-\tfrac12\log(GL)=-U/6-\tfrac13\log L\).
Since \(p=O(e^{-t/2})\), the field difference from its limiting
value is \(-x/3+O(e^{-t/2})\), also after one differentiation
in time. Thus the oscillator phase in the
[scale and phase formula](../../../ADS_VARIATION.md#relation-to-the-slope-offset)
is \(\arg Z_-\) up to a constant, because
\(x=e^{-t/4}\Re(e^{i\omega t}Z_-)+O(e^{-t/2})\).
The ratio of growth rate to frequency in this time is
\((1/2)/\omega=2/\sqrt{15}\). The scale factor at infinity is
\(q(0)e^C\). Resetting time at a variable cut adds the cut time
times \(1/2\) to the log scale and times \(\omega\) to the phase,
which cancel in (2). The formula uses only the limiting positive
interior evolution and the terminal end transfer. Both extend
through \(K=0\) by [the one-sided test](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face),
so it applies to the nonconstant open B and C caps even when an
axis logarithm diverges. The lift of the divided mode changes the
constant only.

For direct Cauchy estimates on a parameter disk suppose
\(\min |z_\pm(0)|\ge m>0\) throughout the disk and
\(\eta=13bd/m<1\) there using uniform upper bounds on \(b,d\).
Replacing \(Z_\pm\) by \(z_\pm(0)\) in (2) costs at most
\(2\eta/[\sqrt{15}(1-\eta)]\) in value, using the near-one
logarithm on the quotients. Add \(6.5b\) if omitting \(C\), or
\(79b^2\) if using (1). For a disk of radius \(r\) the resulting
total error bounds the error in the \(j\)-th derivative at its
center after multiplication by \(j!/r^j\).

Run [the exact algebra checks](tilt_tail.py) with SymPy from
the problem directory.

~~~sh
python3 -B research/detached/general/tilt_tail.py
~~~
