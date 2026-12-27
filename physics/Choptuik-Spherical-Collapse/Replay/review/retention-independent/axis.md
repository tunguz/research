# Background turns, section and exterior margins

[Calculation](axis.py) · [Enclosure record](axis.json) · [Direct integral check](axis_cross.py) · [Tests](test_axis.py)

This calculation takes the compressed RT dyadics and the prescribed trial
polynomial as its data. The earlier independent [phase proof](../trial-independent/phase.md)
supplies the table parser, the scaling convention, and the locator of the
actual rising turn. We rerun it and read no stored phase, radial, jet or
return enclosures. We assume the regular RT echo, its parity and joint
weighted \(2^{-277}\) correction theorem, and the optical and physical
chart identities. The result concerns the reference orbit and the
transverse section. The perturbed first crossing requires an additional
comparison.

## Reconstructing the log Jacobian from two traces

Write \(\sigma=\phi+t\) for absolute optical phase, \(\phi\) for the
rising turn, \(s\) for physical log-radius time, \(L=2\pi\) and
\(h=\log(2)/\nu\). Let
\[
 c=\frac{ds}{dt}=\nu-\omega_2(\sigma,1),\quad
 A=\omega_4(\sigma-h,0),\qquad
 q_i(x)=\omega_i(\sigma-\log(1+x)/\nu,(x-1)/(1+x)).
\]
The cone uses radial argument \(+1\) in the clock but \(-1\) in the
interior field at \(x=0\). Put \(H(x)=q_2(x)/(\nu(1+x))\),
\(E=e^{-\int_0^x H}\), \(Y=(1-x)E\), \(J=-Y_x=E+YH\), and
\(I(t)=\int_0^1 H(x)\,dx\), so \(J(t,1)=e^{-I(t)}\).

The optical Jacobian identity is
\[
 (\partial_t+\nu x\partial_x)\log J=c-\nu-c b_y(s,Y).
\]
At the axis \(b_y(s,0)=0\) and \(J_x/J=-2H(1)\). Hence
\[
 I'(t)=\omega_2(\sigma,1)-\omega_2(\sigma-h,0).
\]
In particular every nonconstant mode of \(I\) is obtained by dividing
the corresponding coefficient of the trace difference by \(ik\)
for frequency \(k=m/2\ge1\). Only the mean requires a radial integral.
This avoids time sampling of any two-dimensional field for the window
calculation.

With \(z=(x-1)/(1+x)\), the mean has radial weights
\(M_n/\nu\), where \(M_n=\int_{-1}^0 T_n(z)/(1-z)\,dz\).
Use \(M_0=\log 2\), \(M_1=M_0-1\), and propagate the first differences by
\[
 (M_{n+1}-M_n)-(M_n-M_{n-1})=-2\int_{-1}^0 T_n(z)\,dz .
\]
This follows by the Chebyshev recurrence. The integral on the right is
\(-1/2\) for \(n=1\) and is the endpoint difference of
\(T_{n+1}/(2n+2)-T_{n-1}/(2n-2)\) for \(n\ge2\).
The zero temporal mode uses all 1,350 possible radial indices. For the
traces we sum the signed dyadics at each frequency as integers before
rotating by the phase. The factor for each nonzero index is two. The
code keeps the real part after complex summation.

Let \(\epsilon=2^{-277}\). The RT correction controls the sum of absolute
coefficient errors, with all index multiplicities. Each trace therefore
costs at most \(\epsilon\) on the real line, also in the absolute sum
of its temporal coefficients. The omitted part of the mean of \(I\)
costs at most \(h\epsilon\) by direct integration. The nonconstant part
costs \(2\epsilon\) since \(1/k\le1\). Thus the full errors in \(I,I'\)
are at most \((h+2)\epsilon,2\epsilon\) respectively. In \(A'\) the
charge is \(64\epsilon\) since \(m/2\le64(65/64)^m\).
All formulas use the actual \(\nu,\phi\) in their enclosures. The trace
difference at frequency zero is checked to be compatible with zero.

## Closed time windows

At the center the observable and its physical derivative are
\[
 n(s,0)=-\frac{e^I A}{2\sqrt2\nu},\qquad
 \partial_s n(s,0)=-\frac{e^I(A'+I'A)}{2\sqrt2\nu c}.
\]
Each retained row has form
\(\Re\sum_{k=0}^{224}a_k e^{i(k+p/2)t}\), with
\(p=1\) for the odd field and zero for even fields.
For \(N=32768\) and \(u=\pi/N\), evaluate values and first derivatives
at the midpoints by Acb DFT. Put the frequency \(k\) at index \(-k\)
and multiply by the remaining half-frequency after transformation.
To enclose a retained function \(F\) over a closed cell of midpoint
\(t_j\), use radius
\[
 u |F'(t_j)|+\tfrac12 u^2\sum_k |a_k|(k+p/2)^2
\]
and add the relevant RT charge. The same construction applies with
differentiated coefficients.

The physical time at each optical grid edge is obtained by integrating
the retained clock harmonics from zero, allowing \(7\epsilon\) for the
unknown part. The last edge uses the enclosed period
\(T=2\pi(\nu-\langle\omega_2(\cdot,1)\rangle)\).
Edges are checked to be strictly increasing. We include every cell
whose physical interval could touch the requested window, retaining
ambiguous boundary cases. The odd scalar reverses exactly after \(T\),
so the portion after \(T\) uses the beginning of the same computation.

| Quantity on the background | Certified lower |
|---|---:|
| \(c\) throughout the period | 0.2470982 |
| \(\partial_s n(s,0)\) on \([0,.08]\) | 15.59984 |
| \(n(s,0)\) on \([.08,T-.08]\) | 1.404389 |
| \(-\partial_s n(s,0)\) on \([T-.08,T+.08]\) | 15.59984 |
| \(n(T-.08,0)\) | 1.44219 |
| \(-n(T+.08,0)\) | 1.404389 |

The start has \(n(0,0)=0\) by the phase construction. Positivity,
monotonicity on the end windows and the reversal give exactly one
subsequent zero through \(T+.08\), at \(T\).

## Section jets at the rising turn

Set \(J_0=J(0,0)=1+q_2(0)/\nu\),
\(J_1=J(0,1)=e^{-I(0)}\), \(D=J_x(0,1)/J_1=-q_2(1)/\nu\).
The axis lapse is \(b_0=\nu J_1/c\). Compute \(d_1,d_2\), the
first two radial derivatives of \(q_4\) at \(x=1\), by the chain rule.
The pair of arguments has derivatives \((-1/(2\nu),1/2)\) and
\((1/(4\nu),-1/2)\). The radial Chebyshev data at zero are
\(T_j(0)=\cos(j\pi/2)\), \(T'_j(0)=j\sin(j\pi/2)\),
\(T''_j(0)=-j^2 T_j(0)\). The correction on the complex time and
radial disks of radius .01 costs \(100\epsilon\) per first partial
derivative and \(20000\epsilon\) per second partial including mixed
partials. Indeed the exponential time weight is smaller than \(65/64\)
and the radial ellipse of parameter \(5/4\) contains the disk, so these
are Cauchy bounds.

At this phase \(q_4(1)=0\) exactly. From
\(n=-q_4/(\sqrt2\nu(1+x)J)\), \(\partial_y=-J^{-1}\partial_x\),
and \(f=w_*(0,\cdot)=2n+yn_y\), we obtain
\[
 f'(0)=\frac{3d_1}{2\sqrt2\nu J_1^2},\qquad
 f''(0)=-\frac{2(d_2-(1+3D)d_1)}{\sqrt2\nu J_1^3}.
\]
The physical equation gives \(a(0)=b_0 f'(0)\) and
\(a'(0)=b_0 f''(0)-2f'(0)\) for \(a=w_{*,s}(0,\cdot)\).
The first value also agrees with twice the central speed above.

The gauge \(v_b=f+yf'\) has jets \((0,2f'(0))\).
For the prescribed trial \(W_1=2N_1+yN_1'\), with dyadic
coefficients \(n_j/2^{160}\) of \(N_1\) in \(T_j(2y-1)\), the jets are
\(W_1(0)=2\sum(-1)^jn_j/2^{160}\),
\(W_1'(0)=-6\sum(-1)^j j^2 n_j/2^{160}\).
The exact coefficients of \(Z=W_1-c_a a-c_b v_b\) are
\[
 c_a=W_1(0)/a(0),\qquad
 c_b=(W_1'(0)-c_a a'(0))/(2f'(0)).
\]
These symbolic formulas enforce the two section constraints exactly.
The decimals below only enclose the values.

| Quantity | Lower | Upper |
|---|---:|---:|
| \(J_0\) | 3.037863 | 3.037864 |
| \(J_1\) | .414335 | .414336 |
| \(f'(0)\) | 160.543042 | 160.543043 |
| \(a(0)\) | 37.459392 | 37.459393 |
| \(2a(0)f'(0)\) | 12027.68957 | 12027.68958 |
| \(c_a\) | −.027775618312 | −.027775618311 |
| \(c_b\) | −.013371264772 | −.013371264771 |

## Uniform collar margins

At the generator \(\partial_t\log J=c-\nu-cb_y(s,1)\le c\),
since \(b_y\ge0\). Integrating forward to the next rising phase in
the signed chart gives \(J(t,0)\ge J_0 e^{-T}\).
The full weighted field 2 norm, including the correction, is below
2.447. For \(-l\le x\le0\), \(l=10^{-12}\), the radial argument
differs from \(-1\) by at most \(2l/(1-l)\). Adding a disk of
radius .01 still gives a sum of focal distances below \(41/20\).
At real time the field and its time and radial derivatives are thus
bounded by the weighted norm times \(1,64,100\). Use these bounds
in \(H,H_x\), then \(E\le e^{l\sup|H|}\),
\(Y\le(1+l)E\), \(J=E+YH\) and \(J_x=-HE-JH+YH_x\).
This gives \(|J_x|<8689\) and \(J>.54249755\) on the entire exterior.

For each fixed \(0<d\le10^{-50}\), take \(\Delta=2d/(3J_0)\),
\(\rho=e^{-2\pi\nu}\), and \(q_0=e^T\rho^2\). We check
\(4\Delta<l\), \(e^{\nu(L+.1)}<4\) and
\[
 \frac{Y_0(-\Delta)-1}{d}
 \le \frac23+\frac{8689\Delta^2}{2d}<.667,\qquad
 \frac{Y_0(-\Delta/\rho)-1}{d}
 \ge \frac{2}{3\rho}-\frac{8689\Delta^2}{2d\rho^2}>1.91945 .
\]
The error terms are linear in \(d\) after division, so the largest
width suffices. The two limiting exterior costs
\(\rho^i\max(1,q_0)\), \(i=1,2\), are below 0.348 and 0.121.
The [graph proof](graph.md#contraction-from-nested-domains) uses the
second bound on nested exterior intervals. Obtaining a finite-size
nonlinear estimate would require an additional argument.

## Cross-check and reproduction

Run from the repository root.

~~~sh
.venv/bin/python -B review/retention-independent/axis.py --check
.venv/bin/python -B review/retention-independent/axis_cross.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/retention-independent/test_axis.py
~~~

Use `--write` to regenerate the JSON. The main calculation uses 384-bit
balls for the phase, jets and collar, and 160 bits for the window grid.
The eight tests passed, including an alternative 49,152-cell cover,
independent rational Chebyshev moments, opposite endpoint traces, odd
and even harmonic checks, and failure cases.

The supplementary check computes each integral mode directly, without
using its derivative identity. Substitute \(t=\log(1+x)/\log2\) in
the spatial integral, giving argument \(1-2e^{-t\log2}\) and phase
\(\phi-ht\). Use 640-point Gauss–Legendre quadrature on \([0,1]\).
For the reference coefficients a Bernstein ellipse of parameter
\(r=23/20\) around this interval has semiminor axis
\(b=(r-r^{-1})/4\) and lies within distance \(b\) of the real interval
by comparison at the same angular parameter. The radial image lies
within \(d=2(e^{b\log2}-1)\) of \([-1,0]\). The per-index upper
weights for radial degree \(j\) and frequency \(k\) are therefore
\((1+d+\sqrt{d(2+d)})^j\) and \(e^{khb}\).
Let \(M_k\) be the resulting weighted modulus sum in mode \(k\).
The quadrature integrates through degree 1279, and both the integral
and the positive normalized quadrature have norm one on continuous
functions. Charge \(4hM_k r^{-1280}/(1-1/r)\) for the Chebyshev tail,
plus \(h\epsilon\) for the true correction.
All 225 modes agreed within the two enclosures. The sum of the absolute
differences from the retained primary modes, including interval widths,
was below \(4.047\cdot10^{-64}\). This is a consistency test, separate
from the assumptions of the window proof.
