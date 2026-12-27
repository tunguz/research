# Exterior columns of the two RT linearizations

The only coefficient input to this estimate is [RefA.dat](../inputs/rt/RefA.dat).
We use the operators of [Reiterer and Trubowitz, §§3–5](https://arxiv.org/abs/1203.3766).
Write \(v=\omega_{\rm refA}\), \(\mu=722873400/2^{32}\),
\(s=1_{\{|m|<M,\ |n|<N\}}\), and

\[
A=\mu\mathbf S\Gamma_1+2\mathbf S\Xi\Gamma_2(v,\cdot),\qquad
A^\sharp=\mu\Xi^{-1,\mathrm{reg}}\Gamma_1^\sharp+
           \Gamma_2^\sharp(v,\cdot).
\]

The diagonal operator \(\mathbf J\) has \(K_\mu\) in the first row and
\(J_\mu\) elsewhere, with two rows in the sharp system. Use the real norm

\[
\sum_i d_i\sum_{m,n\in\mathbb Z} t^{|m|}R^{|n|}\|w_{i,m,n}\|_1,\qquad
\|z\|_1=|\Re z|+|\Im z|,\quad t=65/64,\quad R=5/4.
\]

The [report](rt_exterior.json) gives the following upper bounds, rounded up.
The column counts are for the finite input rectangle. The bounds also
include its infinite complement.

| Case | \(M,N\) | \(d\) | Real columns | Accepted boxes | Upper |
|---|---|---|---:|---:|---:|
| main | 58,174 | 20,60,6,25 | 26,833,113 | 7,588 | 0.929697430869 |
| sharp | 26,78 | 1,1 | 11,509,875 | 4,126 | 0.874623709162 |
| legacy_main | 250,750 | all one | 26,868,000 | 8,098 | 0.616880200753 |
| legacy_sharp | 250,750 | all one | 11,512,800 | 2,480 | 0.616999272208 |

The first two estimates bound \(\mathbf J^{-1}A(1-s)\), using the
corresponding system throughout. These are all high input columns of the
defect of a right inverse that acts as identity on high modes when the
linearized field map is \(I+\mathbf J^{-1}A\). They include low output
modes. Rescaling all \(d_i\) by the same factor changes no field column
bound. Enlarging either cutoff only removes input columns.

The two legacy estimates instead bound
\(\mathfrak A\mathbf J^{-1}(A-sAs)\) on **all** inputs. The output
multiplier is \(256,16,4,2,25/16,1\) indexed from zero by
\(\min(5,\max(\lfloor |m|/50\rfloor,\lfloor |n|/150\rfloor))\).
They give separate checks of the RT exterior inequalities. None of these
four estimates proves the inverse bound, the scalar column, or the nonlinear
fixed point on its own.

## Source for one column

The induced real norm is the supremum over single real or imaginary
coefficient columns. It suffices to consider finite support, then extend
by continuity. Use \(m,n\ge0\). The first field is odd in radial degree,
fields 1 through 3 have even \(m\), and field 4 has odd \(m\).
The sharp fields have the first two parities. Split the possible radial
parities of each input field, obtaining seven families and three sharp ones.

[The Python driver](rt_exterior.py) checks the input digest, dimensions,
reality and parity. Its function **coeffs** uses the parity split of
\(\mathbf S\Xi\Gamma_2\) and \(\Gamma_2^\sharp\) in RT §3. In particular,
if \(a,b,c,d'\) are the four input arrays of integers in units \(2^{-70}\),
the first input gives convolution kernels
\((b+Pb-c-Pc,a-b+Pb,-a+b-Pb,0)\) in units \(2^{-71}\), where
\(P=(-1)^n\). The first two entries apply also in the sharp case.
The remaining rows in **coeffs** use the same units, including the factor
of two for the main bilinear term. All products and sums of these tables
use Python integers.

For a row with division coefficient \(\gamma\), also add
\[
2\mu\gamma(-1)^j w_{m,k+1+2j},\quad j\ge0
\]
to the forcing at radial output \(k\ge0\), summing over \(j\).
These are the regularized division terms. The nonzero \(\gamma\)'s
for odd radial inputs are \(+1,-1\) in rows 2,3 for field 1,
\(+2\) in row 2 for field 2, \(+2\) in row 4 for field 4, and
\(+1\) in row 2 for sharp field 1. First truncate the downward shift
at \(T=120\). The omitted terms are bounded below in a separate estimate.

For frequency \(+m\), let \(a\) now denote the frequency shift,
\(-40\le a\le40\), and \(b=k-n\) the radial shift. The combined stencil
\(c_{a,b}\) is the signed convolution coefficient plus the division
coefficient above if \(a=0\) and \(b=-1-2j\). Reflect convolution
coefficients evenly in radial degree and by conjugation in frequency.
For a unit positive-frequency input the source at \(m'=m+a,k=n+b\)
is
\[
 c_{a,b} + 1_{n>0} c_{a,k+n}.
\]
There is no division term in the reflection. On legacy low inputs set
the source to zero wherever \(|m'|<M,\ k<N\), **before** applying
the inverse. Inputs \(m<210,\ n<650\) then have identically zero source
by support, also for the omitted division shifts.

The sum for \(+m\) uses all signed output frequencies. For \(m>0\)
the input at \(-m\) contributes the same bound by conjugation, cancelling
the factor two in the input norm. This triangle inequality works also
when the two contributions overlap. Rotating the single signed input
by \(i\) preserves its output cost. At \(m=0\) only the real input is
allowed and the signed sum already charges both output signs. For \(n>0\)
the output to input radial multiplicity ratio is at most one, including
\(k=0\). For \(n=0\) the ratio is exactly \(2-1_{k=0}\).

## A verified box of columns

[The native calculation](rt_exterior.cpp) treats each fixed row and shift
\(a\) separately. Put \(\ell=2\) in the first row and \(\ell=1\) in the
others, \(\sigma=R^{-\ell}=v_0/w_0\), and
\[
D_k=\mu(k+1)+i m'/2,\qquad E_k=\mu(k+\ell-1)-i m'/2.
\]
Multiply the source and output by \(U R^b\), where \(U=2^{42}\).
Writing these scaled quantities as \(f_b,u_b\), the two inverse formulas
in RT §3 give the same backward recurrence
\[
D_k u_b+\sigma E_k u_{b+\ell}=f_b-\sigma f_{b+\ell}.
\]
Terms above \(b=100\) vanish. Crucially \(|E_k|\le|D_k|\) for
every \(k\ge0\).

The box has endpoints \(l,r,p,q\) for \(m,n\) of a fixed parity.
For \(p\le T\) it is a singleton in \(n\). For \(p>T\) no reflected
coefficient contributes. Thus a common radial traversal from 100 to
\(-\min(n,T)\) works. The driver floors each coordinate of
\(UR^b c_{a,b}\). Reflection uses the already floored coefficient
at \(k+n\), multiplied by \(R^{-2n}\) rounded up to a multiple of
\(2^{-60}\), then truncated toward zero. Each packed integer has
magnitude below \(2^{50}\). Direct flooring costs less than one unit,
and reflection costs at most \(1+2^{-10}+1\). The code allows
\(\delta_b=8\) per real coordinate. If the legacy mask varies, use
zero as center and increase \(\delta_b\) by the 1-norm of the computed
source. If the mask kills the whole box, both are zero.

Let \(z_b\) be any proposed integer complex output and \(h_b\) the
packed source center. Compute the residual \(L_b\) of the displayed
recurrence at the midpoint of the box with \(z,h\) in place of \(u,f\).
With \(\beta=(r-l)/4,\ \eta=\mu(q-p)/2\), the 1-norm of the
residual at the actual parameters and exact source is bounded by
\[
\|L_b\|_1+\beta\|z_b-\sigma z_{b+\ell}\|_1
+\eta\|z_b+\sigma z_{b+\ell}\|_1+
2(\delta_b+\sigma\delta_{b+\ell}).
\]
This follows by collecting the imaginary frequency and real radial
changes separately. Put \(x=\mu(p+b+1)\),
\(y=\max(0,l+a,-r-a)/2\). A lower bound on \(|D_k|\) is
\(\max(x,y,0.7(x+y))\), rounded down to the \(2^{-32}\) grid.
Divide the residual bound by this lower bound, add
\(\sigma e_{b+\ell}\), and round up to an integer \(e_b\).
By induction \(|u_b-z_b|\le e_b\) in Euclidean modulus.
Thus \(\|z_b\|_1+3e_b/2\) bounds the desired cost.

When \(p>T\), each of the last \(\ell\) positions can still force the
next lower position through the shifted difference term. The remaining
cost in that residue class is at most
\[
\frac{3\sigma}{2(1-\sigma)}
\left(\|z_b\|_1+e_b+
\frac{\|h_b\|_1+2\delta_b}{\max(\mu,y)}\right).
\]
Indeed the next position has at most \(\sigma\) times the quantity
in parentheses in Euclidean modulus, followed by a homogeneous geometric
bound. Charge this tail the staircase at \((2y,0)\). Elsewhere use the
staircase at \((2y,p+b)\), or unity for the two smaller cuts.
The factor \(t^{|m+a|-m}\) is nonincreasing in \(m\), so use its
upward rounding at \(l\). Sum all costs with the multiplicity and
component ratios and divide by \(U\).

The finite rectangle is \(0\le m<1600,\ 0\le n<4800\). The initial
partition splits at the cut and the zero interior boundaries. Child
boxes split a single parity progression into disjoint subprogressions.
The driver checks the point count for every family and counts the real
columns, allowing only one on the frequency axis. A subdivision stopping
threshold affects efficiency. The final inequality uses the actual
maximum, including singleton leaves that might exceed that threshold.

## Infinite complement and division tail

For each row and family let \(C\) be the bilateral weighted 1-norm of
its convolution stencil and set
\(G=2\mu|\gamma|/(1-R^{-2})\). Convolution costs at most \(C\)
by submultiplicativity. Each downward shift of \(j\) costs at most
\(R^{-j}\), also at the radial axis. Thus the retained forcing costs
at most \(C+G/R\) and the omitted forcing at most \(G/R^{121}\).
The first difference costs \(1+\sigma\). If \(|D_k|\ge g\) on its
support, the subsequent recurrence costs at most
\(3/[2g(1-\sigma)]\), summing the response to each nonzero entry
separately. Only its starting denominator needs the bound \(g\).

Outside the rectangle either \(|m'|\ge1560\) or every starting
\(k\ge4800-120-2=4678\), so \(g=780\) suffices for the retained
forcing. In the first case the staircase is one. In the second case
the extra staircase cost is at most a relative
\(255R^{-(4678-749)}\) in the geometric sum, since only that distant
tail can encounter a nonunit weight. For the omitted forcing use
\(g=\mu\) everywhere and the maximum staircase 256 in legacy cases.
Masks only reduce these estimates.

The driver sums with output to input component ratios using exact
rationals. For each family it verifies a retained outer bound below
0.31 and a global omitted bound below 0.00001. It adds the latter to
the larger of the retained rectangle and outer bounds, then takes
the largest family value.

## Replay and arithmetic

From the repository root run the following commands.

~~~sh
.venv/bin/python -m output.verification.reduced.rt_exterior --workers 8
.venv/bin/python -m output.verification.reduced.rt_exterior --workers 8 --sanitize
.venv/bin/python -m pytest -q tests/test_reduced_rt_exterior.py
~~~

The optional **--check** mode checks the pinned report and regenerates
the stencils, parameter digests, counts, rational tails and final
inequalities. Use the default mode to recompute all box bounds.
The tests include separate complex ball evaluations without the depth
cut or signed-frequency triangle inequality.

Floating point only proposes centers. The native bounds use integer
residuals with denominator \(w_0 2^{32}\), integral ceilings and guarded
64-bit and 128-bit ranges. The two center coordinates are below
\(2^{55}\) in magnitude, so 1-norms of the combinations with multipliers
\(v_0,w_0\) fit in \(2^{62}\). The scaled diagonal coefficients are
below \(2^{42}\), the source uncertainties below \(2^{53}\) and the
rounded error bounds at most \(2^{61}\). Their residual products and
sums fit in \(2^{112}\). The per-line sum of at most 221 positions and
two tail terms fits in \(2^{85}\) before its explicit \(2^{77}\) guard.
With at most 324 lines, integer weights at most 100 and frequency
multipliers below \(2^{33}\), the final sum fits in \(2^{126}\).
The compiler must support signed 128-bit integers. All four cases were
also replayed under undefined-behavior sanitization.
