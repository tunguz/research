# Critical points of the modified comparison near each resonance

Use the ordered interval \([-1,1]\) and put
\[
 l=n+3,\quad b=10/(3l(l+1)-8),\quad q=1-b,\quad m=q/3,\quad
 K_n=8m^3(1-m)^2(1-2m),\quad \Gamma=b^{-2}\log(K/K_n).
\]
Write \(h=k_R/(k_R+k_L)\) for the inward slope fraction. Consider
\[
 J_{\gamma,c}=\log K-\gamma\log K_{\rm aff}-c\log(h(1-h)),
 \qquad J=J_{\sqrt2,1}.
\]
Thus \(J=3F_1/2\) in the [modified comparison](hessian_tilt.md).

**Theorem.** At every order there is no interior local maximum of
\(J_{\gamma,c}\) at \(\Gamma\ge-10^{-5}\) if \(1\le\gamma\le2\)
and \(c\ge1/2\). For \(J\) the complete list of **non-affine**
critical points in this region is as follows.

| Orders | Critical points |
|---|---|
| All even orders and odd orders through 13 | None |
| Odd orders from 15 onwards | Exactly one, a nondegenerate saddle at equal slopes on the positive signed branch |

In fact a reflection-symmetric positive saddle exists on the local
chart at *every* odd order. The change at 15 is where the saddle
enters this particular band. All critical points here refer to the
full two-dimensional surface, including at the cutoff.
The angular width scales with \(b^2\). This leaves open possible
maxima at lower \(K\).

## 1. Coordinates and positive curvature

Use the analytic disks in the table below and the
[finite](../../../FINITE_WIDE.md) and
[large-order](../../../THRESHOLD_OVERLAP.md) disks thereafter.
They capture every profile in the stated region and parametrize
genuine solutions including the resonances. The real disk has
coordinates \((s,Z)\), with \(\rho^2=s^2+Z^2\), and the complex
ball has radius \(R\). In the volume charts at \(n=0,1,2,4,6\),
\(s\) is the coefficient of \(\sqrt3 x\) in \(E=(G/m-1)/b\).
For \(n=1\) use the mode amplitude \(z\) of the cited chart as
\(Z\). At the other volume orders \(Z\) is the coefficient of
\(\sqrt{2l+1}P_l\) in \(E\). In phase charts take those same
two orthonormal coefficients of \(F=\log(G/m)/b\) in the phase
variable \(X\).

Let \(H=\langle E\rangle_x,\ I=\langle xE\rangle_x\), using
\(dx/2\). Write \(r=\log(k_R/k_L)\), \(L(r)=2\log(2\cosh(r/2))\).
Integrating \(Q_{xx}=6G-2\) with the two endpoint conditions gives
\[
 k_{R,L}=2b(1-q(H\pm I)),\qquad
 y=1-2h=\frac{qI}{1-qH}.
\]
In particular \(r_s(0)=-2q/\sqrt3,\ r_Z(0)=0\).
With \(M=m(1+bH)\) and \(u=bqI\) the same-slope affine expression is
\[
 K_{\rm aff}=8M(M^2-u^2)(1-2M)((1-M)^2-u^2).
\]
Set \(B=b^{-2}\log(K_{\rm aff}/K_n)\) and \(D=\Gamma-\sqrt2 B\).
Up to an additive constant, \(J=b^2D+L(r)\).
The [quadratic gap](structural_slope.md#5-excluding-the-boundary-at-every-order)
gives \(dB(0)=d\Gamma(0)\).

Here are the small-order disks. The column \(r_0\) is the real radius
used in this proof, \(e\) is a Cauchy margin and \(d\) the last
exact degree for \(H,I\).

| \(n\) | \(R\) | \(r_0\) | \(e\) | \(d\) | Disk and curvature inputs |
|---:|---:|---:|---:|---:|---|
| 0 | .197 | .020 | .002 | 12 | [zero](../../../ZERO_DISK.md) |
| 1 | .110 | .060 | .004 | 28 | [disk](../../../ONE_DISK.md), [capture](../../../ONE_GLOBAL.md) |
| 2 | .135 | .037 | .003 | 16 | [two](../../../TWO_DISK.md) |
| 3 | .056 | .022 | .003 | 17 | [enlargement](../../../THREE_ENLARGED.md), [curvature](../../../THREE_PATH.md) |
| 4 | .074 | .022 | .002 | 14 | [even](../../../EVEN_DISK.md) |
| 5 | .045 | .012 | .002 | 13 | [enlargement](../../../FIVE_ENLARGED.md), [capture](../../../FIVE_GLOBAL.md), [curvature](../../../FIVE_PATH.md) |
| 6 | .060 | .014 | .002 | 12 | [even](../../../EVEN_DISK.md) |
| 7 | .034 | .0072 | .001 | 11 | [seven](../../../SEVEN_PEAK.md), [capture](../../../FINITE_WIDE.md) |
| 8, 10, 12 | .025 | .0016 | .0005 | 7 | [even bands](../../../EVEN_BANDS.md) |
| 9 | .030 | .0049 | .001 | 10 | [nine](../../../NINE_PEAK.md), [capture](../../../FINITE_WIDE.md) |
| 11 | .023 | .0036 | .0008 | 10 | [eleven](../../../ELEVEN_PEAK.md), [capture](../../../FINITE_WIDE.md) |

At 8, 10 and 12 the cited estimate \(4\rho^2\le10^{-5}\)
gives the indicated radius. On the disks in the table the
[interval calculation](tilt_direct.py) proves
\[
 J_{ss}>.3,\qquad (J_{\gamma,c})_{ss}>.01,\qquad
                 -60<b^{-2}J_{ZZ}<-20.                       \tag{1}
\]
Details of the calculation follow in Section 2.

For \(13\le n\le196\) use \(R=.019,\ r_0=.0054,\ b<.0124\),
and for \(n\ge197\) use \(R=.005,\ r_0=.0022,\ b<.00009\).
By the [ratio and affine estimates](hessian_symmetry.md#tilt-curvature-across-the-upper-angular-region),
\[
 \|\nabla^2r\|<20,\quad |r|<.007,\qquad
 |\Gamma|\le100R^2,\quad |B|\le112R^2,
\]
where the last two estimates hold on the complex ball. Thus
\(|r_s|\ge2q/\sqrt3-20r_0>1\), and
\[
 (L(r))_{ss}>\tfrac12(1-.0035^2)-20\cdot.0035,\qquad
 b^2|(\Gamma-\gamma B)_{ss}|
       \le 2b^2(100+224)/(1-r_0/R)^2
\]
by Cauchy's estimate on lines. Substitution in the two ranges gives
\(J_{ss}>.2,\ (J_{\gamma,c})_{ss}>.01\).
This already proves the assertion about maxima.

## 2. Checking the low orders

Both moments extend holomorphically with modulus less than one.
On volume disks \(I=s/\sqrt3\) and the cited bounds on the
constant coefficient apply directly. In phase charts
\(E=(\exp(bF)-1)/b,\ t=dx/dX\). The input tables give
\(\|F\|_2\le2R,\ \|F\|_\infty\le20R,\
\|t_\theta/t\|_\infty\le2R\), with \(R\le.056,\ b<.085\).
Thus \(\|E\|_2<2.3R\) and
\(\|t\|_\infty\le(1-2\pi R)^{-1}<1.55\) by integrating the
derivative against the normalized mean. Integrate from the nearer
endpoint to get \(\|x\|_\infty<2.55\). These bounds suffice for
\(\langle tE\rangle,\langle xtE\rangle\).

The checker evaluates the exact polynomial recurrences of the disk
proofs along
\[
             s=a\lambda/\sqrt3,\quad Z=\lambda/\sqrt{2l+1}.
\]
The [volume recurrence](../../../even_disk_jets.py) uses
\(P_l'''\) as the leading mode, also valid at \(l=3,5\), with
the [mode-amplitude variant](../../../one_disk.py) at \(l=4\).
The [phase recurrence](../../../odd_extend_jets.py) computes the
two moments by also integrating \(x_X=t,\ x(-1)=-1\).
For each homogeneous degree \(k\le d\) interpolate at
\(a=0,\ldots,k\) in exact rationals. Undo the substitution by
multiplying the \(a^i\) coefficient by
\((\sqrt3)^i(\sqrt{2l+1})^{k-i}\).

For either moment let \(A_k\) be the absolute coefficient sum at
degree \(k\). Bound the remainder on radius \(r_0+e\) by
\[
  (1+\sum_{k=1}^d A_k R^k)((r_0+e)/R)^{d+1}
\]
by Schwarz's lemma on radial disks. Multiply by \(j!/e^j\) for
derivatives of order \(j\le2\) on radius \(r_0\). The polynomial
terms are differentiated individually and bounded by their absolute
coefficients times the appropriate powers of \(r_0\), retaining the
constant term with sign.

In the phase charts the change of \(\Gamma''\) from its central
value is less than 2 in either coordinate by the cited curvature
bounds. In volume charts put \(\Phi=(K/K_n-1)/b^2\). Its Hessian
has norm below 40 and varies from the central Hessian by at most
\(.1,.5,.25,.4,.4\) respectively at \(n=0,1,2,4,6\).
Its central gradient has norm below .746 at one and is zero
otherwise. The calculation uses \(|b^2\Phi|<.02\) by Taylor's
estimate and
\[
 (\log K)''=\frac{b^2\Phi''}{1+b^2\Phi}
              -\left(\frac{b^2\Phi'}{1+b^2\Phi}\right)^2 .
\]

Finally differentiate \(y=qI/(1-qH)\) and use
\[
 (L(r))''=2\left(\frac{(1+y^2)y'^2}{(1-y^2)^2}
                       +\frac{yy''}{1-y^2}\right).
\]
For \(\log K_{\rm aff}\) sum \(v''/v-(v'/v)^2\) over the factors
\(M,1-2M,M\pm u,1-M\pm u\), collecting the coefficients of
\(M'',u''\) first. The \(s\)-curvature is strictly negative for
this log and positive for the slope term, so checking the extended
range only needs \((\gamma,c)=(1,1/2)\). This proves (1).

## 3. Curvature after removing the slope term

We need two bounds on \(D=\Gamma-\sqrt2 B\).
\[
 \|\nabla^2 D\|<70,\qquad D_{ZZ}<-8.                         \tag{2}
\]
We prove them for even \(14\le n\le196\) on \(\rho\le.09R\)
and for **both** parities \(n\ge197\) on \(\rho\le.0022\).
In the latter case we get \(D_{ZZ}<-10\).

Write
\[
 \alpha=[3-2m/(1-m)-2m/(1-2m)]/b,\quad
 c_0=q^2(m^{-2}+(1-m)^{-2}),\qquad
 B=\alpha H-c_0s^2/3+\Delta .
\]
Here \(0<\alpha<7.51,\ c_0<12\). The
[finite moment estimates](hessian_symmetry.md#tilt-curvature-across-the-upper-angular-region)
and [high-order estimates](../../../PHASE_COUNTS.md#curvature-estimate-for-the-log-ratio)
give \(|H|\le T R^2,\ |I|\le.65R,\ |I-s/\sqrt3|\le A R^2\)
on the complex ball, with \((T,A)=(14,3)\) and \((6,1.81)\)
respectively. We obtain
\[
 \frac{|\Delta|}{R^2}
 \le 5T^2R^2 + 12 A(1.156+A R)R
       +24 b T R^2(.65)^2 + 144 b^2(.65)^4R^2 .
\]
Indeed the radial logarithms cost \(5|H|^2\) beyond the linear
term as in the finite estimate. The second summand handles
\(c_0|I^2-s^2/3|\). In the quadratic tilt term the change from
\(m\) to \(M\) in the coefficient is bounded by
\(2(11.25)b|H|/(1-.0001)^3\), since \(c_0\le11.25\) and each
relative change is below .0001. The last summand bounds the
remaining series of the two tilt logarithms using
\(|\log(1-z)+z|\le |z|^2\) for \(|z|\le1/2\).
Thus \(|\Delta|/R^2<1.3,.15\) respectively.

### Even orders from 14 to 196

The [finite angular proof](../../../FINITE_WIDE.md#4-curvature-at-degrees-16-through-199)
gives \(\|\nabla^2\Gamma\|<35,\ \Gamma_{ZZ}<-30\)
through its target radii, since \(32.4-2.35>30\).
At even orders the gradient vanishes at zero. Hence
\(\Gamma\le-3.425\rho^2\), so the band lies inside \(.09R\).

Reflection negates \((s,Z)\) and preserves \(H,\Delta\).
The linear part of \(I\) is \(s/\sqrt3\), so \(\Delta\)
vanishes through degree three. The degree-two recurrence in
Section 2 bounds \(\|\nabla^2 H(0)\|<.36\) by the maximum
absolute row sum. The radial Cauchy and polarization argument
of the same finite proof now gives
\[
 U=\sum_{j\ge4} j(j-1)(.09)^{j-2},\qquad
 \|\nabla^2H\|\le.36+14U,\qquad
 \|\nabla^2\Delta\|\le1.3U .
\]
With \(C=7.51(.36+14U)+1.3U\) this yields (2) since
\(35+\sqrt2(8+C)<70\) and \(30-\sqrt2 C>8\).

### All orders from 197

Use the [quadratic approximations](../../../THRESHOLD_OVERLAP.md#4-a-holomorphic-estimate-modulo-quadratic-polynomials)
there denoted by \(T_q,S_q\). In our notation
\[
 \Gamma=\alpha H-S_*,\quad
 |H-T_q|\le.33R^2,\qquad |S_*-S_q|\le.45R^2 .
\]
The quadratic \(S_q=(3\langle F_0^2\rangle+2\langle v_0^2\rangle+
\langle j_0^2\rangle)/2\) has Hessian norm at most 30, and
\((S_q)_{ZZ}=30\) since the resonant parts are \(Z\eta,-3Z\eta,3Z\eta\).
For clarity, \(\|\nabla^2 T_q\|<4\) follows directly from its
displayed four terms there. On a real unit direction,
\(\|g_0/\sqrt d\|_2\le1/\sqrt3,\ \|t_0\|_2\le1/\sqrt6\),
the latter by the Legendre gap. The displayed \(D_q\) satisfies
\[
 \|D_q\|_1\le (2+9\cdot1.334+9\cdot.667)/2+.578\cdot4.34<12.6
\]
using \(\|\sqrt d (U_0)_\theta\|_\infty<4.34\) from its linear
formula. Thus the absolute quadratic coefficient in \(T_q\) is
bounded by
\[
 1.28/(3\cdot.9999)+.29\cdot.4\cdot.75\cdot12.6+1/\sqrt6<2 .
\]
Here .29 bounds \(\|w-1\|_2\) and .75 is the cited inverse norm.

At \(\rho/R\le.44\) the [disk derivative estimate](../../../OVERLAP_SLOPE.md#1-a-second-derivative-estimate-away-from-the-center)
costs at most 4.44 times each normalized complex bound. In
\[
 D=(1-\sqrt2)\alpha H-S_*+\sqrt2 c_0 s^2/3-\sqrt2\Delta
\]
the Hessian apart from \(-S_q+\sqrt2 c_0s^2/3\) thus has norm
at most
\[
 .415\cdot7.51(4+.33\cdot4.44)
        +(.45+1.415\cdot.15)4.44<20 .
\]
This proves both claims of (2) with \(D_{ZZ}<-10\).

## 4. Excluding all asymmetric critical points

At odd order reflection preserves \(Z\) and negates \(s\).
Since \(J_{ss}>0\) throughout each real disk, \(J_s=0\) requires
\(s=0\). At even order reflection negates both coordinates, so
the origin is stationary. Through order 12 the map
\((J_s,-J_Z)\) is strictly monotone on the disk since the
symmetric part of its derivative is positive definite by (1).
Thus no second stationary point exists there.

For the higher even orders consider any stationary point in the
band. It lies in the disks of (2), with \(\rho\le.0022\).
We have \(\nabla D(0)=0\) by reflection. Also
\[
 |r_s|>1.09,\quad |r_Z|\le20\rho,\quad
 |r+2qs/\sqrt3|\le10\rho^2,\quad |L'(r)|\ge.49|r| .
\]
Since \(b^2D_s+L'(r)r_s=0\), we get
\[
 |r|\le2b^2\cdot70\rho,\qquad |s|<.044\rho
\]
if \(\rho>0\). In particular \(|Z|>.999\rho\).
Project the stationary equation onto the direction
\((-r_Z/r_s,1)\) tangent to the ratio level. It gives
\(D_Z=(r_Z/r_s)D_s\). Integrate the \(Z\)-row of the Hessian
of \(D\) on the segment from zero. By (2),
\[
 8|Z|\le |D_Z|+70|s|
   \le 70\big(|r_Z/r_s|\rho+|s|\big)
   \le 2\cdot70\cdot.044\rho ,
\]
a contradiction. This removes the asymmetric possibility even
where the slope term may have substantial mixed curvature.

## 5. Locating the odd-order saddle

For odd \(n\) put \(g=\Gamma_Z(0)>0\) by the
[first variation](../../../BRANCH_TOPOLOGY.md#the-sign-at-all-odd-orders).
On \(s=0\), \(r=0\) identically, and the critical equation becomes
\[
             D_Z(0,Z)=0,\qquad D_Z(0,0)=-(\sqrt2-1)g .
\]
Any negative-\(Z\) solution on this segment has positive sign.
Indeed reflection forces an affine point there to be constant,
hence the seed. The initial sign follows from \(P_l'''(-1)<0\)
and the positive normalization of the resonant coefficient.
At each root below, \(J_{ZZ}=b^2D_{ZZ}<0<J_{ss}\).

**Through order 11.** By (1) the axial equation is strictly
decreasing and has one root \(Z=-v\) with
\[
 (\sqrt2-1)g/60<v<(\sqrt2-1)g/20<r_0 .
\]
The checker verifies \((\sqrt2-1)g^2/60>10^{-5}\).
Since \(\Gamma(0,-v)\le-gv\) by angular concavity, the saddle
is outside the band. In volume coordinates use the concavity
of \(\Phi\) and \(\Gamma\le\Phi\).

**Orders 13 through 195.** Use the individual target radii
\(.0028,.0022,.0019\) of the finite angular proof at \(13\),
\(15,17,19\), and the remaining odd orders respectively.
The checker proves \(D_{ZZ}<0\) on the entire corresponding
axis segment. It then encloses \(0<C_-\le-D_{ZZ}\le C_+\)
on \(|Z|\le.00082\). Write
\[
 v_-=(\sqrt2-1)g/C_+,\qquad v_+=(\sqrt2-1)g/C_- .
\]
At every order checked \(v_+<.00082\), so there is a unique root
\(Z=-v,\ v_-\le v\le v_+\). For example at 13 the enclosure is
\(.0004279<v<.0004407\), and at 15 it is
\(.0003218<v<.0003314\).
The exact tests are \(gv_->10^{-5}\) at 13 and
\(gv_++17.5v_+^2<10^{-5}\) thereafter. These decide membership
by \(-35<\Gamma_{ZZ}<-30\).

For these tests take the phase recurrence at zero tilt through
degree four at orders 13 to 19 and degree three thereafter.
For \(H,\Gamma\) use the complex bounds \(M R^2\) with
\(M=14,100\) respectively. The error for derivative \(j\le2\)
at radius \(r_1\) after degree \(d\) is at most
\[
 M R^{2-j}\left(\frac{d}{dx}\right)^j
             \frac{x^{d+1}}{1-x},\qquad x=r_1/R .
\]
For \(\Gamma_{ZZ}\) use this at degree four on the inner segment
and the cited drift bound 2.35 in the other tests. With \(I=0\),
compute \(B_{ZZ}\) by the chain rule on
\(b^{-2}\log(8M^3(1-2M)(1-M)^2/K_n)\)
where \(M=m(1+bH)\).

**From order 197.** By (2) the axial derivative is strictly
decreasing with \(D_{ZZ}<-10\).
The [central gradient bound](../../../THRESHOLD_OVERLAP.md#5-radial-transversality-and-topology)
gives \(0<g<.000062\). Thus \(0<v<.000003\).
The [angular Hessian estimate](../../../OVERLAP_SLOPE.md#1-a-second-derivative-estimate-away-from-the-center)
gives \(\|\nabla^2\Gamma\|<160\), so
\(\Gamma(0,-v)\ge-.000062v-80v^2>-10^{-5}\).
This finishes the count.

## Replay

Run from the problem directory with python-flint 0.6.0 and
assertions enabled.

~~~sh
python3 -B research/detached/general/tilt_direct.py
~~~

The calculation uses rational polynomial recurrences and 160-bit
Arb enclosures. It checks that the optional moment output reproduces
the original angular and slope series on sample rays. It relies on
the cited disk, capture and analytic estimates. This is a written
and computer-assisted proof outside Lean.
