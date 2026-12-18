# Order-zero attachment from a larger warp disk

The [radial derivative argument](research/detached/zero_radial.md)
now proves angular regularity throughout this disk away from its
center and gives [both counting tables](research/detached/zero_band.md)
down to \(99K_0/100\).

Use ordered axes, \(\Lambda=-1,\ c=1\) and uniform averages on
\([-1,1]\). The coordinate change to \([0,1]\) preserves those
averages. The slope difference scales by a fixed positive factor.

**Theorem.** Every regular non-affine order-zero profile with
\[
                 \operatorname{sd}(G)\le\frac{3}{98}
\]
has a path to Kerr preserving the difference of the two inward
slopes of \(Q\). The angular constant stays positive and may vary.
The sign of \(W=G'''/G\) stays fixed up to the affine endpoint.
There is no lower bound on either slope or the angular constant
in the hypothesis. This more than doubles the
[previous threshold](ZERO_ATTACHMENT.md) \(3/200\).

In particular, each of the following suffices for attachment.

* \(\max G-\min G\le.0734\) in either orientation.
* \(\max G-\min G\le.0805\) when the orientation with \(W>0\)
  has \(k_L\ge k_R\).

In the notation on \([0,1]\) of the [tilted range test](ZERO_RANGE.md),
every detached order-zero profile would have to satisfy for all \(u\)
\[
 \frac9{9604}<
 \frac{2ua-u^2}{3}+
 \min\left\{
 \frac{3749}{21600} R_u^2,\quad
 \frac{7793}{54000} R_u^2-\frac3{40}(a-u)R_u
 \right\},
 \quad a=(k_L-k_R)/2,\quad
 R_u=\operatorname{osc}(G-u(2x-1)).
\]
These consequences use the existing variance inequality with the
new threshold. The theorem leaves detachment at larger variance open.

## 1. Coordinates and the two tasks

Retain the [Legendre equations](ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients).
Here \(A=1-x^2,\ b=5/14,\ m=3/14,\ q=9/14\),
\(G=m(1+bE),\ Q=bAH,\ H=1-qh+\nu_N\). Write
\[
 \begin{aligned}
 E&=h+N,\qquad N=sp_1+zp_3+X,\qquad X\perp1,p_1,p_3,\\
 (A\nu_N)''&=2qN,\qquad
 w=p+v,\quad p=p_{33}=\sqrt{35}/4,\quad v\perp_3 p .
 \end{aligned}
\]
The weighted norms are \(\|f\|_j^2=\langle A^j|f|^2\rangle\),
omitting the subscript at zero. On order-zero solutions the mode
\(W\) has constant sign so one can always normalize it to \(w\).
With \(F,T,D,R_i\) the bilinear maps there, set
\[
 \begin{aligned}
 h&=-D(N,w),& d&=1+b(R_3-D)(N,v),\\
 v^+&=F(N,w)+hF(1,v),&
 X^+&=\frac z d \left(T(N,w)+hT(1,v)\right).
 \end{aligned}                                                    \tag{1}
\]
The first row and the mode equation hold before division by \(d\).

Put \(n_*=2/5\). The hypothesis means \(\|N\|\le n_*\) because
\(mbn_*=3/98\). We prove two assertions.

1. All such solutions lie in explicit products of balls for the
   unknown components \(X,v\). This step needs a bound for the
   unknown mean even in the presence of a small slope.
2. On each product, the complex fixed point map (1) is strictly
   invariant for a polydisk in \((s,z)\) centered at zero. Together
   the polydisks include \(|s|^2+|z|^2\le (2/5)^2\). For real
   parameters the fixed point gives an admissible solution up to
   the affine locus. Shrinking \(z\) to zero at fixed \(s\) gives
   the required path.

## 2. A mean bound independent of the smallest slope

As in the [ground mode test](ZERO_ATTACHMENT.md#4-capturing-every-order-zero-profile-of-small-variance),
use the trial \(H^{-3/2}p\) in the nonnegative form for an actual
order-zero profile. Since \(D(N,p)=\langle A^3 p^2N\rangle\),
\[
 h\le -D(N,p)+\frac38\langle A^4p^2(H')^2/H\rangle,\qquad
 |D(N,p)|\le.8\|X\| .                                             \tag{2}
\]
The following integration by parts avoids maximal averages. Set
\[
 J=\langle A^6(H')^4/H^2\rangle,\qquad
 Bf=Af''-4xf'=A^{-1}(A^2f')'.
\]
The vanishing boundary factors and the identity
\(BH=B\nu_N=2(qN+\nu_N)\) give
\[
 J=\left\langle (A^6(H')^3)'/H\right\rangle
 =6\langle A^5 (H')^2(qN+\nu_N)/H\rangle.
\]
Hence \(J^{1/2}\le6\|qN+\nu_N\|_4\le6q\|N\|\).
For the last inequality use \(\|\cdot\|_4\le\|\cdot\|_1\) and
\(\|B\nu_N\|_1\le\|(B-2)\nu_N\|_1\), since
\(\langle A\nu_N B\nu_N\rangle=-\langle A^2(\nu_N')^2\rangle\).
Cauchy–Schwarz with \(\|Ap^2\|<1.598\) gives
\[
               h\le(.8+(3/8)6q\cdot1.598)n_*<3.112 n_*.
\]
Now \(H\ge1-qh-.372n_*>0\) by the centered Dirichlet estimate.
With any current upper bound \(h_+\) from this step we may use
\[
 h\le -D(N,p)+\delta,\qquad
 \delta=\frac{3(.743 n_*)^2}{8(1-qh_+-.372n_*)}.                 \tag{3}
\]
This follows from (2) and
\(\|\sqrt A\,\nu_N'\|_\infty\le.743n_*\).
The verifier takes eight updates of \(h_+\) with the minimum of
its current value and \(.8C+\delta\), using any upper bound \(C\)
on \(\|X\|\), and then recomputes \(\delta\).

## 3. Isolating the first mode coefficient

Write \(c_i=i(i+1)-6,\ g_i=c_i-6,\ k_{i3}^2=(i+3)!/(i-3)!\).
The two diagonal operators on \(v\) in (1) have positive decreasing
multipliers
\[
 \alpha_i=(c_iq+6b)/g_i,\qquad
 \beta_i=\sqrt{720}c_i/(k_{i3}g_i),\quad i\ge4 .
\]
For arbitrary second input \(y\) we will use
\[
 |F_4(N,y)|\le1.35\|N\|\|y\|_3,\quad
 \|F_{\ge5}(N,y)\|_3\le1.06\|N\|\|y\|_3,\quad
 \|F_{\ge8}(N,y)\|_3\le.67\|N\|\|y\|_3.                           \tag{4}
\]
For the two Dirichlet terms of \(F_{\ge i}\), the original
[operator bounds](ZERO_ATTACHMENT.md#bounds-for-the-bilinear-maps)
can be combined in quadrature. Indeed at each interior point the
representing kernels on centered inputs for \(\nu_N,\sqrt A\nu_N'\)
are orthogonal, with norms bounded by \(.372,.743\). Thus
\[
 |\nu_N/.372|^2+A|\nu_N'/.743|^2\le\|N\|^2 .
\]
Multiply by \(A^3|y|^2\), integrate and use Bessel in weights 3
and 2 on \(\nu_N y,\ A\nu_N'y\), respectively. Cauchy–Schwarz
bounds the combined constant by
\[
 \sqrt{(.372c_i/g_i)^2+4(.743)^2 c_i/g_i^2}.
\]
For the \(R_i\) term add the original bound with squared constant
\(\sum_{\ell\ge i}(6b)^2(2\ell+1)/(2g_\ell^2)\), using
\(5/150^2\) above 150. For the single row 4 use
\(\|A^{3/2}p_{43}\|_\infty<1.45\) and add \(1.45(6b)/g_4\).
This proves (4).

The diagonal entry of row 4 admits a cancellation with the mean.
At \(\alpha_4=39/28\) one has
\[
 \left| F_4(N,p_{43})-\alpha_4D(N,p)\right|\le.75\|X\|.           \tag{5}
\]
Only input degrees \(2,4,6,8\) contribute by the degree restrictions
in §4 and parity. The verifier sums the **squares of the signed
differences** of the two exact coefficients, including the
normalizations, and gets a result strictly below \(.75^2\).

For an actual solution set \(y=|v_4|,\ r=\|v_{\ge5}\|_3\).
Move the row-4 diagonal entry to the left. By (3) and (5) its
left multiplier is at least \(1-.75 C-1.4\delta\). On the rest
of the output move only \(hF(1,v)\) to the left and use
\(\alpha_5<.98\). Hence
\[
 y\le a\sqrt{1+r^2},\qquad r\le e\sqrt{1+y^2},\qquad
 a=\frac{1.35 n_*}{1-.75 C-1.4\delta},\quad
 e=\frac{1.06 n_*}{1-.98h_+}.
\]
On each accepted box both denominators and \(1-a^2e^2\) are
strictly positive. Substitution gives the starting bounds
\(y^2\le a^2(1+e^2)/(1-a^2e^2)\) and
\(r^2\le e^2(1+a^2)/(1-a^2e^2)\).

## 4. Coefficient bounds and capture

In \(N,w\) keep the individual coefficients through degree 7
and one norm for all indices at least 8. Apply these same groupings
to \(T,F\) respectively. For each pair of input groups and each
output group, the verifier bounds the bilinear map as follows.

* For two tail inputs use the original constants
  \(2.05,1.74,1.24,.6\) for \(F,T,D,b(R_3-D)\) respectively.
* For all other pairs first include output degrees up to 16.
  Sum squared normalized tensor entries in each block, including
  all contributing inputs. The square root bounds the operator
  by Cauchy–Schwarz. For fixed \(i,k\) only \(j\le i+k\)
  contributes, and for fixed \(i,j\) only \(k\le i+j\).
  For the term with \(\nu_j'\), integrate by parts against
  \(A^3p_{i2}p_{k3}\) and use
  \(\nu_j=2qA p_j''/(\lambda_j(\lambda_j-2))\) for \(j\ge2\).
  After extracting the weight \(A^2\) the polynomial degree is at
  most \(i+k-2\). The other restrictions follow by polynomial
  degree in the displayed maps of the original calculation.
  This argument includes the scalar degree 3 and the special
  output at degree 2.
* For \(i\ge17\) there is no contribution if both inputs are
  single coefficients, since \(i\le j+k\). This follows by
  projecting the products against \(p_{i3}\) or \(p_{i2}\)
  in their respective weights. With one tail input add in
  quadrature the original output tail estimate
  \[
    \gamma(1.021\cdot.372+.118\cdot.743+b c_* C_2),
  \]
  with \((\gamma,c_*)=(1,6/294)\) for \(F\) and
  \((.006,1.021)\) for \(T\). The factor \(C_2\) for the product
  in weight 3 is \(\sqrt{2j+1}\) when \(j\) is fixed, and
  \(\sqrt{(2k+1)/2}\) when \(k\) is fixed.

For each closed rectangle of \((|s|,|z|)\) with lower corner
\((s_0,z_0)\), initialize every unknown group of \(X\) by
\(C=\sqrt{n_*^2-s_0^2-z_0^2}\). Use the bounds of §3 for \(v\).
For the input groups 1 and 3 of \(N\) use the rectangle's upper
corner. The first coefficient of \(w\) is 1. Write \(B_i\)
for the sum over pairs of current input bounds times the
corresponding tensor bound for map \(B\) on output group \(i\).
The scalar maps have just one group.

Every update retains the smaller of the old and new bounds.
Use the following steps 24 times, in the indicated order.

1. Bound \(h\) above by \(h_1=\min(h_+,D_{\rm bound})\) and
   bound each \(v\) group by \(F_i/(1-\alpha_i h_1)\), with
   the first index of a group used in the decreasing multiplier.
   This handles negative means of arbitrary size. Additionally
   bound the last group by
   \(.67n_*\sqrt{1+V^2}/(1-.75h_1)\) from (4) with
   \(V\ge\|v\|_3\). Update \(V\) by the Euclidean norm of
   the component bounds.
2. Recompute \(D_{\rm bound}\) as a bound for \(|h|\), and use
   \[
       d_*=1-\min(.6n_*V,\ [b(R_3-D)]_{\rm bound}).
   \]
   Verify \(d_*>0\). Thus (1) applies. For \(z_1\) the upper
   coordinate, bound each \(X\) group by
   \(z_1(T_i+\beta_iD_{\rm bound}v_{i,\rm bound})/d_*\),
   omitting the diagonal term at 2. For the last group starting
   at 8 use the whole \(v_{\ge8}\) norm.

## 5. From closed boxes to a path

The [verifier](zero_blocks.py) covers \([0,2/5]^2\) by recursive
bisection of both coordinates. It discards only rectangles with
\(s_0^2+z_0^2>n_*^2\). If a denominator or chart test fails at
any stage, the rectangle must be covered by the four children.
The [recorded run](zero_blocks_replay.txt) ends successfully with
104 accepted rectangles. Every arithmetic bound is computed
rationally or with positive integer upper bounds in units of
\(10^{-9}\). Subtractions in denominators give lower bounds.
Each square root rounds up. These tests include all boundary
points of the target disk.

On each accepted rectangle take the product of complex balls
for the unknown groups \(v,X\). Each radius starts strictly larger
than the corresponding capture bound of §4. For the parameters
use centered complex disks with radii equal to the **upper**
corner, including zero even if it lies outside the rectangle.
Estimate the entire right side of (1) by the same tensor
majorants with \(|h|\le D_{\rm bound}\),
\(|d|\ge1-[b(R_3-D)]_{\rm bound}>0\). In this step we use
neither the real mean bound nor the variance hypothesis.
Enlarge the proposed radii whenever necessary and test again.
The verifier accepts only a complete pass with no change, i.e.
strict containment of every updated ball. It also checks
\[
 |h|<.212,\quad \|N\|<.457,\quad \|v\|_3<.617,\quad
 |z|\|w\|_3/|d|<.467,\qquad \|\nu_E\|_\infty<.301 .
\]
The strict inequalities persist on slightly larger parameter
disks. By the [holomorphic fixed point argument](ZERO_ATTACHMENT.md#2-a-disk-in-the-first-and-third-coefficients)
there is a unique fixed point in each product depending holomorphically
on these parameters. The fixed points agree with the local sheet
at the origin and hence agree on all overlaps, which are connected.
That same argument gives the jet equations, continuity at the
axes and regularity, since \(1+\nu_E\) is bounded away from zero
and the Legendre tail converges uniformly. In particular all the
captured profiles belong to this chart.

For clarity, set \(M=\|E\|_\infty\). The third derivative identity
gives \(\|E'''\|_3\le\sqrt{720}\,|z|\|w\|_3(1+bM)/|d|\).
Use
\[
 \sum_{i\ge j}\frac{2i+1}{k_{i3}^2}
   =\frac{j(j+3)}{2k_{j3}^2}
\]
by telescoping. For the tail starting at 8 we may use the larger
sum starting at 7. Thus
\[
 M\le |h|+\sum_{i=1}^7\sqrt{2i+1}\,|E_i|
       +.409\,\frac{|z|\|w\|_3}{|d|}(1+bM).
\]
On each box the right side is strictly below 2.6 at \(M=2.6\).
Hence \(M<2.6<1/b\). Along real parameter paths \(G>0\),
\(Q>0\) in the interior and both axes are simple. The
[positivity and path argument](ZERO_ATTACHMENT.md#3-positivity-by-excluding-a-zero-angular-constant)
now applies. The conserved \(K\) cannot vanish, and is positive
at the seed, so \(P,K\) remain positive. At fixed \(s\), shrinking
\(z\) to zero reaches the regular order-zero resonance while
preserving the slope difference. This proves the theorem.

## Reproduction and scope

Run with Python assertions enabled and python-flint installed.

~~~sh
python3 -B zero_attachment.py
python3 -B zero_range.py
python3 -B zero_blocks.py
~~~

The new finite calculation uses the earlier bilinear definitions
and upper bounds. It requires no new floating-point interval sweep.
The proof, including the finite calculation, remains outside Lean.
It establishes attachment in the variance range and does not
give a full count at fixed angular constant.
