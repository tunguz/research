# Order three · Exact counts on a strip 22 times wider in log K

Use ordered axes on \([-1,1]\), \(\Lambda=-1, c=1\). Put
\[
 b=5/59,\quad m=18/59,\quad K_3=8m^3(1-m)^2(1-2m),\quad
 r=.0022,\quad \varepsilon=b^2 r=11/696200,\qquad
 L=K_3\exp(-\varepsilon).
\]

**Theorem.** The entire completed order-three space over \(K\ge L\)
is one disk with a single critical point of \(K\), the previously
identified maximum. The [angular table](THREE_GLOBAL.md) and the
[prescribed slope counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
hold with this lower endpoint. In particular, for \(L\le K<K_3\)
the two affine points cut each completed circle into one open arc
of each sign. Every profile here belongs to a component meeting
Kerr in closure. The [later angular proof](research/detached/order_three/README.md)
extends the free-ratio table to every positive level. The prescribed
slope result here retains the cutoff \(L\).

The main changes from [the previous proof](THREE_VOLUME.md)
are a smaller shift of the mean, a sharper flux estimate and a
chart using the actual first and sixth warp coefficients throughout.

## 1. The shifted Jacobi estimate

Use the notation of [the volume proof](THREE_VOLUME.md#1-shifted-starting-estimate).
All averages here use volume measure \(dx/2\), including averages
of functions of the phase variable \(X\). Write
\[
 \begin{aligned}
 E&=(G/m-1)/b,\quad e=bE,\quad H_0=\langle E\rangle,\quad
 T=b H_0,\quad k=\log(K/K_3),\\
 \alpha&=2(1-m),\quad \beta=2(1-2m),\quad
 c_b=(5+4b)/((2+b)(1+2b)),\quad E_*=3c_b,\\
 f&=\log(1+e),\qquad u=\log(G^2P/(m^3\alpha)),\quad
 v=u-3f,\quad \zeta=3f-2u,\quad j=\zeta+k,\\
 F&=f/b,\quad U=u/b,\quad R(y)=\exp(y)-1-y,\quad
 S_0=3R(f)+2R(v)+R(\zeta).
 \end{aligned}
\]
Replace the old shift by \(s=.32r=.000704\) and take
\(\sigma^2=H_0+s\). By the [mean identities](FIVE_JACOBI.md#1-variables-and-preliminary-estimates),
\(H_0\ge-r/E_*\), so \(|H_0|\le\sigma^2\) since \(2r/E_*<s\).
Also \(\langle e^j\rangle=1-4m bH_0/\beta<1.01\), giving
\[
 \langle S_0\rangle=E_* b^2H_0-(1-e^{-k})\langle e^j\rangle
 \le E_* b^2\sigma^2
\]
because \(1.01^2 r<E_*s\). The flux satisfies
\[
 \langle |D_u|\rangle\le(6-4m/\alpha)b^2 H_0+2\beta\varepsilon
 \le 5.13 b^2\sigma^2
\]
since \(2\beta r<(6-4m/\alpha)s\), with \(D_u=(Qu')'+2bu\).
Thus both bounds survive the smaller shift. By arithmetic-geometric
mean, \(S_0\ge3 e^2/(1+e)\) and
\(S_0\ge4\exp(u/4)+2\exp(-u/2)-6\). Consequently
\[
 \langle|E-F|\rangle\le c_b b\sigma^2,\qquad
 \langle|E|\rangle\le\sqrt{c_b/(1-b)}\,\sigma<1.6\sigma .
\]
Here we used \(0\le e-f\le e^2/(1+e)\) and
\(1+T<1/(1-b)\).

The two matrix blocks of [the order-three test](THREE_JACOBI.md)
apply without changes to the matrices. Indeed the [verifier](three_wide.py)
rechecks the angular-dependent length and polynomial prerequisites
of [the original algebra](verify_order_higher.py) at the smaller
rational value \(K_3(1-1/60000)\). The upper phase bound uses
\(a=1-bc_b\) and the inverse mean loss \(\varepsilon\) as in
the [shifted argument](FIVE_JACOBI.md#1-variables-and-preliminary-estimates),
with \((1-b)[(1-a)(32/(3\pi^2)-1)/(1+\sqrt a)^2+
\varepsilon/(1-a)]/b<.06\). In particular \(u<5.1b<1\), so
the cubic exponential lower estimate gives \(S_0\ge11u^2/32\)
and \(\|U\|_2<4.38\sigma\).

For \((A,B)=(1.55,1.28)\) and later \((1.09,1.05)\), the
[pointwise estimate](ONE_WIDE.md#2-two-bounds-from-entropy) gives
\(\|E\|_2^2\le Bc_b\sigma^2\) if \(\exp(u)\le A\).
The verifier checks \(B^2>A\) and positivity of
\(B(Y^2-A)^2-3A^2(Y-1)^2(Y-B)\) on \([B,\infty)\)
by exact root counting. The first pair applies immediately.

The slack .002 in the lower phase block dominates
\(120(1.01)^2\varepsilon\). In the upper block, using
\(60<j_*<120\), the reserve is at least
\[
 36E_*b^2(\sigma^2-d),\qquad
 d=s+84(1.01)^2 r/(36E_*)<.04^2 .
\]
We may assume \(\sigma\ge.04\) to prove \(\sigma<.105\).
Then the reserve is positive. Let \(\eta=\sqrt{13}P_6(X)\),
\(N=10329600/1467389\), \(L_*=N/(36E_*\sqrt{13}b)\), and
\(y=1/L_*-\sqrt{13}c_b b\). The same nodal argument gives
\[
 \sigma^2\le L_*\langle\eta E\rangle+d,\qquad
 \langle\eta F\rangle\ge y\sigma^2-d/L_* .
\]
Repeat [the shifted updates](THREE_VOLUME.md#1-shifted-starting-estimate)
with this \(d\). For clarity, use
\(B_0(a)=(a+\sqrt{a^2+4d})/2\) in the Cauchy steps. Start with
\(z=B_0(L_*\sqrt{13c_b/(1-b)})\), set
\(q=(1-b)(z+\sqrt{4c_b(1/12+.4bz)})\) at each step and use
\[
 z\gets B_0\left(L_*\sqrt{c_b\left(
 \frac{1+qz}{\max(.70,1-qz)}+13\cdot1.6 b z\right)}\right).
\]
The centered kernel estimate uses only \(|T|\le b\sigma^2\)
and the bounds on \(\langle e^2/(1+e)\rangle,\langle |E|\rangle\).
Ten steps give \(z<.205\).

In the [dual updates](THREE_JACOBI.md#a-single-test-for-the-high-mode)
recompute \(q\) and put \(h_-=1-qz, M=(1+qz)/h_-\). Replace
the bounds on the phase drift and the flux moment by
\[
 G_*=\sqrt{2M^3/3}\,
 \frac{\sqrt{(1-b)^2\,1.28 c_b+q^2+2qz}}{h_-},\qquad
 u_*=\frac{5.13\sqrt{13}/h_-+4.38G_*\sqrt{42M}}{42-2/h_-}.
\]
These use the improved volume norm, flux and \(U\) bounds above.
Set \(w=y-.4u_*\), round \(c=E_* /(15w)\) up, and take
\(a=3bc\sqrt{13}, C=1+a/(3(1-a))\). The shift in the linear term
of the dual inequality gives the update
\[
 z\gets\sqrt{\frac{15Cc^2 M+30c d/L_*}{30cw-E_*}} .
\]
The rational code uses upper bounds on \(L_*\) in the Cauchy
steps, the corresponding lower bound on \(y\), and an independent
upper bound on \(1/L_*\) for the error. All denominators are
positive and ten dual steps give \(\sigma<.105\).

Finally \(u\) is concave in volume and
\(\langle u\rangle\le (3-2m/\alpha)T\). By the
[concave maximum estimate](ONE_WIDE.md#2-two-bounds-from-entropy),
\[
 \max u\le 3b(.105)^2+\sqrt3\cdot4.38b(.105)<\log(1.09).
\]
The second pointwise comparison now gives \(\|E\|_2<1.52\sigma\).

## 2. The centered warp bound

Take the actual coefficients \(x_1=E_1,z_6=E_6\) of \(E\) in the
orthonormal Legendre basis and put \(E_c=E-H_0\).
Use the [complementary equations and cubic expansion](THREE_VOLUME.md#2-two-exact-equations-for-the-coefficients).
In the unrestricted centered-input row the simultaneous
[Dirichlet estimate](ALL_ATTACHMENT.md#2-volume-coordinate-operators-with-linear-growth)
at index six improves the bounds for \(\mathcal F,\mathcal T,\mathcal H\)
to \(3.24,4.02,.86\), respectively. In particular
\(3.24(1.52)(.105)+3.5(.105)^2<1\), so the mode normalization
is valid. Keep every other row of the order-three table.

Repeat [the subdivision](THREE_VOLUME.md#5-independent-volume-entropy-test-and-subdivision)
in \((\sigma,|x_1|,|z_6|)\) on \([0,.105]\times[0,.16]^2\).
Use the new unrestricted bounds, \(1.52\sigma\) as initial norm,
\(s=.000704\) for the constant term on the right of (7) there,
and 4.38 instead of 7.3 in the flux error of §5 there. The
remaining coefficients are unchanged. For each cell use the same
16 complementary updates, accepting a cell as soon as its upper
bound on \(\|E_c\|_2\) is at most .055. The directed integer
test has 347 leaves. Of these, 30 contradict the starting norm,
30 give this centered bound, 158 fail the compatibility inequality,
and 129 fail the volume entropy test. Thus
\[
 \rho=\sqrt{x_1^2+z_6^2}\le\|E_c\|_2\le.055 .
\]

## 3. A chart using the first and sixth coefficients

In the notation of [the volume equations](THREE_VOLUME.md#2-two-exact-equations-for-the-coefficients),
write \(E=H_0+x_1\phi_1+z_6\phi_6+C\), \(W=p+V\). Prescribe
complex \(x_1,z_6\) with \(|x_1|^2+|z_6|^2<R^2\) where
\(R=.115\). On the product of balls
\(\|C\|_2<B=.045,\ \|V\|_3<V_*=.385\), put
\[
 H_0=-\mathcal H(E_c,W),\quad D=1+b(EW,p)_3,\quad
 V^+=\mathcal F(E,W),\qquad C^+=(z_6/D)\mathcal T(E,W).
\]
Here the pairings with the real basis are extended linearly.
Write \(N_*=\sqrt{R^2+B^2}\). The table gives
\[
 |H_0|\le .04627R+.381B+(.4R+.86B)V_*<.056,\qquad
 |D|\ge1-b(.056+\sqrt{13/2}\,N_*\sqrt{1+V_*^2})>.966.
\]
The update bounds are
\[
 \begin{aligned}
 \|V^+\|_3&\le R\sqrt{(1.246+1.14V_*)^2+(.161+.64V_*)^2}
       +(1.05+3.24V_*)B+3.5(.056)V_*<V_*,\\
 .966\|C^+\|_2&\le |z_6|\left[
 (.936+1.55V_*)|x_1|+(.566+.56V_*)|z_6|
 +(1.1+4.02V_*)B+3.5(.056)V_*\right]<.966B.
 \end{aligned}
\]
The last inequality uses 300 equal subintervals for \(|z_6|/R\),
with the lower endpoint bounding \(|x_1|\) from above.
Thus [the fixed point and regularity proof](ALL_ATTACHMENT.md#3-a-holomorphic-chart-at-each-order)
applies with these radii. In particular the holomorphic fixed
point agrees with the germ, gives simple axes and a regular
mode of order three on real parameters, and gives a resonance
exactly at \(z_6=0\). For positivity and complex bounds use
[the derivative argument](EVEN_DISK.md#2-complex-bounds) with
\(j=6,\ H_*=.056,\ d_*=.966\), and \(N_*,V_*,R\) here. The
verifier tests the affine inequality for \(b\|E\|_\infty\)
at .48 and substitutes the derivative bounds in the conserved
expression. It gives \(b\|E\|_\infty<.48\) and
\[
 |\Phi|<10^8,\qquad |J|<1,\qquad
 \Phi=(K/K_3-1)/b^2,\quad J=\log(k_R/k_L).
\]
Here \(k_R,k_L\) are the positive inward slopes on real profiles.
As in the cited construction, positivity of \(K\) and \(P\) on
the real chart follows by excluding a zero angular constant.

Every real candidate of §2 is this fixed point. Indeed with
\(a=3.24(.055)+3.5(.105)^2\), its normalized mode satisfies
\(\|V\|_3\le a/\sqrt{1-a^2}<V_*\). We already have
\(\|E_c\|_2\le.055,\ |H_0|<.105^2\), so the denominator bound
holds and
\[
 .966\|C\|_2\le.055\left[4.02(.055)\sqrt{1+V_*^2}
        +3.5(.105)^2 V_*\right]<.966B .
\]
This includes divided modes at the affine marks.

## 4. Exclusion and curvature

Use [the actual-coordinate recurrence](EVEN_DISK.md#3-negative-mean-and-second-reduction)
with \(j=6, c=36\) and \((x_1,z_6)=(t\lambda/\sqrt3,\lambda/\sqrt{13})\).
The [same polynomial solver](even_disk_jets.py) checks both
undivided equations and both axis evaluations at \(t=0,\ldots,36\).
Interpolate the homogeneous terms through degree 36 in these
coordinates. Reflection changes the sign of \(x_1\) alone.
The angular polynomial is even in this variable and the slope
polynomial odd. The leading tests give
\[
 \Phi_1=a z_6,\quad 0<a<.304,\quad
 -\Phi_2=t_1 x_1^2+t_6 z_6^2,\quad
 4.26<t_1<t_6-12,\quad t_6<17,\qquad J_1=-2(1-b)x_1/\sqrt3 .
\]

For either function let \(a_i\) be the sum of the absolute
normalized coefficients at degree \(i\), rounded up.
The sum of \(a_i R^i\) through degree 36 is below 1 for each.
By Schwarz on complex lines the tails are bounded by
\(M(\rho/R)^{37}\) with \(M=10^8+1,2\), respectively. Completing
the square in \(z_6\) gives
\[
 \Phi\le .304^2/48-4.26\rho^2+
       \sum_{i=3}^{36}a_i\rho^i+M(\rho/R)^{37}.
\]
The right side is convex in \(\rho^2\) and below \(-r\) at
.04 and .055. The superlevel therefore lies in \(\rho<.04\),
since \((\exp(-\varepsilon)-1)/b^2>-r\).

At \(y=.04\), the Hessian variation from the origin is bounded by
\[
 \sum_{i=3}^{36}i(i-1)a_i y^{i-2}
 +2M((y+.002)/R)^{37}/.002^2
\]
by Cauchy on complex lines. For \(\Phi\) this is below 1. For
\(J\) even after adding \(2a_2\) it is below .2. Thus
\[
 7I<-D^2\Phi<35I,\qquad \|D^2J\|<.2,\qquad |\nabla J|>1.
\]
Strict concavity, the boundary exclusion and the actual warp
coordinates give the disk and its regular ovals. The maximum
is the one in [the earlier theorem](THREE_GLOBAL.md).
For levels below resonance each oval meets \(z_6=0\) twice.
The first-axis sign is opposite to the sign of \(z_6\), since
\(P_6'''(-1)<0\). The normal turns at speed at least
\(7/(.304+35y)>.2\). The direction of \(\nabla J\) has zero
winding and turns more slowly, so there are exactly two simple
slope extrema. [The transverse sign proof](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
gives the stated ratio counts.

## Replay and scope

Run with assertions enabled, python-flint, SymPy and a C++17 compiler.

~~~sh
python3 -B five_jacobi.py --order 3 --jobs 4
python3 -B three_operators.py
python3 -B all_attachment.py
python3 -B three_wide.py
~~~

The [new replay](three_wide_replay.txt) uses the original
[Jacobi matrices](three_jacobi_replay.txt). The new volume
chart, interval and Taylor estimates and counting argument
are outside Lean.
