# Uniform transfer and strict phase derivatives on the long interval

Use the upper root \(m\), \(\gamma=\sqrt{3m-1}\),
\(\omega=\sqrt{25-35m}/2\) and \(t=\gamma s\) of
[the scaled core](SCALED_CORE.md). This note makes the two
[long-interval boundary problems](NEAR_EXTREMAL.md#the-two-boundary-problems)
quantitative at every \(0<K<32/729\). It includes the case where
\(\omega/\gamma\) tends to infinity.

**Consequences for actual profiles.** If \(n\gamma\ge10^{14}\),
there is a segment of scaled length \(T\ge n\gamma/4\), oriented
as in §1, on which the boundary problem below gives the unique local
transfer. At its incoming cut, the scaled derivative \(P\) is within
\(10^{-24}e^{-T}\) of the corresponding stable half-line value. At
the outgoing cut the scaled radial variable \(R\) is within
\(2\cdot10^{-16}e^{-T/2}\) of the affine exit with that same \(P\).
Moreover the lifted terminal angle is strictly increasing in the
length at fixed cut data and in the initial angle at fixed length.
The two scalar matching coordinates given by terminal angle and
initial \(P\) have nonsingular Jacobian with respect to length and
terminal \(P\).

These estimates control the **interior** part of the matching.
They do not show that the actual maps from the two regular axes to
the cuts are transverse. The bound \(n\gamma\ge10^{14}\) is also
nonuniform as \(K\) approaches \(32/729\). The numerical connectivity
threshold over all levels thus remains open.

## 1. Data and estimates

In the [proper-distance equations](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
write \(q=\sqrt Q,\ U=\log(G^2P_{\rm warp}),\
U_0=\log(2m^3(1-m))\), using \(P_{\rm warp}\) for the original
metric function. With \(\chi=\gamma^2\), set
\[
 f=\log(G/m)/\chi,\qquad u=(U-U_0)/\chi,\qquad
 V=\gamma f',\qquad P=u',\qquad R=2q'/q ,
\]
where primes are \(t\)-derivatives. Take
\[
 \Gamma=(g,w)=\chi^{-1}(Q G_{xx}/G,Q^{3/2}G_{xxx}/G),\qquad
 S=\begin{pmatrix}1&-5\gamma/(2\omega)\\0&10m/\omega\end{pmatrix},
 \qquad \xi=S^{-1}\Gamma .
\]
Write \(k=\omega/\gamma\) and \(e_\theta=(\cos\theta,-\sin\theta)\).
The reference \(R_c\) is either \(2\) or \(2\tanh t\). Prescribe
\[
 Y(0)=y_i,\qquad \xi(0)=z e_\theta,\qquad P(T)=\pi_e,
 \quad Y=R-R_c,\quad |y_i|,|z|,|\pi_e|\le a=10^{-25}.
\]
Here \(\pi_e\) is a terminal value, unrelated to the circle constant.
Write \(\varphi(T)\) for the clockwise lifted angle of
\(\xi(T)/z\), starting at \(\theta\) and extended by division at
\(z=0\). Use the Euclidean norm for the two-vector. For \(T\ge15\)
we prove
\[
 \begin{aligned}
 |\varphi(T)-\theta-kT|&<6,&
 |\partial_T\varphi(T)-k|&<10^{-9},&
 1/2000&<\partial_\theta\varphi(T)<2000,\\
 \left|\frac{\partial_{\pi_e}P(0)}{K_P(0,T)}-1\right|&<10^{-13},&
 |P(0)-P_s(0)|&<10^{-24}e^{-T},\\
 \left|\log\frac{q(T)}{q(0)}-\tfrac12\int_0^T R_c\,dt\right|
 &<2\cdot10^{-16}.
 \end{aligned}                                                     \tag{1}
\]
Here \(K_P(t,s)=\exp(-\int_t^s R_c/2)\) for \(s\ge t\).
\(P_s\) belongs to the solution with the same incoming data that
stays small on the positive half-line. For \(T\ge100\) the
outgoing comparison additionally gives
\[
 |R(T)-R_a(\pi_e)|<2\cdot10^{-16} e^{-T/2},\qquad
 |\partial_{\pi_e}R(T)-R_a'(\pi_e)|<10^{-10},\qquad
 .2<R_a'(\pi_e)<.43,                                                \tag{2}
\]
where \(R_a\) is the explicit affine exit in §5.

To see why the data cover actual profiles, take the interval of
[the scaled theorem](SCALED_CORE.md). In the one-sign case use
the whole interval and \(R_c=2\). For a crossing use the longer
half, oriented away from the zero, and \(R_c=2\tanh t\).
Then \(|Y|<10^{-30}\), and \(|f|,|u|,|V|,|P|<10^{-36}\) throughout.
The formulas in §2 give \(|g|<20\cdot10^{-36}\),
\(|w|<130\cdot10^{-36}\). Thus the stated cut bounds and the
uniqueness ball of §3 hold. At affine resonances the transported
direction is obtained from the nonzero divided mode, which obeys
the linear equation of §3 along the affine state.

## 2. Uniform coordinates on the energy shell

Put \(\alpha=2(1-m),\ \beta=2(1-2m),\ L=\alpha e^{\chi(u-3f)},\
J=\beta e^{\chi(3f-2u)}\),
\[
 H=(2G+L-2)/\chi,\quad Z=3V^2-3\gamma PV+\chi P^2,\quad
 A=(6G+L+J-4-2\chi^2 u)/\chi^2 .
\]
Use \(G=m e^{\chi f}\) throughout. The energy and mode formulas are
\[
 \begin{aligned}
 2u&=RP-Z-A,\\
 g&=H+\chi V^2-\gamma RV,\\
 w+2\gamma Rg&=(2G-4)V+\gamma LP+\gamma^4 V^3-\gamma^3 RV^2 .
 \end{aligned}                                                       \tag{3}
\]
For the last identity differentiate \(g\), use
\(w=\gamma g'-(\gamma R-\chi V)g\) and
\(\gamma V'=H-\gamma RV/2\). The resulting coefficient of \(V\)
at the reference state is \(2m-4\), separated from zero
independently of \(R\).

For complex \(|R|\le3,\ |g|,|w|,|P|\le h\le10^{-8}\)
these equations admit a unique solution in the closed polydisk
\(|u|,|V|,|f|\le10h\). To prove this use the right sides
\[
 \begin{aligned}
 u^+&=(RP-Z-A)/2,\\
 V^+&=(\gamma LP-w-2\gamma Rg+\gamma^4 V^3-\gamma^3 RV^2)/(4-2G),\\
 f^+&=\frac{\alpha u^+-\gamma RV^+-g+
            [H+(6-8m)f-\alpha u]+\chi V^2}{6-8m}.
 \end{aligned}
\]
On the larger old box of radius \(20h\), the three logarithmic
arguments before multiplication by \(\chi\) are bounded by
\(20h,80h,100h\). The remainder bound
\(|e^x-1-x|\le |x|^2\) for \(|x|\le1\) gives
\[
 |A|\le16400h^2,\quad |H+(6-8m)f-\alpha u|\le9000h^2,\quad
 |G-m|\le20h,\quad |L-\alpha|\le160h.
\]
Subtract the linear outputs \(RP/2,\ (\gamma\alpha P-w-2\gamma Rg)/(4-2m)\)
and the corresponding linear \(f^+\), of sizes at most \(1.5h,3h,6h\).
The errors are at most \(10000h^2,1000h^2,20000h^2\), respectively.
For \(V^+\) use \(|4-2G|>2\). Cauchy's estimate along each
sup-norm unit direction now bounds the derivative on the smaller
box by \(2000h<1\). This proves strict inclusion, uniqueness and
holomorphic dependence. The inverses agree on nested boxes by
uniqueness. In particular these are valid coordinates for the
small genuine states identified in §1.

## 3. Contraction with explicit kernels

Use the [scaled mode evolution](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval).
The exact equations in these coordinates are
\[
 \begin{aligned}
 Y'&=-R_cY+N_Y,\qquad
 N_Y=-Y^2/2+6m(e^{\chi f}-1)/\chi,\\
 P'&=R_cP/2+N_P,\qquad N_P=YP/2-Z,\\
 \xi'&=A_c\xi+D\xi,\qquad
 A_c=\begin{pmatrix}-1/2& k\\-k&-1/2\end{pmatrix}+(R_c-2)C,\\
 C&=\begin{pmatrix}1&-25\gamma/(4\omega)\\0&-3/2\end{pmatrix},
 \quad D=YC+S^{-1}
 \begin{pmatrix}-\gamma V&0\\-10(G-m)/\gamma&0\end{pmatrix} S .
 \end{aligned}
\]
The bounds \(\gamma^2\le1/2,\ 15/8\le\omega^2<4\)
give \(\|S\|\le5,\ \|S^{-1}\|\le2,\ \|C\|<4\).
The symmetric part of \(C\) has norm
\(1/4+\sqrt{25/16+(25\gamma/(8\omega))^2}<2.4\).
Since \(\int_0^\infty|R_c-2|\le2\log 2<1.4\), the propagator
of \(A_c\) has norm at most \(40e^{-(t-s)/2}\) for \(t\ge s\).
This follows by differentiating the squared norm after removing
the scalar decay. The fast rotation is skew-Hermitian.

Use pointwise norm \(j=\max(|Y|/10^6,|P|,\|\xi\|)\).
For \(j\le2\cdot10^{-20}\), §2 with \(h=5j\) gives
\[
 |N_Y|\le500 j,\qquad |N_P|\le10^6 j^2,\qquad \|D\|\le10^7 j .
\]
In fact for \(j_0=\max(|P|,\|\xi\|)\) one has
\(|f|,|u|,|V|\le50 j_0,\ |Z|\le10^4j_0^2\) and
\(|N_Y+Y^2/2|\le500j_0\) even with arbitrary \(|R|\le3\).
For \(j\le10^{-20}\), Cauchy on a line of radius \(j\) therefore
bounds the derivatives of \(N_Y,N_P,D,D\xi\) by
\(1000,4\cdot10^6 j,2\cdot10^7,4\cdot10^7 j\) respectively.

Solve \(Y,\xi\) forward from 0 and \(P\) backward from \(T\).
The forward \(Y\) propagator is bounded by \(4e^{-2(t-s)}\)
and \(K_P(t,s)\le2e^{-(s-t)}\) for \(s\ge t\), by the explicit
exponentials or hyperbolic cosines. On the interval with sup
norm \(j\le10^{-20}\) the integral operator has Lipschitz
constant below .01 by the three kernel integrals and the preceding
derivative bounds. For data of modulus at most \(2a\), allowing
arbitrary complex \(\xi(0)\) of norm at most \(2a\), its constant
part has norm at most \(80a\). This gives existence and uniqueness
there and holomorphic dependence on the data.

Set \(B=10^{-22}\), \(W(t)=e^{-t/2}+e^{-(T-t)}\).
The iterates starting at zero satisfy
\[
 j(t)\le B W(t),\qquad \|\xi(t)\|\le B e^{-t/2}.
\]
Indeed the three output bounds after division by \(W,W,e^{-t/2}\)
and the \(10^6\) factor for \(Y\) are at most
\[
 (8a+4\cdot500\cdot 2B/3)/10^6,\qquad
 4a+6\cdot10^6B^2,\qquad 80a+120\cdot10^7 B^2 .
\]
For the second use \(e^{-(s-t)}W(s)\le W(t)\) when \(s\ge t\).
Both quadratic convolutions use \(\int W\le3\).
The same proof works with the \(P\) integral up to infinity
and \(W=e^{-t/2}\), giving the stable solution. A bounded \(P\)
must obey that integral by backward propagation.

The normalized fundamental matrix
\(e^{(t-s)/2}\Pi(t,s)\) for \(A_c+D\) and its inverse both
have norm below 40, since the logarithmic norm estimate in
either direction is \(2.4\cdot1.4+3\cdot10^7 B<3.4\).
Integrating \(Y/2\) proves the assertion for \(q\) in (1).
Integrating the angular equation, with perturbation norm at most
\(4|R_c-2|+10^7j\), gives the first inequality in (1).
In particular for \(N\) zeros of \(w\) strictly between the cuts,
\[
                 |N\pi-\omega T/\gamma|<10 .
\]
Indeed \(w\) has the sign of the second coordinate of \(\xi\).
At a zero the clockwise crossing is positive by the original
matrix's lower left entry \(-10G/\gamma\) and positive diagonal
of \(S\). Thus the count differs from the net angle divided by
\(\pi\) by at most one, also for the divided mode.

## 4. Differentiating the matching equations

At fixed length the derivative of the solution in \(\pi_e\)
has pointwise norm \(j_{\rm var}(t)\le3e^{-(T-t)}\). Use this
weight in the linearized integral equation. Both forward
kernels improve, and the backward kernel cancels its exponential
against the weight, leaving the factor
\(2\cdot4\cdot10^6\int j\le24\cdot10^6 B\).
The inhomogeneous term has weighted norm at most 2. Applied to
the \(P\) row the resulting bound gives
\[
 |\partial_{\pi_e}P(0)-K_P(0,T)|\le72\cdot10^6 B e^{-T}.
\]
Here \(K_P(0,T)\ge e^{-T}\). Restrict the stable solution to
\([0,T]\) and take its terminal \(P_s(T)\), of modulus at most
\(B e^{-T/2}<a\) for \(T\ge15\). Uniqueness and integration of
the derivative in \(\pi_e\) give the estimate of \(P(0)-P_s(0)\).

For real data in the radius \(a\) box, Cauchy on the larger
data domain gives \(j_{\partial_\theta}(t)\le B W(t)\), since
\(\|\partial_\theta \xi(0)\|\le a\). In each derivative of
\(e^{T/2}\Pi(T,0)\) at fixed \(T\), variation of constants costs
at most \(40^2\cdot2\cdot10^7\int j_{\rm var}\).
This is below \(10^{11}\) in \(\pi_e\) and \(10^{-11}\) in
\(\theta\). Consequently \(|\partial_{\pi_e}\varphi|\le4\cdot10^{12}\).
At a frozen matrix the angular derivative in \(\theta\) is
the positive determinant divided by the squared image norm of
\(e_\theta\). It lies in \([40^{-2},40^2]\) by the singular
values. The correction is at most \(40\cdot10^{-11}\). This
proves the angle-data bound in (1), including at zero amplitude.

For the length derivative at fixed incoming and terminal data,
an exact formula avoids any loss at large frequency,
\[
 \partial_T\varphi(T)=\dot\varphi(T)-P'(T)\partial_{\pi_e}\varphi(T),
 \qquad
 \partial_T P(0)=-P'(T)\partial_{\pi_e}P(0).
\]
The dot denotes propagation on the fixed trajectory.
Indeed the linearized boundary problem is invertible by
contraction. Local differentiability in length also follows by
rescaling to a common interval and applying the implicit function
theorem at each finite \(T\). At fixed interior time the length
variation has zero initial variation in \(Y,\xi\), and terminal
\(P\)-variation \(-P'(T)\). Extending to the moving endpoint
gives the displayed equations. For \(z=0\) use the continuous
divided angular equation. Since
\[
 |P'(T)|<3a,\qquad
 |\dot\varphi(T)-k|\le16e^{-2T}+2\cdot10^7B,
\]
the length derivative estimate follows. The determinant of
\((T,\pi_e)\mapsto(\varphi(T),P(0))\) is exactly
\(\dot\varphi(T)\partial_{\pi_e}P(0)>0\).
In particular a target angle more than \(15k+6\) above \(\theta\)
determines one \(T\ge15\) at each \(\pi_e\), and at that fixed
angle \(P(0)\) is strictly increasing in \(\pi_e\).
This solves the interior two-coordinate inversion without an
asymptotic error in the derivative sign.

## 5. The outgoing affine comparison

The [affine trajectory from the double zero](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing)
has \(G=m+cx,\ Q=x^2(\chi+cx)\) in the outward volume direction.
Write \(b=cx/\chi\). Here \(c\) is just the slope of this affine \(G\).
Then \(b'=b\sqrt{1+b}\) and
\[
 \begin{aligned}
 G_a&=m+\chi b,\qquad R^a(b)=(2+3b)/\sqrt{1+b},\\
 P_{\rm warp}^a&=2G_a(1-G_a)+\chi^2\big[(2+3b)b-
                       \chi b^2(1+b)/G_a\big],\\
 P^a(b)&=b\sqrt{1+b}\,\chi^{-1}\partial_b\log(G_a^2P_{\rm warp}^a).
 \end{aligned}
\]
The metric formula follows by using \((QF_x)_x\) with \(F=\log G\).
The scaled mode is zero. These identities near zero continue
analytically in \(b\), including to either sign of the local exit.

For \(|b|\le.001\) the moduli of \(G_a,P_{\rm warp}^a\)
exceed \(.33,.4\), respectively, and
\(|\partial_b P_{\rm warp}^a|/\chi<7\) by the displayed formula.
Thus \(|P^a(b)/b|<30,\ |R^a(b)|<3\). At zero
\[
 (P^a)'(0)=\frac{2-m}{m(1-m)}\in[6,8],\qquad (R^a)'(0)=2 .
\]
Here \(2/m+1/(1-m)\) decreases on the indicated range.
Cauchy bounds the derivative of \(P^a(b)/b\) by 60000 on
\(|b|\le.0005\). Hence on \(|b|\le2a\),
\(|(P^a)'(b)-(P^a)'(0)|\le120000|b|\), and
\(|(R^a)'(b)-2|<.1\) by the analogous second derivative bound.
For \(|\pi_e|\le2a\) there is exactly one root \(b_e\) in this
disk of \(P^a(b_e)=\pi_e\), by comparison with the linear term
on the circle. It depends holomorphically on \(\pi_e\) and
\(|b_e|\le|\pi_e|/5\). Define \(R_a(\pi_e)=R^a(b_e)\).
The derivative bounds give the last inequality of (2) on real data.

On \(0\le t\le T\) use
\[
 v(t)=\frac{b_e e^{t-T}}{(1+\sqrt{1+b_e})^2},\qquad
 b(t)=\frac{4v(t)}{(1-v(t))^2}.
\]
Then \(|b(t)|\le2|b_e|e^{t-T}\) and \(b(t)\) solves the
outgoing affine evolution with endpoint \(b_e\).
Set \(Y_a=R^a(b(t))-2,\ P_a=P^a(b(t))\). In particular
\[
 |Y_a|\le2|\pi_e|e^{t-T},\qquad |P_a|\le13|\pi_e|e^{t-T}.
\]
The corresponding scaled state belongs to the inverse branch
of §2 by analyticity from zero, with the same formulas as for
the reference \(R_c=2\).

Compare the actual solution to \((Y_a,P_a,0)\) in the equations
of §3 for either \(R_c\). The extra forcing on \(Y_a/10^6,P_a\)
has both components bounded by \(100|\pi_e|e^{-2t}e^{t-T}\).
Indeed the linear coefficient change is at most \(4e^{-2t}\)
for \(Y\) and \(2e^{-2t}\) for \(P\). The terms \(-Y^2/2, YP/2\)
are unchanged. The other two nonlinear terms change with \(R\).
Use Cauchy in \(R\) on radius \(1/2\) along the segment from
\(2+Y_a\) to \(R_c+Y_a\). The derivative bounds from §3 are
\(2\cdot500 |P_a|\) and \(2\cdot10^4 |P_a|^2\) since \(\xi=0\),
and \(|R_c-2|\le4e^{-2t}\).

Measure the difference in the norm \(j\) divided by \(e^{-t/2}\).
The mode row already satisfies the required bound \(B\) in
this norm. In the other rows the linearized integral bounds of
§3 are below .01 also in this weight, since the kernel integrals
are bounded by \(4\cdot2/3\) and \(2\cdot2/3\). The initial
\(Y\) mismatch contributes at most \(8a/10^6\), the terminal
\(P\) mismatch is zero and the forcing contributes at most
\(4\cdot(2/3)\cdot200a\). Their sum is below \(.99B\).
It follows that the difference norm is at most \(B\).
In particular
\[
 |R(T)-R_c(T)-(R_a(\pi_e)-2)|\le10^6B e^{-T/2}.
\]
This holds also for complex data up to radius \(2a\). Add
\(4e^{-2T}\) for the value bound and use Cauchy with radius
\(a\) for the \(\pi_e\)-derivative of this difference.
For \(T\ge100\) these imply (2).

## Reproduction

Run the [exact checks](effective_transfer.py) with SymPy and
assertions enabled. They verify the coordinate algebra, scalar
inequalities, derivative margins and affine identities. The
ODE estimates, analytic inverse and matching argument are written
analysis outside Lean. See the [recorded run](effective_transfer_replay.txt).

~~~sh
python3 -B effective_transfer.py
~~~
