# The full projected count through \(d=2401/16384\)

**Computer-assisted theorem.** In the notation of the
[projected discriminant](PROJECTED_STRIP.md), put
\[
 d_*=(49/128)^2,\qquad K_{\rm tap}=K(d_*)=0.043819090291908704\ldots,\qquad
 K(d)=8m^3(1-m)^2(1-2m),\quad m=(1+d^2)/3 .
\]
For all \(K_{\rm tap}\le K<32/729\), \(B^J_+(K)=B^J_-(K)=0\).
For every real \(c\ne0\) there is exactly one regular nonconstant
stable shot at that signed level, and it is simple. This covers
\(3.44728\ldots\) times the width of the
[preceding strip](NEXT_STRIP.md), or about \(0.17463\%\) of the
full angular interval. The lower angular range remains outside
this theorem.

We need only the closed band
\[
 (21/64)^2\le d\le (49/128)^2,\qquad .0115\le z=d^2\le .0215 .
\]
Use \(\lambda=1\) in the [inner variables](ADS_INNER.md), so that
\(u=zU,\ e=zE,\ M=-U,\ N=-X=M-.75zE^2,\ B=Z+dRE/2,\ Y=p+1.5dEB\).
The initial \(M_i\) equals \(V/z\) from the
[compact interior proof](COMPACT_FLOW.md), so by that result it
suffices to cover \(M_i\ge5\). Below, \(t\) denotes canonical time.

Two changes are important for the harder shots near the double end.
The widths of the incoming cone can increase as \(M\) decreases,
permitting a substantially earlier transversality test. Keeping the
signs of the radial Taylor terms then gives smaller errors by the
time we reach this test.

## 1. A cone with varying widths

For \(0<d\le.15\), suppose the following hold at a cut of a
nonconstant stable shot.
\[
              M\le4.25,\qquad p\le5.5,\qquad
              |E|\le2.5,\qquad R\le1.2 .                         \tag{1}
\]
Use the notation of [the incoming test](ALL_CONE.md), with
\[
 \begin{gathered}
 h=m(1-m)/(2-m),\quad f=\sqrt{1-hM},\quad
 L=(1-1.5hM)/f,\qquad D_1=\delta Y+L\delta X,\\
 K_0(M)=2.90-.35 M,\quad C(M)=6.25-.45 M,\quad
 a_*(M)=9.90-4.30\sqrt M .
 \end{gathered}
\]
Equation (2) there holds with \(g=2.60\). Its test (3) implies
transversality with the widths \(K_0(M),C(M),a_*(M)\) just given.
Here \(K_0\) denotes a width rather than the angular parameter.

The [replay](tapered_strip.py) verifies the same state bounds as
[§1](ALL_CONE.md#1-stable-states), now in 8, 34, 160 bins of
\(d,M,E\). It evaluates \(F,A\) with the equivalent scaling
\(s=4,\ \mu=M/16,\ x=E/4\) in the Data constructor. In particular
\(b_0>.28,\ |b_1|<.11\), so \(b_0+b_1 E>0\). The bound
\(F<1.21\) ensures \(R\le1.2\) persists. Integration of
\(p'\le1.2p\) gives \(p\le5.5+1.2(4.25)=10.6\).
An exit at \(|E|=2.5\) is impossible since there
\[
 D\ge -8.5+2.3(3.08)(2.5)^2>2(1.2)(10.6).
\]
Throughout, \(.133<h<.136\) and \(0<L\le1\). As in
[the preceding test](NEXT_STRIP.md#1-earlier-tangent-test),
the squared normalized angular radius is at most
\[
 \frac{2+2.4(1+.0225\cdot2.60)}
 {2.3-2.4(.14+.75\cdot.0225/3.08)}<1.7^2 .
\]
This justifies the initial angular enclosure. Both contact signs
for the state barrier, and \(Y>.4M,\ p>.2M\), are verified by
the original formulas.

For the variation, write \(q=p/M\), so \(M'=-Mq\). Normalizing
\(D_1=1\) at an instant as in
[§2](ALL_CONE.md#2-the-cone), denote its derivative by \(P\).
At the two faces \(k=\pm K_0\) use the earlier inequality with
the additional term \(K_0'=.35Mq\). At the angular face the sign
of \(P-N_{\rm ang}'/C\) must now include \(C'/C=.45Mq/C\),
where \(N_{\rm ang}\) is the angular norm called \(N\) in that
cone calculation. This follows by differentiating the two
widths times \(D_1\). The radial face formula is unchanged.
The checker verifies the strict inward signs for all these faces.

Only for \(M\le.5\) do we require \(P>.10\). This suffices because
the normalized formula for \(P\) is bounded on the whole tested
set. In particular \(Y/M>.4\), and the expressions with
\(1/\sqrt M\) have the continuous forms in the original proof.
While the ratios stay in the cone, \(|D_1'/D_1|\) is bounded, so
\(D_1\) cannot first vanish in finite time. The face inequalities
therefore propagate. Since \(M\to0\), \(|D_1|\) eventually grows
at exponential rate at least \(.10\), contradicting tangency.

## 2. Reverse comparison and transfer

Use [§§4–6 of the reverse proof](ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
on the new band, with
\[
 A_0=1.10,\qquad B_0=.136,\qquad r_{\rm cut}=1.8 .
\]
At late times use the original \(.15\) row with \(g=1.90\).
Then \(Y\le1.043M-.75 z L E^2\). With \(L>.9\) and \(E^2\le.67M\)
eventually, \(Y<1.046 N\), sufficient since \(1.046^2<1.10\).
The comparison while \(R\le2\) is
\[
              0<N<A_0/B_0,\qquad Y<N\sqrt{A_0-B_0N}.              \tag{2}
\]
Up to contact \(Y<4,\ |E|<1.66,\ p<5\) as in the original proof,
and \(M<8.089+.75(.0225)(1.66)^2<8.14\). The contact derivative
test passes in 1,211 cells. For the subsequent reverse comparison
use the step \((.5-d/1.8)/512\) and guess \(Y_j+.15\).
The resulting bounds up to \(r=dR=1.8\) are
\[
             M<8.82,\quad Y<6,\quad p<9.8,\quad |e|<1.56d^{3/2}.
\]
Thus \(.96<e^\chi<1.07\) and
\(z|Z|\le z\sqrt{(3.6\cdot9.8/d+3.23)/3}<.201\).
At the crossing \(Q_x/(2\sqrt Q)>.96(1.8-.33\cdot .201)>1.66\),
hence \(x<1/4\). Repeat the transfer of §6 with the same
physical jet bounds, \(u_s<10.5d^3\) and \(12.85\) in the
energy test since \(2(1.07)(6)<12.85\).
The axis cover uses the exact \(d\) interval with midpoint
\(4165/32768\) and radius \(637/32768\), giving
\[
          -10<\mu=-M_i\le0,\qquad |\nu|=|e_i|/d^{3/2}<2.
\]

## 3. Bounds on the potential

Use the [rational moment formulas](EXTENDED_STRIP.md#1-the-additional-band-and-the-radial-bounds).
For arguments of magnitude at most \(.72\) the exponential
remainder after degree eight is at most \(3(.72)^9/9!<10^{-6}\).

During the regular germ, on \(-.215\le u\le0,\ |e|\le.12\)
use 4, 1, 48 bins in \(z,u,e\). We obtain \(D_{UU}>.56\).
For \(D_{UEE}(0,E)/z\), the upper bounds on respectively
\(|e|\le .03,.06,.09,.12\) are
\(-.279,.031,.355,.696\). The check uses the corresponding
successive shells. For \(sE\) with \(s\) in the four consecutive
quarters of \([0,1]\) we may use these four bounds. Integrating
with weight \(1-s\) gives a negative result since
\(7(-.279)+5(.031)+3(.355)+.696<0\).
As \(D_{UE}(0,0)=0\), Taylor's formula gives \(D_U(0,E)\le2\),
then \(D_U(U,E)\le2\) by monotonicity.

The [axis series](ADS_INNER.md#2-the-regular-axis) uses degree 18
with \(B_{\rm cut}=1.25\). Its exponential argument norm at weight
\(1/32\) is required to be at most \(.75\). For the terms
through degree 26, the factored tail is at most
\(12(.75)^{24}/27!<2^{-70}\). The program verifies
\(|e|<.12\) throughout the germ or subdivides. Monotonicity gives
\(M\le10\). Hence \(e^\chi<1.08\) and the proper distance to
this cut exceeds \(1.25/1.08>\pi/3\). By \(Q\ge x-x^2\) the
distance to \(x=1/4\) is at most \(\pi/3\).

After the cut §2 gives \(|e|<1.56d^{3/2}<.088,\ zE^2<1\).
With 4, 12, 16 bins on the same \(z\) range and
\(-.215\le u\le.043,\ |e|\le.088\), the enclosures are

| Expression | Enclosure |
|---|---|
| \(D_{UU}\) | \([.63,.93]\) |
| \(D_{EE}\) | \([15.5,25.7]\) |
| \(D_{UUU}/z\) | \([.35,.49]\) |
| \(D_{UUE}/z\) | \([.81,1.1]\) |
| \(D_{UEE}/z\) | \([-1.86,.39]\) |
| \(D_{EEE}/z\) | \([-79,-30]\) |

Also \(1.80<\Omega<1.826,\ .8<\eta=6h<.813\).
The comparison \(D_U\le2\) continues to hold, hence
\(-1<R\le\coth t\) as in [the inner estimates](ADS_INNER.md#3-uniform-bounds-on-stable-trajectories).
We have \(D\ge-2M+7.75E^2\) since \(.55|e|M^2\le.315 M^2\).

## 4. Signed Taylor bounds in the inner solver

Use [equations (5)–(7)](ADS_INNER.md#4-differential-enclosures)
with \(D_0(U)=D(U,0)\), \(\mathcal P(x)=x+\eta x^2/4\).
For \(-10\le x\le2\) put \(J(x)=D_0(x)/2-\mathcal P(x)\).
Taylor's theorem with the third moment from §3 gives
\[
  J(x)\in[.35,.49]zx^3/12,\qquad
  J'(x)\in[.35,.49]zx^2/4,\qquad
  J''(x)\in[.35,.49]zx/2 .
\]
The program uses midpoint \(.42\) and radius \(.071\).
In the energy estimate use
\[
  H=2tRY-2t(\mathcal P(X)+J(X))+.20t z^2 M^4,\qquad
        7.20tE^2+3tB^2\le H .
\]
Indeed \(|D_0'|\le9\), and
\(.55 zM^2|E|\le.40 E^2+.20 z^2 M^4\), with
\(7.75-.40-9(.75)(.0215)>7.20\).
Both \(U\) and \(X=U+.75zE^2\) lie in the indicated range.
The two passes bounding \(M\) use \(.751\) for \(.75\)
in the second pass.

In the slow equation retain the main terms
\(\mathcal P(X)+J(X)\) for \(Y'\),
\(\mathcal P'(X)+J'(X)-S^2\) for \(S'+2S/t\), and
\((\mathcal P'(X)+J'(X))\delta X\) for the variation of \(Y'\).
The step uses the interval for \(J(X)\) and \(J'(X)\delta X\)
on the **whole** step, including in its endpoint formula.
The midpoint and covariance estimates thus still involve only
the original quadratic and linear terms.

For the radial variation the main term for
\((\delta S)'+2\delta S/t\) is
\[
        (\eta/2+J''(U))\delta X-2S\delta S ,
\]
where \(U\) is enclosed by \(X-[0,.75z\sup E^2]\).
Indeed the coefficient is \(D_{UU}(U,0)/2\).
Subtracting this term uses
\[
 \begin{aligned}
 |D_{UU}(U,E)-D_{UU}(U,0)|&\le1.1 z |E|,\\
 |D_{UE}(U,E)|&\le z(1.1M+1.86|E|),\\
 |\delta U-\delta X|&\le1.5z |E|\,|\delta E|.
 \end{aligned}
\]
With \(u_1,e_1\) the upper bounds on \(|\delta U|,|\delta E|\)
of the inner proof, the radial errors are therefore bounded by
\[
 E_S\le z(.6 M|E|+.85 E^2),\qquad
 E_{\delta S}\le z(.6|E|u_1+(.6M+1.8|E|)e_1).
\]
The coefficients use
\(1.86/4+.375(.93)<.85,\ 1.86/2+.75(.93)<1.8\).

Write \(B_*\) for half the difference in parentheses defining
\(H_0\) in the inner proof. Then
\[
 \begin{aligned}
 |B_*|&\le(.55zM+.64|e|)|E|\le.18|E|,\\
 |(B_*)_U|&\le(1.1|e|+.49(.75)e^2)/2<.052,\\
 |(B_*)_E|&\le .55zM+.93|e|+.375(.93)|e|<.24.
 \end{aligned}
\]
These follow by Taylor expansion along \(E\), using
\(X-U=.75zE^2\) for the integral in \(B_*\). Consequently
\[
 \begin{aligned}
 |H_0|&\le .14 M^2|E|+3.5|E|^3,\\
 |(H_0)_U|&\le.275 M|E|+.22E^2,\qquad
 |(H_0)_E|\le.14M^2+10.8E^2 .
 \end{aligned}
\]
The cubic coefficient costs \(79/24+.75(.18)<3.5\), and the
\(E\) derivative uses \(79/8+.75(.24+2(.18))<10.8\).
For the \(U\) derivative subtract \(-.735z\) in the
\(D_{UEE}\) remainder, giving \(1.125/8+.75(.052)<.22\).
The solver relaxes \(.14,.275,3.5\) to \(.15,.30,3.6\).

The angular norm estimate uses \(1.90,79\) for \(1.4,68\)
and \(1.20\) for \(1.1\) in (7) of the inner proof.
Take \(\Omega\ge1.80,\ |D_U|\le2.05+1.2M\), since
\(D_U\ge2-.93M-1.1M|e|-.93 z E^2\).
All singular integrals use the same weights as before.

## 5. Radial intersections and acceptance

For \(t\ge.56\), \(R\le\coth(.56)<2\), so (2) applies.
On a candidate \(N\)-interval in \([0,8.089]\), let \(v\) be
\(5.392\) clamped to the interval. Bound \(Y\) above by
\(v\sqrt{1.1002-.13599v}\). The exact maximizer from (2)
is \(2(1.10)/(3\cdot.136)\) clamped to the same interval.
If the clamped points differ, both exceed \(5.39\) and are
within \(.000157\) of the unconstrained maximum point.
For the square \(1.10N^2-.136N^3\) the loss by Taylor's
theorem is below \(3(.000157)^2\), while the relaxed radicand
gains at least \(.0002\) and exceeds \(.0001\) throughout.

At \(t\ge1\), \(R\le1.32\) and \(p\le4M\) by
[the half-unit test](ADS_INNER.md#a-radial-bound-for-the-full-inner-box).
Thus \(E^2\le(12.56/7.75)M\le1.67N,\ M\le1.027N\).
For \(N\le5\) we claim
\[
     N\sqrt{.77-2N/15}\ \le Y\le\ N\sqrt{1.23-2N/15}.
\]
These inequalities hold strictly for all sufficiently late times
by the original \(.15\) row, \(L\to1\) and \(1.90z<.043\).
Once \(N\le5\), monotonicity of \(M\) keeps \(N<5.2\).
At either contact the barrier derivative has magnitude below
\(1.15\), and \(7.75E^2\le2(1.32)\sqrt{1.23}N+2M\) by
the corrected energy. Hence \(E^2\le.65N,\ |E|<1.85\).
Using §4 gives
\[
 \begin{aligned}
 (|Y'+N-N^2/5|+1.15|N'+Y|)/N
 &\le .00325(5.2)+.0215\big(.041(5.2)^2
       +.14(1.06)(5.2)(1.85)\\
 &\quad+3.5(.65)(1.85)+.75(1.32)(2.47)(.65)\big)<.20.
 \end{aligned}
\]
This is strictly below \(.23\), proving both contact signs.
Use the [successive-cut comparison](STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box)
with \(.036\) for the error in \(N'/N\), since
\(.75(.0215)(1.32)(1.67)<.036\), and
\(1.16>\sqrt{1.23}+.036\) for the upper rate.

At a cut satisfying (1), let \(m_l=\max(0,\inf N)\)
and \(m_h\) be the current upper bound on \(M\).
Intersect \(Y\) using (2) of [the original cone](ALL_CONE.md).
Since \(Mf\) increases on \([0,4.25]\), an enclosure is
\[
 [m_l\sqrt{1-.136m_l},\ m_h\sqrt{1-.133m_h}]
       +[-1,1](.75z\sup E^2+2.60z m_h).
\]
The code inflates the coefficients and adds \(10^{-6}\)
to this error. Use
\[
 \frac{1-1.5(.136)m_h}{\sqrt{1-.136m_h}}\le L
                  \le1-.13m_l
\]
with \(10^{-5}\) extra on each side. The lower estimate follows
by monotonicity in \(hM\), and
\(1-L=hM(1.5-1/(1+f))/f\ge hM\).
Test §1 at \(m_h\) for all three widths, using the
[previous angular bound](ALL_CONE.md#differential-enclosures-and-tangent-test)
\((A_*+.5d\sqrt t\,|E|\,|\delta R|)/\sqrt t\).
All width comparisons have outward safety margins.

## 6. Replay and conclusion

Take the same [fixed-direction variation](PROJECTED_STRIP.md#1-direction-tested),
\(\delta\mu=\mu,\ |\delta\nu-\nu|\le.1\sqrt d\,z\mu^2\), by
[the uniform curvature estimate](MIDDLE_FLOW.md).
Cover \(\sqrt d\in[42/128,49/128]\) by seven closed dyadic bins,
each with \(\mu\in[-10,-5]\) and the two halves of \([-2,2]\)
for \(\nu\). The step size is \(1/32\).
The [arithmetic assumptions and margins](ADS_INNER.md#6-arithmetic-and-replay)
apply here as well. The degree-18 germ has 19 coefficient indices
in each cumulative sum in place of 17. Even doubling the earlier
512-operation bound on a product path leaves it below the 4,096
rounding factors covered by the same widening.
Use Python with SymPy, assertions enabled and
Clang C++20.

~~~sh
python3 -B tapered_strip.py
~~~

The [driver](tapered_strip.py) generates temporary programs from
the earlier solvers. The replay passed with these counts.

| Test | Count |
|---|---:|
| Incoming cone cells | 740,804 |
| Reverse contact cells | 1,211 |
| Transfer cells | 666,435 |
| Direct inclusions | 61,653 |
| Scalar trials | 576,742 |
| Tangent tests | 424,266 |
| Inner exclusions | 53,557 |
| Inner trial steps | 89,605,574 |

This excludes stationary points for \(M_i\ge5\) on the new band.
Combining with the compact interior result for \(M_i\le5\) and
the preceding strip proves vanishing of the projected counts.
[Properness and the graph near the homogeneous shot](PROJECTED_STRIP.md)
give the simple-shot assertion. The same
[compact-band argument](EXTENDED_STRIP.md#5-replay-and-conclusion)
extends the previous strip's disk and fiber conclusions for all
sufficiently high orders, with no effective order threshold.
The proof and interval replay are outside Lean.
