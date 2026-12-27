# Positive mass and complete null infinity from echo 44

[Checker](window_mass.py) · [Record](window_mass.json) ·
[Signed input](window_exterior.md) · [Window theorem](spacelike_window.md)

The earlier [exterior proof](exterior_proof.md) used \(n\ge96\)
to afford a very distant transition between two bounds for the
incoming radiation. Here the same physical solution suffices at
\(n\ge44\). We keep \(i=n-4,\ C=3000,\ R=C R_i,\ R_i=R_0e^{-iT}\).
In units of \(R\) use the fixed launch label \(V=2\cdot10^{17}\).
This \(V\) is unrelated to the radius in the spacelike construction.
We obtain
\[
 M_f<28.411 R_i,\qquad
 .0219 < \frac{M_f}{R_0 p^\gamma}<559000 .
\]
The statement uses the true positive family, the actual first
\(t_n=\eta p\mu^n\ge .0003322\), the trapping comparison on the
same generator and the hypotheses of the [window theorem](spacelike_window.md).
The proof below gives the changes to §§2–5 of the exterior proof.
Its local continuation, escape argument and fixed-member limit
remain valid.

## 1. Transport to the last near label

Before launch, \(s=-\log(R_b/R_0),\ x=\log(r/R_b)\) with \(R_b\)
the evolving edge radius. Write \(k_b=k(s,0)\) and likewise for \(Q_b\).
Use the [quantitative initial cone](window_taper.md) and the
[matched edge estimates](window_exterior.md). They give precisely
the inputs to the strip and Bernstein checks of
[§2](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch)
through \(s=iT\). In particular \(.25<k_b<.51,\ |Q_b|<.202\),
\(|q|,|Q|\le.35\), and
\[
 |Q-e^{-5x/2}Q_b|\le.35(1-e^{-5x/2}).
\]
The strip check includes the physical edge errors. Consequently
\[
 |Q-Q_b|\le(.35+.202)(1-e^{-5x/2})\le1.38x.
\]
This is a stronger estimate for this purpose than the original
difference-quotient barrier. With \(|\widetilde Q_x|\le.52\), take
\(x_0=6\,10^{-6}\) and start the radial comparison at
\[
 W=1.7\,10^{-7}+2\,10^{-14}+1.901x_0 .
\]
It holds throughout \(0\le x\le x_0\) at every prelaunch clock time.

There is a second improvement, to the travel time. Since
\(k_x=(1+k)(2q^2-k)\) and \(2(.35)^2<.25\), we have \(k(s,x)\le k_b(s)\).
Along incoming rays \(x'=1-a,\ (\log a)_x=k-1,\ a(s,0)=1\). Hence
\[
 x'\ge1-e^{-(1-k_b)x}\ge(1-k_b)(1-e^{-x}),\qquad
 \frac{d}{ds}\log(e^x-1)\ge1-k_b .
\]
The second inequality for \(x'\) is concavity in \(1-k_b\).
Let \(D(s)=\int_0^s(1-k_b)\). For the exact RT edge,
\(b_y(s,1)=k_*(s,1)\) in the normalized radius equation. The
[generator variation](section_proof.md#1-finite-changes-of-generator-and-the-linear-section)
therefore gives \(\int_0^T(1-k_*)=\log(\rho^{-1})\).
Only the RT metric is periodic. Integrating its pointwise comparison
with the actual metric over **twelve** periods gives
\[
 D(12T)\ge12[\log(\rho^{-1})-1.1\,10^{-6} T]
 >12.6900>\log[(e-1)/(e^{x_0}-1)] .
\]
On \([x_0,1]\) take the lower clock boundary
\[
 s_*(x)=D^{-1}\!\left(\log\frac{e^x-1}{e^{x_0}-1}\right).
\]
From the actual value \(s_*(1)\le12T\), continue it by integration
of \(1/(1-1.23e^{-.75x})\). This uses the global lapse bound of
[§3](exterior_proof.md#3-a-radial-comparison-up-to-the-useful-cone).
It is a continuous increasing boundary. Along a backward characteristic
\(s-s_*(x)\) cannot decrease. The region \(s_*(x)\le s\le iT\)
contains all earlier radial points on a given outgoing cone, taking
all clocks for \(x\le x_0\).

The time to reach \(\log(CV)\) is at most
\[
 12T + \frac1{.75}\log\frac{e^6-1.23}{e^{.75}-1.23}
 +\log(CV)-8-\frac1{.75}\log(1-1.23e^{-6})
 <68.677<40T\le iT .
\]
The final correction integrates excess travel out to infinity. This
estimate uses the clock available on the shortest member of the cover
in echo count. Later launches need no new calculation.

## 2. Recomputed launch error

The spectral trial and the four residual equations are unchanged.
The checker re-evaluates the angular and temporal grid in Arb and
integrates the three error inequalities for
\(w=|\Delta Q|,\ z=|\Delta q|,\ P=|\Delta\log(1+k)|+
|\Delta a|/(1.1a)\) on the new domain. Up to \(x_0\) use the preceding
\(W\) and the global coefficients in
[the comparison](exterior_proof.md#3-a-radial-comparison-up-to-the-useful-cone).
On each of 4,096 geometric cells take every intersecting trial
envelope. For width \(h\), left endpoint \(l\), right endpoint \(r\)
and the coefficients \(A_*,B_*,G_*,q_*\) there, the coefficient
of the new supremum after substitution is
\[
 1-\frac{h(A_*+hB_*+4q_*h^2G_*)}
          {\max(e^{.49l},e^{.75l}/1.23)-1}>.9998.
\]
The old pointwise speed estimates still apply inside these cells.
The maximal prefix \(z,P\) is below .00035, closing the .001 assumption.
At \(x=8\) we have
\[
 w<.000337,\quad |q|<.002,\quad k<.00044,\quad a<.00055 .
\]
Beyond 8 use \(|Q|\le.003\) up to first contact, giving
\(|q|\le.003,\ k\le.00044\) and \(a\le.00055e^{-.99956(x-8)}\).
Comparing with the first harmonic \(G\) at \(x=8\), the error at
launch label \(v=r/R\in[1,V]\) is at most
\[
 .000337+3.7\,10^{-8}+(.0031+.0047)\frac{.00055}{.99956(1-.00055)}
 <.000342 .
\]
This bounds the field change and harmonic time shift on every such
segment, including intermediate points. Thus \(|Q|<.00288\) and the
bootstrap closes. The phase at launch is \(iT-\log(Cv)+8\).
At radius \(R\), \(Y=q^2-\tfrac12\log d\) is bounded initially by
\(.003^2-\tfrac12\log(1-.00044 e^8/C-2(.003)^2)<.000237\).

## 3. Near and distant incoming rays

From launch onward \(x=r/R\) is ordinary radius, \(t\) the cylinder
clock and \(y=x/(t+x)\) as in
[the cylinder proof](exterior_transfer.md#2-exterior-comparison-before-first-contact).
The marginal radius in these units is at least
\(\alpha=.0028e^{-4T}/C\). Work on finite escaping intervals while
\(Y_1\le Y_*=.011\) at \(x=1\). Use
\[
 A=.0035,\quad B=.00345,\quad N=.1084,\quad H=.0266,\quad
 D_2=.00023,\quad K=.0272,\quad M=.1141 .
\]
For \(v\le V\) repeat the near integration with \(Ay+B/x^2\).
The joint coefficient \(2(\sqrt{Y_*}+B)^2<.0235\) and the split
.0023 give \(k\le H/x+D_2y^2,\ |q|\le Ay+N/x,\ v\le1.05(t+x)\).
The cancellation \(2(1+H+D_2)(N^2/H+A^2/D_2)<3\) holds. With
\(J=5HA+.607D_2(2B+3N)\), \(J_3=H(2B+3N)/3\), the source costs
satisfy \(.00288+J+7.5D_2 A<A,\ J_3<B\). This proves strictness
up to the join at \(V\).

For \(v>V\) use the same increasing far barrier
\[
 F=\frac{.3501 y^a}{\sqrt{1-(8.01/a)(.3501)^2(1-y^{2a})}},
 \quad a=.9999,\quad .35y\le F\le2.62 y^a .
\]
Bootstrap \(|Q|\le F+B/x^2,\ v\le4(t+x)\). As in the
[far comparison](exterior_transfer.md#distant-labels), the equilibrium
subtraction gives \(|q|\le F+N/x\) and
\[
 k\le2F^2+\frac{(1+2F^2)^2\Delta}{1-(1+2F^2)\Delta},
 \qquad \Delta=(.0235+4NF\log x)/x .
\]
Use **different radii** for the metric and the field estimates.

* For \(x\le10^9\), the clock gives \(F\le2.62(4\,10^9/V)^a<5.25\,10^{-8}\).
  For \(x>10^9\) use \(\Delta<5\,10^{-9}\) and
  \(\Delta\le(.0235+.00017)/x+.00017F^2\) from
  \(\log x/\sqrt{x}<.00066\). Both comparisons give
  \(k\le.025/x+2.001F^2\). The resulting bound
  \(k\le H/x+\min(.246,14 y^{2a})\) on both sets of labels
  proves the strict factor-four clock by the same radial integral.
* For \(F\le.0005/x\) use \(k\le.02501/x\). The source
  \(\mathcal R=2kQ+2(1+k)q^3-3kq\) satisfies
  \(x^2|\mathcal R|<3B\) by the opposite signs of its pure scalar
  terms. Otherwise \(x>2\,10^6\), since
  \(2.62(4x/V)^a x<.0005\) up to that radius.
  Write \(c=2.001,\ w=.3501\). Clip \(k\) to \(cF^2\) from above,
  then clip \(q,Q\) to \([-F,F]\). On the reduced box the cubic
  maximum is bounded by
  \([2c+\max(3c-2,2(1+cw^2),2c\sqrt{c/2})]F^3<8.01F^3\).
  Along the clipping paths \(|q|\le\min(218F,.351)\) and
  \(|Q|\le1.001F\). The derivative costs of the three changes are
  bounded in total by
  \[
   [.025(2.002+3\cdot218)
    +N\max(6(1+cw^2)(.351)218,3cw)+2cwB]F/x
    <79F/x<(1-a)F .
  \]
  This fits the remaining transport damping, so the barrier is strict.

These comparisons hold on finite incoming truncations and use only
the .35 global launch bound for distant labels.

## 4. A narrower moving region

At cylinder crossings put \(ds=\lambda_1\,dv\), starting at zero,
and use \(s=t\) there. On the incoming segment ending at each crossing
\(t+x\ge1+s,\ 1+s\le v\). Replace the radius of the outer integration
boundary by
\[
 X=(1+b s)^h,\qquad b=1.5,\quad h=.54 .
\]
This choice keeps \(\sqrt x F\) small at the earlier transition. Indeed
\(1\le X\le1+s\), \(X'\le bh<1\), and throughout \(1\le x\le X\)
we have \(\sqrt x\,y\le1.5\). For \(v>V\), use \(1+s>V/4\) and
\[
 \sqrt x F\le 2.62 b^{h(a+1/2)}(V/4)^{h/2-(1-h)a}<.00245 .
\]
Hence \(x k\le K,\sqrt x|q|\le M\) in the moving region on both
sets of labels. The proof of the
[projection inequality](exterior_transfer.md#4-why-the-projection-controls-the-response)
uses monotonicity of \(X\) for the sign of the moving boundary and
\(X'<1\) for connected outgoing intersections. It requires no lower
speed. The fixed-radius wedge bound (7) there gives
\(\|q_1\|_2\le[2\alpha(1-2Y_*)]^{-1/2}\).

For clarity, the incident bounds must change too. Write
\(\varpi=(Q+kq)|_{x=X}/X,\ p_1=(1+K)A,\ p_3=B+KN,\ L=e^{14T}<V\).
On near labels \(|\varpi|\le p_1/(1+s)+p_3/X^3\). On distant labels
replace the first term by \(2.62(1+K)(1+s)^{-a}\), using
\(X^{a-1}\le1\). For the norm with squared weight \(X^j\) use
\[
 \begin{aligned}
 r_j&=2a-1-hj,\qquad
 f_j=[2.62(1+K)+\mathbf1_{j=0}p_3]\sqrt{b^{hj}/r_j}(V/4)^{-r_j/2},\\
 I&=\|\sqrt X\,\varpi\|_2
 \le p_1\sqrt{b^h/(1-h)}+p_3/\sqrt{b(5h-1)}+f_1 .
 \end{aligned}
\]
All integrals converge. The inverse cube is charged globally in \(I\),
and \(3h>a\) absorbs it into \(f_0\) on distant labels. The
[incident harmonic calculation](exterior_transfer.md#5-the-incident-term-and-first-contact)
uses \(ds\le dv\), fourteen full periods of the absolute sinusoid,
\(\int X^{-3}ds=1/[b(3h-1)]\) on the half-line and
\(\int X^{-1}ds/(1+s)\le1/h\). For \(v>L\) on near labels use
\(1+s>L/1.05\) and \(1+bs\ge L\). Thus
\[
 \begin{aligned}
 E=\int_{v\le L}|\varpi|ds
 &\le14T(2/\pi)(.00253)+(J_3+KN)/[b(3h-1)]\\
 &\qquad +(J+KA)/h+(7.5D_2A+.000342)14T,\\
 B_{\rm late}=2\int_{v>L}|q_1\varpi|ds
 &\le\frac{2}{\sqrt{2\alpha(1-2Y_*)}}
  [p_1\sqrt{1.05/L}+p_3 L^{1/2-3h}/\sqrt{b(6h-1)}+f_0].
 \end{aligned}
\]
For the response coefficients \(r,c,q_*\) of (10) in the projection
proof, use
\[
 D_0=Y_1(0)+2(KM^2+K^2/8)+
      [q_*+c^2/(4(1-r))]I^2.
\]
The checker bounds \(D_0<.001211,\ E<.054701,\ B_{\rm late}<.001553\).
Integrate the square root of the running early bound since
\(q_1^2\le Y_1\), then add the late pairing. At every endpoint
the unrounded bounds give
\[
 Y_1\le(\sqrt{D_0}+E)^2+B_{\rm late}
 \le Y_{\max}<.009562<.011.
\]
This precludes first contact.

## 5. Units and conclusion

The [escape argument and fixed-member limit](exterior_proof.md#6-infinity-and-the-final-mass)
use the uniform clock bound, the positive lower bound for \(d\)
outside the cylinder, the wedge estimate and finite initial mass.
In particular, for **each fixed member**, if cylinder time were
bounded then a sufficiently large finite label beyond \(V\) could
never reach the cylinder and its radius would stay above twice the
launch mass. This contradicts the last escaping limit on that label.
The rest of that proof gives complete null infinity and the equality
between limiting cylinder mass and final Bondi mass by time averaging.

Using \(R_i/R_n=e^{4T}\) and \(t_n\ge.0003322\) now gives
\[
 \frac{M_f}{R_0p^\gamma}\le
 \frac C2(1-e^{-2Y_{\max}}) e^{4T}
 \left(\frac{1+2.32\,10^{-15}}{.0003322}\right)^{\gamma_+}
 <558507<559000 .
\]
The lower bound uses the unchanged [863 leaf comparisons](mass_proof.md)
on the actual positive trajectory. The first marginal and the launch
are on the same incoming ray, so the wedge mass hypothesis and the
lower mass conversion use the same \(n\). No suspended old-clock
annulus estimate enters either bound.
