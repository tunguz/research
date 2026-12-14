# Exact evaluation of the projected discriminant on the upper strip

For ordered axes put
\[
 m=(1+d^2)/3,\qquad K=8m^3(1-m)^2(1-2m),\qquad d=\gamma.
\]
Write \(K_e\) for \(K\) at \(d=81/1024\), as in
[the extended strip proof](EXTENDED_STRIP.md). The notation \(d\)
here is the canonical time scale. The period in [the oscillation
calculation](D_TURNS.md) uses a different convention.

**Computer-assisted theorem.** For \(K_e\le K<32/729\),
\[
                      B^J_+(K)=B^J_-(K)=0 .
\]
In fact for every real \(c\ne0\), exactly one nonconstant regular
stable shot satisfies
\[
  h_i=h_{\rm aff}(\mathcal U_i)-c(\mathcal U_A-\mathcal U_i).
                                                               \tag{1}
\]
It is a simple zero in \(\mathcal U_i\) on this curve. Here
\(\mathcal U=\log(G^2P),\ h=-\tfrac12\log P\), and
\(h_{\rm aff},\mathcal U_A\) are as in
[the definition of the projected count](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
The theorem counts the full stable set, including any potential
components missed by shooting from the known branch. No sample
of values of \(c\) is used.

The [circle inequality](D_TURNS.md#3-an-uncut-discriminant-and-its-parity)
then gives \(m_\pm(K)=0\). The [extended strip proof](EXTENDED_STRIP.md)
also gives a uniform, existential high-order cutoff in this strip.
These results concern the projected count. The original count
\(B_\xi(K,H)\) need not vanish and grows without bound with the
cut \(H\).

## 1. Direction tested

Put \(z=d^2,\ \mu=(\mathcal U_i-\mathcal U_A)/z,\)
\(\nu=(h_i-h_A+a z\mu/3)/d^{3/2},\ a=3m/(4-2m)\).
By the [previous strip, §§2–3](STABLE_CORRIDOR.md) and
[the extension, §2](EXTENDED_STRIP.md#2-reverse-control-and-transfer-to-the-regular-axis),
every stable shot has
\[
 -10\le\mu\le0,\qquad
 |\nu|\le
 \begin{cases}
  7/4 & (0<d\le1/16),\\
  2   & (1/16\le d\le81/1024).
 \end{cases}
\]
All nonconstant shots have \(\mu<0\). In (1), vary with
\(\delta\mu=\mu\), fixing \(c,K\). Then for \(u=z\mu\)
\[
 \delta\nu-\nu
   =d^{-3/2}\big[u h_{\rm aff}'(\mathcal U_A+u)
                       -h_{\rm aff}(\mathcal U_A+u)+h_A\big].
\]
In particular the test needs **no numerical inverse of the affine
function**. Throughout this strip we have
\[
            |\delta\nu-\nu|\le .1\sqrt d\,z\mu^2.                \tag{2}
\]

Here are details of the curvature estimate for (2). With \(v=\log g\),
write \(L(v)=\log\mathcal B(g)=3v+\log(1+\exp l)-\log2\) as in
[the upper estimate, §5](UPPER_DISCRIMINANT.md#5-the-second-projection-and-the-number-of-shots).
We have \(L'\ge1.5\). Along the affine graph in the indicated
volume range, \(g\ge m\exp(-10z/1.5)>.31,\ g\le m<.34\).
Consequently \(\exp(l)/(1+\exp(l))<.66\), since
\(\exp(2l)\le1+(32/729)/(.31^3\cdot.69)\).
Using \(|l'|\le1.5,\ |l''|\le(9/4+.34/.66^2)/2\) gives
\[
 L'\ge3-.66\cdot1.5,\quad
 |L''|\le9/16+.66(9/4+.34/.66^2)/2<.2(3-.66\cdot1.5)^3 .
\]
Hence \(|h_{\rm aff}''|<.2\) by differentiating the inverse twice.
Integrating the derivative of the bracket in (2) gives its bound.

## 2. The calculation

The [driver](verify_projected_strip.py) uses the finite-cut tangent
test and the interval propagation of [the extended strip](EXTENDED_STRIP.md).
The smaller strip permits the same weaker constants. Specifically its
tangent coefficients \(21,9\) are relaxed to \(23,10\), the corrected
energy denominator \(8.4\) to \(8.3\), the partial derivative allowance
\(0.14\) to \(0.16\) in the indicated quadratic term and the successive
step correction \(0.0061\) to \(0.0095\). It uses \(1/64\) time steps
on both strips. These changes preserve the inclusions and the rounding
margins in [the previous computation](STABLE_CORRIDOR.md#4-computation-and-topology).

Cover \(\sqrt d\in[0,18/64]\) by 18 equal closed bins. Each bin
starts with \(\mu\in[-10,0]\) and the two half-ranges of \(\nu\)
in §1. The only early acceptance is \(\mu\ge-.00077\) for the
whole box, where the [upper theorem](UPPER_DISCRIMINANT.md) applies
to all nonconstant shots since \(.00077<1/1296\). The constant
shot itself is omitted from the sum.

The regular germ is evaluated with both partial derivatives intact,
including the mean-value enclosure of the physical state. At the
end of the germ, for each of the five quantities used to start the
variational test, replace column 1 by
\[
       \mu\,\partial_\mu+
        \left(\nu+[-1,1]\cdot.1\sqrt d\,z\mu^2\right)\partial_\nu
\]
applied to that quantity. Specifically these are the values named
`a.w, v, x, y, s` in the generated program. The value columns and
the state tests are unchanged. The resulting interval derivatives
enclose the direction (2), including in the initial angular norm.
The added radius uses the same outward factor \(1+2^{-38}\) and
absolute allowance \(2^{-900}\) as the original derivative bounds,
more than sufficient for the five scalar multiplications. All other
new interval operations use the original outward routines. The
subdivision weights affect only which interval to bisect. Both
halves have to pass and each dyadic split is checked for exactness.

The interval test either excludes the input as a stable shot or
shows that this particular variation violates the necessary
stable tangent inequality. The latter implies
\[
    \delta\Phi=z\mu\,\big[\Phi_{\mathcal U}
                  +(h_{\rm aff}'+c)\Phi_h\big]\ne0 .
\]
It would not suffice to have found some transverse variation in
each box, since that alone could permit a stationary value of \(c\).
Every local prepared polynomial in the projected test therefore
has degree one and contributes zero.

For completeness, (1) has exactly one solution by properness.
The stable section is compact after adjoining the double end \(D\).
On each signed part its projection to \(0<|c|<\infty\) is locally
invertible by the calculation. The only omitted points are \(A,D\),
where \(|c|\) tends respectively to infinity and zero. Hence the
number of solutions is constant on each half-line. For large
\(|c|\) there is exactly one, from the graph near \(A\). This
also proves the simple-root assertion for the entire signed set.

## 3. Reproduction and scope

Run from this folder with SymPy and Clang C++20, with assertions
enabled and the [interval arithmetic assumptions](ADS_INNER.md#6-arithmetic-and-replay).

~~~sh
python3 -B verify_stable_corridor.py
python3 -B extended_strip.py
python3 -B verify_projected_strip.py
python3 -B verify_ads_uniform_blocks.py
python3 -B polar_stable.py
~~~

The first two commands verify the prior enclosures of the axis domain,
the propagation constants and the tangent estimates. The third includes
the rational checks for the upper theorem, (2) and the inequalities
in §4, then builds and runs the directional test in a temporary
directory. The final two commands check algebra and selected margins
in the double-end argument used in §4. The combined directional
run gave

| Directional test | Count |
|---|---:|
| Boxes passing the tangent test | 33,712 |
| Inner exclusions | 13,970 |
| Trial steps | 18,420,062 |

This proof is outside Lean. The lower limit \(K_e\) is about
\(0.04388928436295\), compared with \(0.04389323130897\) for the
prior connectivity strip. The interval width grew by a factor of
\(2.5685\ldots\), to about \(0.01472\%\) of the full \(K\) range.
The separate [small positive strip](TAIL_FACES.md) has an
existential endpoint. The proof gives no full evaluation across
the intervening angles.

**Subsequent extension.** The [new incoming and reverse tests](ALL_CONE.md)
add \(81/1024\le d\le361/4096\) to this calculation.
The combined lower limit is \(K_b=k((1+(361/4096)^2)/3)\)
with \(k(m)=8m^3(1-m)^2(1-2m)\), approximately \(0.04388577982\).
This changes the full strip width to \(0.02271\%\) of the
angular interval. The [uniform high-order deduction](CONNECTIVITY.md#evaluation-of-the-discriminant)
applies to the added closed band.
The [next strip proof](NEXT_STRIP.md) extends it through
\(d=441/4096\), down to \(K_c=k((1+(441/4096)^2)/3)\),
or about \(0.05066\%\) of the angular interval in total.
The [tapered cone proof](TAPERED_STRIP.md) reaches \(d=2401/16384\)
and \(K_{\rm tap}=k((1+(2401/16384)^2)/3)\approx0.04381909029\).
This covers about \(0.17463\%\) of the angular interval.
The [next extension](SIX_STRIP.md) reaches \(d=169/1024\),
\(K_6\approx0.04377212621\), or about \(0.281625\%\) of the interval.

The [combined calculation](EIGHTH_FLOW.md) extends this to
\(m=53/128\), or \(K_8=k(53/128)\approx0.03351220357\).
Both counts vanish on this upper strip, which occupies
\(23.655\%\) of the entire angular interval.

The [next proof](NINTH_FLOW.md) closes the ten old boxes,
joins the band around \(m=7/16\) and reaches \(m=231/512\).
The [ratio estimate](RATIO_FLOW.md) continued through
\(m=125/256\), or \(K_{14}\approx0.00571576120\).
The [new extension](DOUBLE_WEDGE.md) reaches \(K_*=3/8192\),
covering \(99.166\%\) of the angular interval.

## 4. Explicit search domain at the remaining levels

Here is a consequence of combining the two endpoint exclusions with
the strip. Any nonconstant regular stable shot with
\(\Phi_{\mathcal U}+(h_{\rm aff}'+c)\Phi_h=0\), accessible or otherwise,
must satisfy **all** the following bounds. Put
\(V=\mathcal U_A-\mathcal U_i,\ a_0=h_{\rm aff}(\mathcal U_i)-h_i=cV\).
Then
\[
 \boxed{\quad
  0<K<K_e,\qquad \frac{3m-1}{1296}< V <2\log(80/K),\qquad
               10^{-3002}< |a_0|<840 V .\quad}                 \tag{3}
\]
Thus on any compact interior band there is an explicit bounded
rectangle in \((V,|c|)\) separated from both coordinate axes
that contains every possible positive projected order. The bound at
small \(|a_0|\) is extremely conservative. This does not turn a
finite grid into a certificate.

**Stronger bounds across angles.** The [combined proof](DOUBLE_WEDGE.md)
and [third-vertex extension](G_VERTEX.md) improve (3) to
\[
 K<3/8192,\quad m>639/1280,\quad 18(3m-1)<V<\log(1/(2t_D)),
 \quad -171/512<c<1/4 .
\]
Moreover \(a_0<-\log2\) or \(a_0>1\).

Also \(P_i<11/4\) by the [jet estimate](TRIJET.md).
At \(K\ge2^{-53}\) we have \(c>-5/16\).
Here \(t_D=(1-2m)^2(1-m)/(2m^3)\) and \(2t_D<t<2^{-13}\). See the
[previous localization](G_VERTEX.md) for the exceptional negative
directions. The [all-angle proof](FULL_PROJECTION.md) subsequently
excludes the entire remaining search domain on both signs.

Moreover for \(3m-1\le1/16\) the
[reverse estimate](ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
gives \(V<12(3m-1)\) and
\(\left|\log X-mV/(4-2m)\right|<(5/2)(3m-1)^{3/4}\),
where \(X=\sqrt{2m(1-m)/P}\). Indeed the left expression
is \(|e_i|\) in those coordinates.
The [small-direction proof](ALL_D.md) and
[limiting face tests](ZERO_DIRECTION.md) also give constants
\(c_0,K_s>0\) such that \(|c|>c_0\) and \(K_s<K<K_*\) are necessary.
Those two lower bounds are existential.

**An earlier interior band.** For
\(|m-7/16|\le1/1024\), [the full direction proof](TUBE.md)
excludes every projected stationary point. It uses the
[intermediate bounds](INTERMEDIATE.md) on the volume relative to
the double end to close the last two covers.
In addition, throughout \(.42\le m\le.45\),
[the transfer near the double end](D_TRANSFER.md#3-an-exclusion-in-ordinary-axis-data)
requires \(|g-(1-2m)|>10^{-6}\) or \(|G_{xx}(0)|>2.5\cdot10^{-7}\).
On this same angular band the [scalar comparison](SMALL_DIRECTION.md)
also requires \(|G_{xx}(0)|>10^{-80}\) and \(|c|>10^{-84}\).
These restrictions apply even if the point is inaccessible.

**Volume and affine displacement.** The lower bound on \(V\)
is the [upper theorem](UPPER_DISCRIMINANT.md). In the unit-slope
axis notation \(g=G(0),\ P=P(0),\ D_0=K/(2gP)\), the
[finite domain estimate (3)](TAIL_FACES.md#1-the-finite-domain)
gives \(P\le16/3,\ D_0\le48\). Thus \(gP\ge K/96,\ g\ge K/512\),
and \(e^{\mathcal U_i}=g^2 P\ge K^2/49152\).
Since \(e^{\mathcal U_A}\le1/8\), the upper bound for \(V\) follows.

If \(|a_0|\le.1\), then \(g\le e^{.1}m<.6\).
The [uniform mode exclusion](POLAR_STABLE.md#6-a-lower-bound-on-the-initial-mode)
applies since \(3m-1>(81/1024)^2>1/256\), and gives
\(|\lambda|=|G_{xx}(0)|>10^{-3000}\).
On the segment at fixed \(\mathcal U_i\) between the shot and the
affine graph, \(g<.6,\ P<7,\ D_0<54\), by the exponential formulas
for the log coordinates. Hence
\[
 |\partial_h\lambda|
 =|D_0+2g(P-g)+2(1-g)(2P+g)|<100 .
\]
Integrating from \(\lambda=0\) proves the stated lower bound on
\(|a_0|\), which also holds trivially for \(|a_0|>.1\).

**Upper bound on the direction.** For \(V\ge.01\) the crude
estimate \(g\ge e^{-V/2}/\sqrt{108}\) follows from \(P\le16/3\)
and \(e^{\mathcal U_A}\ge4/81\). Also \(g<1\), and
\(e^{-2V/3}/3\le\widehat g(\mathcal U_i)\le1/2\) by §1.
It follows that \(|a_0|=|\log(\widehat g/g)|\le2+2V/3<840V\).

For smaller \(V\), use the first estimate of
[the axis calculation](UPPER_DISCRIMINANT.md#1-from-the-volume-deficit-to-a-bound-on-the-axis-jet).
The proof there up to (2) uses only the smallness of \(V\),
independently of the rescaled deficit. It gives
\[
 \frac{b_i}{V}\le\frac{1+.36\cdot.08}{.64\cdot.08-V}\le25
 \quad(0<V\le.01),\qquad
 b_i\le11V\quad (0<V\le.00038)
\]
where \(b_i=\mathcal U_x(0)\). The second range is contained in
\(V\le1/(2\cdot1296)\), the range of the refined axis estimate.
Retain the second exponential remainder in the convexity bound.
With \(\ell=V/2-3(h_i-h_A)\) it gives
\(e^\ell-1-\ell\le b_i+V\) since \(2(1-m)\ge1\).
For \(V\le.01\) this implies \(|\ell|<1,\ \ell^2\le156V\)
by Taylor's theorem with \(e^{-1}>1/3\). For \(V\le.00038\)
we have \(|\ell|<.2,\ \ell^2\le30V\) by the same argument
with \(e^{-.2}\ge.8\). Using \(|h'_{\rm aff}|\le1/2\),
\[
 |c|\le\frac{|\ell|}{3V}+\frac23
 \le\begin{cases}
 (\sqrt{156/.00038}+2)/3 & (.00038\le V\le.01),\\
 (\sqrt{30\cdot1296}\,1024/81+2)/3 & (0<V\le.00038).
 \end{cases}
\]
Both bounds are below 840. This completes (3).
