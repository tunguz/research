# Exterior contact, projection, cylinder energy and the spacelike end

[Checker](verify.py) · [Certificate](certificate.json) · [Tests](test_cylinder.py)

## Scope

Use the physical normalization of the
[mass supplement](../../../paper/stage4_mass/stage4-mass.tex). For a fixed positive
member let \(n\) be the first departure index. The cylinder of areal radius
\(R=3000R_{n-4}=3000 e^{4T}R_n\) becomes \(x=1\) in the coordinates below.
The key estimate is a uniform upper bound on
\(Y_1=q_1^2-\frac12\log d_1\), with \(d=1-2m/x\).
Three sets of inequalities have been verified from their scalar premises.

| Calculation | Launch bounds | Bootstrap | Verified \(Y_1\) | Upper coefficient for \(M_f/(R_0p^\gamma)\) |
|---|---|---:|---:|---:|
| Standard | Original | .011 | .009025 | 527440 |
| Refined | Original | .0069 | .006661 | 390186 |
| Enhanced | Narrow start | .006 | .005898 | 345755 |

All three conclusions are strict. They assume the same marginal radius
bound \(r_A>.004 R_n\). The lower coefficient .030 comes from the
[trapping estimate](../../../paper/stage4_trapping/stage4-trapping.tex),
using its phase correlation and the check \(\gamma>43/115\) here.
The transfer \(M_f\ge r_A/2\) and the identification of the cylinder limit
with the final Bondi mass use the [escape](../../../paper/stage4_mass/escape.tex)
and [limiting arguments](../../../paper/stage4_mass/infinity.tex). These require
regular characteristic continuation and matching on the same generator.
The global Cauchy identification is a further analytical step.

These are three separate bootstrap proofs. No improved row assumes the
conclusion of an earlier row. The two improvements retain a joint
metric and wave estimate before rounding, choose smaller barrier
parameters and use a different moving boundary in the projection. The
last row also prices the stricter launch bounds.

### Reproduce

Use the [fresh trial ray calculation](../../trial-reconstruction/rays/README.md)
for the half-duration. Only the two integers giving its midpoint and radius
in units \(2^{-320}\) enter as numerical file inputs. Run from the root.

~~~sh
set -e
d=review/positive-reconstruction/cylinder
w=$(mktemp -d)
p=.venv/bin/python
"$p" -E -B -S "$d/verify.py" --trial tmp/turn-reconstruction/all/trial/rays/rays.json --out "$w"
cmp "$d/certificate.json" "$w/certificate.json"
"$p" -E -B -S "$d/test_cylinder.py" -v
~~~

The Python standard library suffices. The verifier does not import a
previous calculation or read any saved bounds. The other numerical
premises are constants whose applicability must be checked in the
parent calculation. They appear under **inputs**. The program alone
certifies conditional implications. In each calculation the recorded
pairs are closed intervals in units \(2^{-224}\) for the scalar
expressions **bounding** the unknowns. In particular only the upper
endpoints of the energy and mass prices bound the physical solution.
The contact entry uses exact fractions. The end entries use fractions
for the majorant pairs and \(2^{-224}\) for the flux enclosure.

[The dyadic arithmetic](dyadic.py) takes all four endpoint products,
rounds lower bounds down and upper bounds up and checks positivity for
reciprocals. Square roots use integer square root. For
\(0\le t\le128\), evaluate the exponential at \(t/128\), taking
one to two copies of term 63 to include the remaining positive tail.
Seven interval squarings restore the scale. Negative arguments use
reciprocals. For \(\log x\) write \(x=2^k y,\ 1\le y\le2\).
Use \(\sum_{j=1}^{225}(1-1/y)^j/j\), also at \(y=2\). The omitted
positive tail is at most \(2^{-225}/226\). Integer powers use
multiplication, general positive-base powers use log and exponential.
For \(\pi=6\arcsin(1/2)\) the successive series ratios are
\((2j-1)^2/[8j(2j+1)]<1/4\). After 120 terms adding two copies
of the last arcsine term to the sum multiplied by six bounds the
entire omitted tail. The tests include an independent Machin formula.

## 1. Contact sign from exact polynomials

The [early edge](../../turn-reconstruction/boundary/README.md) must
supply the joint intervals in
[the exterior proof](../../../paper/stage4_mass/exterior.tex),
with both touching boxes at each seam, the divided initial entry below
.0077, and \(.26958<k_b<.50332,\ |n|\le.340,\ |W|\le.202\).
For \(z=e^{-\xi/4}\) and \(f=z^{10}\), consider a first contact
\((Q-fW)/(1-f)=C=.35\). Sign reversal gives the other contact.
Radial integration of \(q_\xi=Q-q\) gives
\[
 q=p+z^4(n-p)+2(z^4-f)(W-p)/3,\qquad |p|\le C .
\]
Here \(p\) labels the average of the divided wave on the radial
segment independently of the family parameter. The three weights
are nonnegative and sum to one. Thus \(2q^2\le.245<1/4\).
In \(d_\xi=1-(1+2q^2)d\) and \((\log g)_\xi=2q^2\), comparison
with constant sources \(c_i=i/4\) encloses \(k\) and the shifted
speed independently between the endpoints
\[
 D_i=1+k_b+(c_i-k_b)z^{4+i},\quad h_i=(1+c_i)(1+k_b),\quad
 K_i=h_i/D_i-1,\qquad X_i=z^{4-i}D_i/(1+c_i).
\]
The speed comparison follows by integrating \((rb)_r=g\).
With \(\mathcal F(k,Q,q)=(2k-1)Q+2(1+k)q^3-3kq\), the sign
to test is that of
\[
 H(K,X)=X\mathcal F(K,C+f(W-C),q)
 -f[\mathcal F(k_b,W,n)+\tfrac52(1-X)(C-W)].
\]
Indeed differentiation of the quotient along
\(\partial_s+(1-X)\partial_\xi\) gives \(H/(1-f)\) at contact.
Separate affinity reduces the sign to all four corners.

[contact.py](contact.py) constructs the sparse polynomial
\(D_i H(K_i,X_j)/z^{4-j}\) directly, replacing
\(D_i\mathcal F\) by
\((2h_i-3D_i)Q+2h_iq^3-3(h_i-D_i)q\).
To divide by \(1-z\), replace each \(z^r\) by
\(-\sum_{k<r}z^k\), since the polynomial vanishes at 1.
The code multiplies back exactly and checks the separate degrees
\((33+j,2,3,3,3)\) in \(z,k_b,n,W,p\).
For a degree \(m\) direction restricted to \([a/D,b/D]\), the
degree-\(m\) Bernstein ordinate at index \(r\) of the monomial of
degree \(i\), multiplied by \(m!D^m\), is
\[
 D^{m-i}r!(m-r)!\sum_t
 \binom{i}{t}\binom{m-i}{r-t}a^{i-t}b^t .
\]
This follows by homogenizing the power with the missing
\(m-i\) factors of the sum of the two barycentric coordinates.
The integer coordinate transforms commute. The calculation restricts
both radial halves, all eight metric boxes, both signs of \(n\),
the full symmetric \(W\)-interval and four equal parts of
\([-.35,.35]\) for \(p\). Every one of 3,391,488 ordinates on
512 boxes is at most \(-1114451/976562500<-.001\).
The worst box has \(i=j=0\), \(z\in[.5,1]\) and the highest
metric strip. Positivity and partition of unity of the Bernstein
basis give the same bound on the full continuum.

At the edge \(D_i\to1+c_i\), and \((1-z)/(1-f)\to1/10\).
The upper derivative bound thus extends with limit at most
\(-.001/12.5\). In the transport numerator the true divided wave
can be replaced by its contact value in this limit, since
\(|1-X|/(1-f)\) stays bounded by the speed equation and the wave
is continuous. The negative derivative excludes first equality,
including the moving endpoints. Thus \(|Q|,|q|\le.35\) throughout
this exterior comparison, and \(2q^2<k_b\) keeps the radial metric
between 0 and \(k_b\). Continuation out to the whole launch cone
uses the regularity argument in the exterior proof.

## 2. Post-launch parameters

The [periodic reconstruction](../periodic/proof.md) supplies the following
four caps on \(1\le v\le V_*=2\cdot10^{17}\). The harmonic is a real
first harmonic of frequency \(\pi/T\) in \(iT-\log(3000v)+8\).
The defect is the uniform difference of \(Q(0,v)\) from that
harmonic. The last column is the energy at the cylinder.
For \(v>V_*\) use \(|Q(0,v)|\le.35\) from §1.

| Launch | \(\lvert Q\rvert\) | Harmonic amplitude | Defect | \(Y_1(0)\) |
|---|---:|---:|---:|---:|
| Original | .00284 | .00253 | .00031 | .00018 |
| Narrow start | .002770 | .002524 | .000246 | .000159 |

The [scalar calculation](inequalities.py) takes the following exact
decimal rationals. Symbols are those of the
[barrier proof](../../../paper/stage4_mass/barriers.tex).
\(H_f\) replaces .025 in the far bound
\(k\le H_f/x+2.001 F^2\). Set \(X(s)=(1+b_*s)^h\).
Here \(s\) is the time at which the incoming ray crosses \(x=1\).

| Parameter | Standard | Refined | Enhanced |
|---|---:|---:|---:|
| \(Y_*\) | .011 | .0069 | .006 |
| \(A\) | .0035 | .0032 | .00305 |
| \(B\) | .00345 | .0016 | .0013 |
| \(N\) | .1084 | .085 | .079 |
| \(H\) | .0266 | .0174 | .015 |
| \(D_2\) | .00023 | .00013 | .00013 |
| \(H_f\) | .025 | .015 | .0138 |
| \(b_*,h\) | 1.5, .54 | 1.8, .55 | 1.8, .55 |
| \(K,M\) | .0272, .1141 | .018, .0905 | .0154, .0842 |

### Near labels

Assume \(Y_1\le Y_*\) up to a finite escaping cut. In cylinder time
\(dt=b_1\,du\), put \(y=x/(t+x)\), \(\chi=v/(t+x)\).
Until first equality test \(|Q|<Ay+B/x^2\) for labels \(v\le V_*\).
Here \((xq)_x=Q\) implies \(|q|\le Ay+n_1/x\) with
\(n_1=|q_1|+B<N\). Instead of subsequently using independent
worst cases for the two parts of the energy, retain
\[
 1-d_1+2n_1^2\le C_0=2(\sqrt{Y_*}+B)^2
\]
by \(1-d_1\le-\log d_1\).
Integrating \((x(1-d))_x=2dq^2\) gives
\(1-d\le(C_0+4NAy\log x)/x+2A^2y^2\).
The cross term is bounded by
\(.0023/x+(2NA\cdot.736)^2 y^2/.0023\), since
\(\sup\log x/\sqrt{x}=2/e<.736\).
Write the resulting coefficients as \(f_0,f_2\). After division
by \(1-f_0-f_2>0\) these are below \(H,D_2\), respectively.
Hence \(k\le H/x+D_2 y^2\).

With \(c_b=b/b_1\), radial integration of \(x(\log c_b)_x=k\)
gives \(c_b\le e^H(1+x/t)^{D_2}\). More generally a bound
\(c_b\le c_0(1+x/t)^\delta\), \(c_0\ge1,\ 0<\delta<1\)
integrated backwards along a ray from its initial radius \(v\)
gives \(\chi\le c_0(1+\chi)^\delta/(1-\delta)\). In fact, writing
\(u=t/(t+x)\), the first bound is
\(1-u+c_0(1+\chi)^\delta u^{1-\delta}/(1-\delta)\), increasing
up to \(u=1\). The ratio \(\chi/(1+\chi)^\delta\) is strictly
increasing. The code excludes \(\chi\ge1.05\).

The transport source is
\(\mathcal R=2kQ+2(1+k)q^3-3kq\). Weighted Cauchy–Schwarz
and \(2(1+H+D_2)(A^2/D_2+N^2/H)<3\) bound the two opposite
scalar terms together by \(3(H/x+D_2y^2)|q|\). On an incoming
segment use \(y_\xi\le\min(1,\xi/(t+x))\) for earlier radii
\(\xi\), since \(t+x\) is nonincreasing. Integrating
\(\mathcal R/\xi^2\) and splitting at \(t+x\) yields
\[
 |Q-(x/v)Q(0,v)|\le Jy/x+J_3/x^2+7.5D_2Ay,\quad
 J=5HA+.607D_2(2B+3N),\quad J_3=H(2B+3N)/3 .
\]
For the .607 factor the extremum of \(y(\log(1/y)+1/2)\)
is \(e^{-1/2}<.607\). Every case satisfies
\(Q_{\max}+J+7.5D_2A<A\), \(J_3<B\). This is strict even at \(v=V_*\).

### Distant labels

Use \(a=.9999,\ \beta=8.01,\ w_0=.3501,\ c=2.001\) and
\[
 F(y)=\frac{w_0y^a}{\sqrt{1-(\beta/a)w_0^2(1-y^{2a})}}.
\]
The code checks \(\beta w_0^2<a\) and
\(w_0/\sqrt{1-(\beta/a)w_0^2}<2.62\).
Then \(yF'=F(a-\beta F^2)>0\) and
\(.35 y\le F\le\min(w_0,2.62y^a)\). Test simultaneously
\(\chi<4,\ |Q|<F+B/x^2\). Both hold initially and in the near
region. At a fixed point of this closed bootstrap freeze \(F\)
at its endpoint value, bounding \(|q(t,\xi)|\le F+n_1/\xi\)
on the radial segment down to 1, including all near labels.

Set \(f=1-d,\ f_c=2F^2/(1+2F^2)\). The equation
\((\partial_{\log\xi}+1+2F^2)(f-f_c)=2d(q^2-F^2)\)
has positive kernel \((\xi/x)^{1+2F^2}\le\xi/x\). It gives
\[
 f-f_c\le\Delta=(C_0+4NF\log x)/x,\qquad
 k\le 2F^2+\frac{(1+2F^2)^2\Delta}{1-(1+2F^2)\Delta}.
\]
For \(x\le10^9\), \(\chi\le4\) gives
\(F\le2.62(4\cdot10^9/V_*)^a<5.25\cdot10^{-8}\).
Substitution of this cap and \(\log(10^9)\) bounds the fraction
by \(H_f/x\). For larger \(x\), use monotonicity of
\((\log x)/x\) and \((\log x)/\sqrt x\) to check
\(\Delta<5\cdot10^{-9}\) and \(2N\log x/\sqrt x<.00017\).
Thus \(\Delta\le(C_0+.00017)/x+.00017 F^2\), and
\((1+2F^2)^2\le1+4.5F^2\). Dividing by
\(1-(1+2w_0^2)5\cdot10^{-9}>0\) proves the claimed bound on \(k\).

For both label ranges \(k\le\max(H,H_f)/x+\min(.246,14y^{2a})\).
Integrate against \(dx/x\), splitting at \(t/8\). The result gives
\(c_b\le2(1+x/t)^{1/4}\), since
\[
 \exp[\max(H,H_f)+14/(2a8^{2a})+.246\log8]<2.
\]
The speed test excludes \(\chi=4\).
For the scalar inequality use
\(\mathcal D=(x/c_b)\partial_t-x\partial_x\).
Since \(\mathcal D y\ge-y\), it suffices at contact that
\(|\mathcal R|<(1-a)F+\beta F^3+3B/x^2\).

* For \(F\le\tau/x,\ \tau=.0005\), use
  \(xk<k_0=H_f+.00001\), \(x|Q|<Q_0=\tau+B+.000001\),
  \(x|q|<q_0=\tau+N+.000001\). The bound
  \(2k_0Q_0+\max(2(1+k_0)q_0^3,3k_0q_0)<3B\)
  prices \(x^2|\mathcal R|\).
* Otherwise \(x>2\cdot10^6\) by \(F\le2.62(4x/V_*)^a\).
  First clip \(k\) to \(cF^2\) from above, then \(Q,q\) to
  \([-F,F]\). The clipped source costs at most
  \([2c+\max(2(1+cw_0^2),3c-2,2c\sqrt{c/2})]F^3<\beta F^3\)
  by testing the endpoints and the stationary points of the odd cubic.
  During clipping \(|Q|\le1.001F,\ |q|\le\min(.351,218F)\).
  The three changes cost at most \(H_f/x,B/x^2,N/x\) in the
  respective input variables. Differentiating the source in those
  directions bounds the total change, in units of \(F/x\), by
  \[
   H_f(2.002+3\cdot218)
   +N\max(6(1+cw_0^2)(.351)218,3cw_0)+2cw_0 B<79.
  \]
  As \(79/x<1-a\), this closes the large case.

These arguments exclude a simultaneous first equality of either
bootstrap inequality on each finite incoming truncation.

## 3. Pricing the projection

On a ray crossing the cylinder at \(s\), take \(1\le x\le X(s)\).
Here \(1+s\le t+x\), \(X(0)=1\), \(0<X'\le b_* h<1\).
Concavity gives
\[
 \sqrt{x} y\le (1+b_*s)^{3h/2}/(1+s)
 \le \max(1,3b_*h/2)<1.5 .
\]
For distant labels \(1+s>V_*/4\). Use instead
\[
 \sqrt{x} F\le f_*=2.62\,b_*^{h(a+1/2)}
                 (V_*/4)^{h/2-(1-h)a},
\]
with strictly negative exponent of \(V_*/4\). The checks
\[
 \max(H+2.25D_2,H_f+c f_*^2)<K,\qquad
 N+\max(1.5 A,f_*)<M
\]
prove \(xk<K\) and \(\sqrt x|q|<M\) throughout the moving region.

The following details give the dependence on the parameters of
[the projection proof](../../../paper/stage4_mass/cylinder.tex).
Set \(Z=-xD\psi/b,\ W=q-Z,\ P=Q+kq,\ D=\partial_u-b\partial_x\),
and \(A_b=2(1+k)q(q+Z)-k\). Use \(\ell=\log x\) at fixed
incoming label, \(a_b=\lambda/\lambda_1\), so
\((\log a_b)_\ell=k\) and \(1\le a_b\le e^K\).
Here \(\lambda\) is the radial derivative in launch label.
Write \(\varpi=P(s,X)/X,\ \delta=q-q_1/(a_b x)\),
\(G_b=-kq^2-(k-\log(1+k))/4\).
The two differentiated products \(a_b qP,a_b\delta P\) give
\[
 q_1P_1=q_1\varpi-\int_0^{\log X}x\partial_sG_b\,d\ell
  +\int_0^{\log X}a_b(kW^2/2-2k\delta P-\delta A_bW)\,d\ell .
\]
Integrated over crossing times up to \(S\), the derivative term
costs at most \(KM^2+K^2/8\), since
\(0\le-G_b\le(KM^2+K^2/8)x^{-2}\) and \(X'G_b\le0\).

Set \(U^2=\int_0^S W_1^2 ds,\ I^2=\int_0^S X\varpi^2 ds\).
Use the norm on the region with squared measure
\((a_b/x)d\ell\,ds\). Integrating
\(k_\ell=(1+k)(2Z^2-k)\) gives
\(\int x Z^2 d\ell\le D_*=K/2+K^2/4\) on each ray.
Then \(x|A_b|\le L_*+N_*\sqrt{x}|Z|\) with
\(L_*=\max(K,2(1+K)M^2),\ N_*=2(1+K)M\).
The weighted kernel mapping \(W\) to \(\delta\) is dominated
by \(e^{-3u/2}\) for log-distance \(u\ge0\). Its \(L^1,L^2\)
norms are \(2/3,1/\sqrt3\). Thus the last integral costs at most
\(R_1\|W\|^2+R_2\|W\|\|P\|\) with
\[
 R_1=K/2+2L_*/3+N_*\sqrt{D_*/3},\qquad R_2=4K/3.
\]
Integrate \((a_b^2P/x)_\ell=-a_b^2 A_bW/x\) from the moving
edge. The integral and maximum of \(e^{-2u}(1-e^{-u})\)
on \(u\ge0\) are \(1/6,4/27\). The resulting two kernel bounds give
\[
 \|P\|\le C_I I+C_W\|W\|,\qquad C_I=e^{2K},\qquad
 C_W=e^{3K/2}(L_*/\sqrt6+N_*\sqrt{4D_*/27}).
\]
For the reverse bound \(dx/ds|_u=a_b\ge1>X'\), so outgoing rays
traverse a single interval from \(x=1\). The Jacobian
\(a_b ds=b\,du\) and \(xW_x=P-kW\) give damping
\((1+k)/2\) for \(\sqrt{b/x}W\). The kernel \(e^{-u/2}\) has
integral 2, yielding \(\|W\|\le U+2\|P\|\).
All parameters used here depend only on the respective bootstrap row.

As \(2C_W<1\), substitute the resulting two affine upper bounds into
\(2R_1\|W\|^2+2R_2\|W\|\|P\|\), getting \(rU^2+c_1 UI+q_*I^2\).
The program checks \(r<1\) and evaluates
\(\sigma=q_*+c_1^2/[4(1-r)]\).
Completing the square absorbs \(U^2\) in
\(dY_1/ds=2q_1P_1-W_1^2\). Consequently
\[
 Y_1(S)\le D_0+2\int_0^S q_1\varpi\,ds,\qquad
 D_0=Y_{\rm launch}+2(KM^2+K^2/8)+\sigma I_{\max}^2.
\]

### Incident integrals and late pairing

For all cases \(L=e^{14T}<V_*\), \(p_1=(1+K)A,\ p_3=B+KN\).
The near source bound gives \(|\varpi|\le p_1/(1+s)+p_3/X^3\)
on near rays. On far rays replace the first term by
\(2.62(1+K)(1+s)^{-a}\). Define \(r_j=2a-1-hj>0\) and
\[
 f_j=[2.62(1+K)+\mathbf1_{j=0}p_3]
       \sqrt{b_*^{hj}/r_j}(V_*/4)^{-r_j/2}.
\]
These are \(L^2\) bounds with weight \(X^j\) on the far terms,
using \(X^j\le[b_*(1+s)]^{hj}\). For \(j=0\) use \(3h>a\)
to include the inverse cube. For \(j=1\) integrate that cube
separately on the full half-line. Thus
\[
 I_{\max}=p_1\sqrt{b_*^h/(1-h)}
          +p_3/\sqrt{b_*(5h-1)}+f_1.
\]

On \(v\le L\), \(ds=\lambda_1dv\le dv\) and \(1+s\le v\).
The absolute value of the first harmonic has period \(T\) in \(\log v\).
The integral with weight \(dv/v\) costs at most fourteen such
periods times the mean absolute value.
Using \(X\ge(1+s)^h\) for the other terms gives
\[
 E=\int_{v\le L}|\varpi|\,ds
 \le 14T\left[2G_{\max}/\pi+7.5D_2A+\text{defect}\right]
       +(J_3+KN)/(b_*(3h-1))+(J+KA)/h .
\]
Here the harmonic and defect prices are from §2.
For \(L<v\le V_*\) use \(1+s>L/1.05\) and \(1+b_*s>L\),
the latter checked at \(1+s=L/1.05\). The inward wedge inequality
on \(x=1\) gives
\(\int q_1^2\,ds\le[2\alpha(1-2Y_*)]^{-1}\) where
\(\alpha=.004 e^{-4T}/3000\).
It follows by integrating the nonnegative divergence
\[
 \partial_u(dq^2/x^2-m/x^3)-\partial_x(bdq^2/x^2)
   =bd[(q+Z)^2+2q^2Z^2]/x^3
\]
and using the mass floor on the moving inner edge. The bound
on the late pairing by Cauchy–Schwarz therefore is
\[
 B_{\rm late}\le
 \frac{2}{\sqrt{2\alpha(1-2Y_*)}}
 \left[p_1\sqrt{1.05/L}
      +p_3 L^{1/2-3h}/\sqrt{b_*(6h-1)}+f_0\right].
\]

The early portion is an initial interval in \(s\). On it
\(q_1^2\le Y_1\le D_0+2\int_0^s\sqrt{Y_1}|\varpi|\,ds'\).
The square root of the right side has derivative at most
\(|\varpi|\). Integrate first on this interval, then add the late
pairing. Thus \(Y_1\le(\sqrt{D_0}+E)^2+B_{\rm late}<Y_*\).
Every check is on the exact dyadic endpoints. The displayed
upper bounds below are rounded independently for orientation.

| Term | Standard | Refined | Enhanced |
|---|---:|---:|---:|
| \(\sigma\) | .721667 | .422189 | .350666 |
| \(I_{\max}\) | .010563 | .008293 | .007664 |
| \(E\) | .053929 | .049634 | .047358 |
| \(D_0\) | .001154 | .000585 | .000458 |
| \(B_{\rm late}\) | .001299 | .001212 | .001173 |
| \((\sqrt{D_0}+E)^2+B_{\rm late}\) | .009025 | .006661 | .005898 |

This strict improvement excludes a first equality by continuity.
The small initial energy and the quantitative contact results
apply before any assumption of a global energy bound.

## 4. Returning to physical scale

Use \(|\mu-100.15346556405219474910905|<5.5\cdot10^{-14}\),
\(|\eta-1|<1.12\cdot10^{-15}\). The program checks
\(43/115<\gamma=T/\log\mu<.374\) and uses its full interval.
Let \(Y_+\) denote the unrounded computed bound in any row.
On the cylinder \(2m\le1-e^{-2Y_+}\). For each fixed member
the finite-radius limit agrees with the final Bondi mass in these
units by the limiting argument cited above. Since
\(\eta p\mu^n\ge.0003322\) and \(R=3000e^{4T}R_n\),
\[
 \frac{M_f}{R_0p^\gamma}
 \le 1500(1-e^{-2Y_+})e^{4T}
                  (\eta/.0003322)^\gamma .
\]
The upper endpoints are below \(527439.713,390185.452,345754.601\)
respectively. Replacing \(.004\) in \(\alpha\) by the older
\(.0028\) and using \(\sigma=.722,.721666026789\) in the standard
row also proves the ceilings 542130 and 542124. With \(.0034\)
and .722 it proves 534000. The price uses no displayed rounded
intermediate upper bounds.

## 5. End estimates and algebra

[The end calculation](end.py) uses the
[spacelike end construction](../../../output/verification/reduced/spacelike_end.md).
In original radius units let \(D\ge1\) bound the initial Bondi
mass and tail constant in absolute value. The actual premises
.1522 and .035 permit \(D=1\). For \(V\ge1024D\) choose the
short trace there as in that construction. The boundary ODE gives
\(m_b/D\le1+2+8/1024=385/128\).
For the four-component fixed point use radius \(1/4\) and
the maximum norm after scaling mass and \(r\psi\) by \(D\).
The code propagates pairs of absolute and Lipschitz bounds by the
product rule and the reciprocal bound
\((B,L)^{-1}\leadsto(1/b,L/b^2)\) when the positive floor is \(b\).
In particular the radius ratio and both null derivatives have
pair \((5/4,1)\) and floor \(3/4\). The integral of
\((v+s)^{-3}\) from zero to infinity in \(s\) equals \(1/(2v^2)\).
Propagating the four integrals gives \(d\ge16245/16384\),
displacement \(\le695/25992\), Lipschitz constant
\(\le189125/1111158<.171\), and ADM mass below \(3.03D\).
With the optional shorter trace \(\|F_b'\|_2\le2^{-12}\),
the difference of ADM and initial Bondi mass in units \(D\)
is at most
\[
 \left[2^{-12}+\frac{88960/3249}{\sqrt3\,1024^{3/2}}\right]^2
 <5.28\cdot10^{-7}.
\]
This uses the ADM and null flux identities, which require the
regularity and matching argument for the end.

[The exact symbolic checks](identities.py) use sparse Laurent
polynomials over rational coefficients. Each equality is verified
by coefficient cancellation after the indicated substitutions.
Only monomials can be inverted. In particular the escaping rectangle
calculation permits \(d=0\), and imposes the two spatial constraints
only after deriving their propagation. The cylinder checks use the
regular escaping side. With \((x,d,q,Q,Z,b)\) they test the virial
divergence, incoming and outgoing equations and projection products.
The future compactification is checked using \(z=1/x\).
For the spacelike end set \(s_0=\sqrt d,\ B=2a\lambda/d\), with
\(s_0\) a formal positive variable distinct from the time coordinate.
Differentiate the mass identity \(m=r(1-s_0^2)/2\) using the null
fluxes. In coordinates \((s,v,\cos\theta,\varphi)\) form the
Christoffel symbols from the four-dimensional metric and verify all
16 Ricci entries and the scalar wave equation. Only mixed second
derivatives of \(\log B\) survive the Ricci contraction. The two
pure connection derivatives that cancel identically occur once
with each sign in the same diagonal entry. The program also checks
the metric, normal and induced curvature identities for the end.
The list of 61 equalities records algebraic checks. The existence,
gluing and limiting theorems require separate analytic arguments.
