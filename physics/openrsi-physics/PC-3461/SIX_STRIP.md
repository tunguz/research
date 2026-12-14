# A complete upper strip from the six-z exclusion

**Computer-assisted theorem.** In the notation of the
[projected discriminant](PROJECTED_STRIP.md), let
\[
 d_6=(52/128)^2=169/1024,\quad
 K_6=K(d_6)=0.0437721262148916249\ldots,\quad
 K(d)=8m^3(1-m)^2(1-2m),\quad m=(1+d^2)/3 .
\]
For \(K_6\le K<32/729\), both \(B^J_+(K)\) and \(B^J_-(K)\)
vanish. Every prescribed signed level \(c\ne0\) then has one
nonconstant regular stable shot, a simple zero. The strip covers
about \(0.281625\%\) of the full angular range, a factor of
\(1.61265\) in width over the [preceding strip](TAPERED_STRIP.md).
These results are outside Lean.

We need only the band
\[
 (49/128)^2\le d\le (52/128)^2,\qquad .0214<z=d^2<.0273 .
\]
Use [the canonical coordinates](ADS_INNER.md) with \(\lambda=1\),
\(u=zU,\ e=zE,\ M=-U,\ X=U+.75zE^2,\ N=-X,\)
\(B=Z+dRE/2,\ Y=p+1.5dEB\). Below \(t\) denotes canonical time.
By the [volume and direction exclusions](DEEP_FLOW.md), only
\[
                    M_i=V/z>6,\qquad |c|<11/32                 \tag{1}
\]
need testing on this band. We establish a signed comparison along
the affine curve and an additional lower barrier for \(Y\).
The barrier substantially shortens the integration to a cut where
the incoming tangent cone applies.

## 1. State and cone

Use [the varying-width test](TAPERED_STRIP.md#1-a-cone-with-varying-widths)
for \(.14\le d\le.17\), now with the guards
\[
 M\le4,\quad p\le5.5,\quad |E|\le2.5,\quad R\le1.2,
\]
and the widths
\[
 K_0=2.45-.28M,\qquad C=5.40-.45M,\qquad a_*=8.40-3.65\sqrt M .
\]
The [replay](six_strip.py) checks the original state bounds
through \(d=.17,\ M=4.25,\ |E|=2.5\). The forward exit proof
remains valid with \(g=2.60\). In its estimate of the squared
angular radius replace \(.0225\) by \(.0289\), still giving
\[
 \frac{2+2.4(1+.0289\cdot2.60)}
 {2.3-2.4(.14+.75\cdot.0289/3.08)}<1.7^2 .
\]
The two varying-width derivative contributions to the face
checks are \(.28Mq\) and \(.45Mq/C\), where \(q=p/M\). The
checks include \(P>.10\) for \(M\le.5\) in the notation of the
previous test. The cone then excludes a stable tangent.

## 2. Reverse comparison and transfer

Use the [reverse proof](ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
with \(A_0=1.115,\ B_0=.138\) and crossing \(dR=1.8\). For \(R\le2\),
\[
                0<N<A_0/B_0,\qquad Y<N\sqrt{A_0-B_0N}.         \tag{2}
\]
To initialize, at sufficiently late times the original \(d_*=.17\)
row gives \(Y\le1.052M-.75z L E^2\), with \(L>.9,\ E^2\le.67 M\).
Then \(Y<1.055N\) and \(1.055^2<A_0\). Up to contact
\(Y<4,\ |E|<1.66,\ M<8.08+.75(.0273)(1.66)^2<8.14,\ p<5\)
as in that proof. The sign check uses 4,803 cells.

Use the same 512 steps to \(dR=1.8\) as the preceding strip,
with the trial upper bound \(Y_j+.15\). They give
\[
           M<8.82,\quad Y<6.11,\quad p<10,\quad |e|<1.57d^{3/2}.
\]
Thus \(.965<e^\chi<1.075,\ z|Z|\le z\sqrt{(36/d+3.23)/3}<.235\).
At the crossing \(Q_x/(2\sqrt Q)>.965(1.8-.33\cdot.235)>1.66\),
so \(x<1/4\). Use the [axis transfer](ALL_CONE.md#6-short-transfer-to-the-axis)
from \(x=1/4\), with \(u_s<10.8d^3\) and \(13.2\) in the energy
test since \(2(1.075)(6.11)<13.2\). The physical bounds there
apply because the preceding estimates are stronger.
The exact \(d\) interval has midpoint \(5105/32768\) and radius
\(303/32768\). This gives
\[
          -10<\mu=-M_i\le0,\qquad |\nu|=|e_i|/d^{3/2}<2.
\]

## 3. Signed affine comparison

Let \(a=3m/(4-2m)\), so
\(\nu=(h_i-h_A+a z\mu/3)/d^{3/2}\).
Use the [affine inverse formulas](MIDDLE_FLOW.md#1-the-two-directions)
\(h_{\rm aff}=F^{-1}(\mathcal U)-\mathcal U/2\) and
\(h_{\rm aff}''=-F''/(F')^3\). At \(A\) one has
\(h_{\rm aff}'(\mathcal U_A)=-a/3\), by substitution of \(g=m\).
Along the affine segment from \(\mathcal U_i\) to \(\mathcal U_A\),
\[
 .277< m\exp(-2V/3)\le g\le m<.343,\qquad .0437<K<.044,
\]
using \(F'\ge1.5,\ V<.273\).
On 32 bins of \(g\), bound
\(b=1-(1+K/(g^3(1-g)))^{-1/2}\) by 12 bisections of \([0,1]\)
with rational signs. The replay gives
\(.011\le -h_{\rm aff}''/2\le.035\).
By (1) and Taylor's formula at \(\mathcal U_A\),
\[
 |\nu|\le(11/32+.035V)\sqrt d\,|\mu|<.356\sqrt d\,|\mu|<1.5 .
\]
For the [variation at fixed direction](PROJECTED_STRIP.md#1-direction-tested),
\(\delta\mu=\mu\) and
\[
 \delta\nu-\nu=d^{-3/2}
   \big[-Vh_{\rm aff}'(\mathcal U_i)-h_{\rm aff}(\mathcal U_i)+h_A\big]
 \in -[.011,.035]\sqrt d\, z\mu^2 .
\]
This time expand at \(\mathcal U_i\). The interval used for the
coefficient has midpoint \(.023\) and radius \(.013\).

## 4. Potential and energy

Use the [rational moments](TAPERED_STRIP.md#3-bounds-on-the-potential)
with degree nine on \(|v|\le.85\). The errors for both the exponential
and \((e^v-1-v)/v^2\) after removing the first two terms and dividing
are at most \(3(.85)^8/10!<10^{-6}\).

On \(-.273\le u\le0,\ |e|\le.14\), use 8, 1, 64 bins in \(z,u,e\).
We obtain \(D_{UU}>.51\). To bound \(D_U(0,E)-2\), sum the
exponential remainders of the four terms after removing constant
and linear terms. In the notation of the replay this gives
\[
 D_U(0,E)-2=zE^2\sum_j v_j x_j y_j^2
           \frac{\exp(y_j e)-1-y_j e}{(y_j e)^2}\le0
\]
with removable quotients. Consequently \(D_U(U,E)\le2\).

The regular germ now has cut \(t=1.5d\) and degree 20, using
the [previous tail bounds](ADS_INNER.md#validation-of-the-series).
For exponentials use argument norm at weight \(1/32\) at most
\(.85\), through degree 28. The factored tail is bounded by
\(12(.85)^{26}/29!<2^{-70}\). Require \(|e|<.14\) on the germ
by a coefficient sum or by testing 64 subintervals. We have
\(e^\chi<1.1\), so the proper distance to the cut exceeds
\(1.5/1.1>\pi/3\). The transfer from §2 then gives \(|e|<.106\)
afterwards since \(1.57 d^{3/2}<.106\).
As before \(M\le10,\ -1<R\le\coth t,\ -10\le X\le2\).

On \(-.273\le u\le.055\), the moment enclosures in 4, 12, 16 bins
of \(z,u,e\) are

| Expression | \(|e|\le.106\) | Additional bound at \(|e|\le.03\) |
|---|---|---|
| \(D_{UU}\) | \([.60,.96]\) | |
| \(D_{EE}\) | \([14.76,27.1]\) | |
| \(D_{UUU}/z\) | \([.332,.500]\) | |
| \(D_{UUE}/z\) | \([.78,1.10]\) | |
| \(D_{UEE}/z\) | \([-2.05,.671]\) | \([-1.26,-.15]\) |
| \(D_{EEE}/z\) | \([-85,-27]\) | \([-64,-40]\) |

Also \(1.8<\Omega<1.826,\ .804<\eta=6h<.816\).
In particular \(D\ge-2M+7.38E^2\) by the sign of \(D_U(0,E)-2\).
A stronger estimate is available for the weighted angular radius.
Write \(D_0(U)=D(U,0)\). By the last column,
\(D_{EE}(U,0)\ge D_{EE}(0,0)=6\Omega^2\) for \(U\le0\). Hence
\[
 D\ge D_0(X)-2.1zE^2-.55zM^2|E|
                  +(3\Omega^2-85|e|/6)E^2.
\]
Indeed \(D'_0\le 2+.96\max(0,X)\) on the interval from \(U\)
to \(X\le.75 zE^2\le.75\), so \(D_0(X)-D_0(U)\le2.1zE^2\).
Using \(.55zM^2|E|\le.40E^2+.20z^2M^4\), we get
\[
       7.70tE^2+3t B^2
        \le 2tRY-tD_0(X)+.20t z^2 M^4 ,
\]
since \(3\Omega^2-85(.106)/6-.40-2.1(.0273)>7.70\).

## 5. Differential enclosures

Use the [signed cubic formulas](TAPERED_STRIP.md#4-signed-taylor-bounds-in-the-inner-solver).
The intervals for \(J,J',J''\) now use midpoint \(.416\) and radius
\(.085\) in place of \(.42\) and \(.071\).
For \(|e|\le r\) take constants as follows.

| \(r\) | \(c_2\) | \(c_3\) | \(C_3\) | \(C_E\) | \(C_S\) |
|---|---:|---:|---:|---:|---:|
| .106 | 2.05 | 85 | 3.73 | 11.2 | .88 |
| .03 | 1.26 | 64 | 2.85 | 8.6 | .68 |

Here \(c_2,c_3\) bound \(|D_{UEE}|/z, |D_{EEE}|/z\).
For the half-difference \(B_*\) there we get
\[
 \begin{aligned}
 |B_*|&\le s|E|,\qquad s=.55(.273)+(c_2/4+.18)r,\\
 |(B_*)_E|&\le b,\qquad b=.55(.273)+(c_2/2+.36)r,\\
 |(B_*)_U|&\le(1.1r+.375r^2)/2<.061.
 \end{aligned}
\]
These are the same integral estimates with \(D_{UU}\le.96\).
Consequently the \(H_0\) bounds are
\[
 |H_0|\le.14M^2|E|+C_3|E|^3,\quad
 |(H_0)_E|\le.14 M^2+C_E E^2,\quad
 |(H_0)_U|\le.275M|E|+.22E^2.
\]
Indeed \(c_3/24+.75s<C_3,\ c_3/8+.75(b+2s)<C_E\).
For the \(U\) derivative subtract \(-.69z\) in the \(D_{UEE}\)
remainder, giving \(1.361/8+.75(.061)<.22\).
The radial error uses \(c_2/4+.36<C_S\) for the coefficient
of \(zE^2\). In its variation \(c_2/2+.75(.96)<1.8\).
In the [angular norm](ADS_INNER.md#angular-norm) use \(c_2,c_3\)
in place of \(1.4,68\), with \(1.2\) for the previous \(1.1\).
As before \(|D_U|\le 2.05+1.2M\) by the moment bounds.
Use the exact multiplier \(1.5\) in
\(|\delta U|\le|\delta X|+1.5 z |E|\,|\delta E|\).
The smaller row requires the full step enclosure for \(|e|\)
from the weighted angular radius to be below \(.03\), with
positive products widened as before.

## 6. A lower barrier and a sharper step comparison

Apply (2) from \(t=.56\) onward. For \(N\) in a subinterval of
\([0,8.080]\) use the upper bound \(v\sqrt{1.1152-.13799v}\)
with \(5.3865\) clamped to that interval as \(v\).
This is valid by the [previous clamping argument](TAPERED_STRIP.md#5-radial-intersections-and-acceptance),
now with error below \(.000027\) in the maximizer.

For \(t\ge1\), \(R\le1.32\). When \(R\ge0\), (2) and the energy
bound give \((7.38-1.5z)E^2\le(2+2.64\sqrt{1.115})N\).
For \(R<0\) use \(D\le0\). Thus \(E^2\le.655N\).
We claim for \(N\le6\) that
\[
       N\sqrt{.89-2N/15}\le Y\le N\sqrt{1.116-2N/15}.
\]
The upper barrier follows from (2). For the lower one the
original \(.17\) cone gives it strictly at late times since
\(Y\ge Mf-.75zLE^2-1.90zM\),
\(f,L\to1\) and \(M\le1.014N\).
Starting with \(N\le6\), monotonicity of \(M\) keeps \(N<6.1\).
Use the [exact contact derivative](ALL_CONE.md#up-to-the-crossing-r2)
with parameters \(.89,2/15\). The sign **must be negative**
for the lower barrier. The replay verifies it in 35 cells on
\(d\in[.14,.17],\ N\in[0,6.1],\ R\in[-1,1.32],\
E/\sqrt N\in[-1,1]\), excluding impossible contacts as before.
This proves the claim by backward continuation.

Use the successive-cut comparison with
\(|N'+Y|/N\le.75z(1.32)(.655)<.022\)
and rate \(1.10>\sqrt{1.116}+.022\).
At cone acceptance the upper bound for \(L\) uses \(h=.134\)
and the lower endpoint for \(N\), by monotonicity in \(hM\).
Other widths and rounding margins follow the preceding strip.
For certain products we enclose the four endpoint products directly,
padding each extreme with the same absolute roundoff bound used
by the interval addition. Under the earlier arithmetic assumptions
this covers multiplication and the final outward addition.
In the regular germ the number of coefficient indices rises from
19 to 21, still within the 4096-operation allowance of
[the original checker](ADS_INNER.md#6-arithmetic-and-replay).

## 7. Replay and conclusion

Run with Python 3, SymPy, Clang C++20 and assertions enabled.

~~~sh
python3 -B six_strip.py
~~~

The six closed boxes cover \(\sqrt d\in[49/128,52/128]\) in three
equal bins, \(\mu\in[-10,-6]\) and both halves of
\(\nu\in[-1.5,1.5]\). The step size is \(1/32\).
The final replay of the [driver](six_strip.py) gave

| Test | Count |
|---|---:|
| Incoming cone cells | 3,491,266 |
| Upper and lower contact cells | 4,803 and 35 |
| Transfer cells | 831,159 |
| Direct inclusions | 89,705 |
| Scalar trials | 726,849 |
| Tangent tests | 231,497 |
| Exclusions including direction cuts | 13,263 |
| Trial steps | 45,688,671 |

These enclosures exclude every stationary point satisfying (1)
on the added band. Together with [the other directions](DEEP_FLOW.md)
and the preceding strip this proves vanishing of both projected
counts. Properness and the [graph at the homogeneous end](PROJECTED_STRIP.md)
give the asserted simple count. The same [compact matching argument](EXTENDED_STRIP.md#5-replay-and-conclusion)
gives one open interval per sign below \(K_n\) in the extended
strip for all sufficiently high orders. At and above \(K_n\)
use the [cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).
This supplies no numerical order cutoff and leaves general connectivity open.

