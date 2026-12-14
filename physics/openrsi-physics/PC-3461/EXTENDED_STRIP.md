# A wider angular interval without detached high-order branches

For ordered axes and \(\Lambda=-1, c=1\), put
\[
 K(z)=8m^3(1-m)^2(1-2m),\quad m=(1+z)/3,\quad
 K_e=K((81/1024)^2)=0.04388928436294655\ldots .
\]
Then \(K_{19}<K_e<K_{20}\) in [resonance notation](HIGH_ORDERS.md).

**Computer-assisted theorem.** For \(K_e\le K<32/729\), every regular
stable cap approaching the positive upper equilibrium has nonzero
stable-test gradient in the plane of axis data at fixed \(K\).
For all sufficiently high orders the completed order surface over
this strip is a disk with only one angular critical point, the
nondegenerate maximum. Every nonempty fiber below that maximum is
one circle. Every non-affine profile in this strip at those orders is
in a component whose closure meets Kerr.

The explicit strip has more than 2.56 times the angular width of the
[previous strip](STABLE_CORRIDOR.md). This is an exclusion via fixed-level
transversality. It does **not** assert a sign for the
[regular-profile cubic](INTERIOR_SUPPORT.md#binary-discriminant).
No effective order cutoff follows from the resonance comparison.
Lower angles and arbitrary finite orders are outside the conclusion.

## 1. The additional band and the radial bounds

Use the variables and identities of
[the previous strip, §1](STABLE_CORRIDOR.md#1-equations-and-common-bounds)
throughout. We only need
\[
 1/16\le d=\gamma\le81/1024,\qquad z=d^2,\qquad\lambda=1.
\]
Thus \(d<0.0792,\ 0.0039<z<0.00627\).
In the replay, quotients containing both variables use
\(z/d=d\le81/1024<0.00627/0.0792\) and
\(z^2/d=d^3\le(81/1024)^3<0.00627^2/0.0792\).
Also \(d\log(1.8/(3.5d))\) is increasing up to \(0.0792\).
In physical coordinates \((u,e)=(zU,zE)\) use two boxes.
The following derivatives of the
[canonical potential](ADS_CANONICAL.md#2-the-slow-equations)
are enclosed by rational intervals in [the replay](extended_strip.py).

| Range | Outer | Tangent |
|---|---|---|
| \(u\) | \([-0.063,0.0126]\) | \([-0.0126,0.0001]\) |
| \(\lvert e\rvert\) | \(\le0.056\) | \(\le0.0095\) |
| \(D_{UU}\) | \([0.72,0.87]\) | \([0.786,0.82]\) |
| \(D_{EE}\) | \([17.14,23.4]\) | \([19.38,20.5]\) |
| \(D_{UUU}/z\) | \([0.41,0.47]\) | \([0.43,0.47]\) |
| \(D_{UUE}/z\) | \([0.85,1.1]\) | \([0.92,1]\) |
| \(D_{UEE}/z\) | \([-1.4,-0.16]\) | \([-1,-0.6]\) |
| \(D_{EEE}/z\) | \([-68,-35]\) | \([-55,-49]\) |

Divide the intervals in \(z,u,e\) into 6, 8, 12 pieces, respectively.
Use the degree-six exponential polynomial with error at most
\(2(0.35)^7/7!<0.00000026\). We have \(1.82<\Omega<1.826\)
and \(0.802\le\eta\le0.804\).

As before, \(M=-U\ge0,\ p=U'\ge0,\ N=M-0.75zE^2\).
When \(M\le10,\ |e|\le0.056\),
\[
 D_U\le2,\quad D\ge-2M+8.55E^2,\quad
 D\ge-2M+0.35M^2+8.4E^2\ge-2.86+8.4E^2,\quad
 |p-Y|\le0.15d(2RY+2.86).                                      \tag{1}
\]
Indeed the cost in \(D_U\) from varying \(E\) is at most
\(1.1M|e|-0.08z E^2\) against \(0.72M\).
Absorb \(0.55z M^2|E|\) in \(0.36M^2\) or in
\(0.01M^2+0.17E^2\). The last bound uses the corrected energy.

For \(-10\le X=-N\le2\) the slow error (3) of the previous strip holds,
\[
 |Y'+N-\eta N^2/4+0.75zR^2E^2|
 \le z(0.04|N|^3+0.14M^2|E|+2.9|E|^3).                        \tag{2}
\]
In fact the half-difference \(B\) in that proof satisfies
\(|B|\le(0.55z M+0.52|e|)|E|\le0.064|E|\), and
\(|B_U|<0.04,\ |B_E|<0.093\).
Thus the [inner differential enclosures](ADS_INNER.md#4-differential-enclosures)
apply with \(8.3\) in place of \(8.4\) in (5) there, and with
\(0.16E^2\) in place of \(0.14E^2\) in the bound for \((H_0)_U\).
Indeed \(8.55-0.2-9\cdot0.75z>8.3\). For the integral remainder in
\((H_0)_U\) subtract \(-0.78z\), at cost \(0.0775E^2\) before
adding the \(B_U\) term. For \(H_0,(H_0)_E\) use
\(68/24+0.75(0.064)<2.9\) and \(68/8+0.75(0.093+2\cdot0.064)<8.8\).
The \(S\) bound still uses \(0.35+0.375\eta+1.8z<0.7\).
For the angular norm \(|D_U|\le2.05+M\) whenever \(z E^2\le1\)
by the lower estimate \(2-0.87M-1.1M|e|-0.7zE^2\).

## 2. Reverse control and transfer to the regular axis

Starting at the positive end continue backwards while
\(M\le10, |e|\le0.056, r=dR\le1.8\).
In the part \(R\le3.5\), this upper bound persists forwards and
\(R\ge-1\) by \(R'\le1-R^2\). The
[half-unit test](STABLE_CORRIDOR.md#first-part-of-the-backward-argument)
gives \(p\le6M\), so \(E^2\le44M/8.55\) and
\(N\le M\le1.026 N\).

For sufficiently late times on a nonconstant shot,
\(|Y-N|<0.026N\). Indeed \(R\le1.2\) there, so
\(E^2\le16.4M/8.55\). From (2) and \(N'=-Y+0.75zRE^2\),
\[
 |(Y-N)'-(Y-N)|\le 0.75z(1.2)(2.2)E^2+o(M)<0.025M
\]
eventually. Integrate back from infinity using that \(M\) decreases.
This avoids a dependence on the tangent bounds below.

### A different upper barrier

Put \(A=1.132, B=0.14, F(N)=N\sqrt{A-BN}\).
We claim \(N<A/B,\ Y\le F(N)\) throughout \(R\le3.5\).
It holds at late times. At contact with \(0<N<A/B\),
\(F'\le1.065\). If \(R<0\), then \(D\le0\) implies
\(N\le M\le2/0.35\), hence also \(|F'|\le1.065\).
Therefore \(R^2+RF'\le3.5(3.5+1.065)\).
In each bin \([l,h]=[j,j+1]/100,\ 0\le j\le808\), let
\[
 f=\sqrt{A-Bl},\qquad
 v=\max(0,(7f+2\cdot1.026-0.35l)/8.4),\qquad w=\sqrt{hv}.
\]
By the corrected energy, \(E^2\le vN,\ |E|\le w\). The replay verifies
\[
 A-1-0.01h>0.00627\big(
 0.04h^2+0.14(1.026)^2 hw+2.9vw+0.75(3.5)(3.5+1.065)v\big).
\]
Since \(FF'=AN-1.5BN^2\), (2) yields \((Y-F(N))'>0\)
at contact. At \(N=A/B\), \(D>0\) implies \(R,Y>0\), which precludes
reaching that endpoint. This proves the claim by continuation.
The constant profile satisfies the barrier directly.

Now \(Y\le\max F<3.5\), and \(-Y<0.036\) from (1) when \(Y<0\).
Hence \(E^2\le(7\cdot3.5+2.86)/8.4<3.26\) and
\(M-N<0.016\). These estimates also give \(p<9\).

### From \(R=3.5\) to \(r=1.8\)

Denote initial values here by subscript \(b\), and use reverse time
\(v\). Bootstrap \(Y\le6.3\). The energy gives
\[
 d|E|\le\sqrt{(3.6d\cdot6.3+2.86z)/8.4}<0.466,
 \qquad -0.17\le N\le M\le N+0.17.
\]
Thus \(|e|<0.038\) and (2) gives
\[
 \frac{dY}{dv}\le1.46+(0.162d+0.09r^2)(2RY+2.86).
\]
Indeed \(N-0.2N^2+0.04z|N|^3+0.14M^2 d\cdot0.466<1.46\)
by bins of width \(1/100\) on \([-0.17,10]\), and
\(2.9\cdot0.466/8.4<0.162\).

Use \(dv\le dR/(R^2-1)\le1.09\,dR/R^2\), total time below
\(0.294\), and \(d\log(1.8/(3.5d))<0.149\).
The integrated coefficient of \(Y\) is below
\(1.09(0.324\cdot0.149+0.09\cdot1.8^2)<0.372\).
The remaining integral is below
\(1.46\cdot0.294+2.86d(0.162\cdot0.294+1.09\cdot0.09\cdot1.8)<0.481\).
Thus
\[
 Y\le T=1.452(\max(Y_b,0)+0.481)<5.79,
 \quad p<9,\quad M\le M_b+0.343 T+0.011.
\]
The last two bounds follow from (1), integrating
\(p\le T+0.15d(2RT+2.86)\) for the last. In each previous bin for
\(N_b\), the replay verifies
\(h+0.016+0.343\cdot1.452(hf+0.481)+0.011<8.9\).
Hence \(M<8.9\). All continuation assumptions improve up to the
crossing, which exists since \(r\to\infty\) at the axis.

### Quarter-cut tests

On this whole segment \(M<8.9, |e|<0.466d, p<9, Y<5.79\).
The formulas of [the exterior proof, §2](ADS_EXTERIOR.md#2-returning-to-a-fixed-volume-cut)
give
\[
 e^{|\chi|}<1.022,\quad 0\le u_s<0.0055,\quad
 |e_s|<0.085,\qquad \widehat r=Q_x/(2\sqrt Q)+\chi_s=e^\chi r
\]
by \(a<0.303,\ b<0.141,\ 3Z^2\le2Rp+2.86\).
At the crossing \(Q_x/(2\sqrt Q)>1.7\), so the same quadratic comparison
puts it before \(x=1/4\). At that cut \(Q\in[3/16,3/8], Q_x\ge1/2\)
and \(\widehat r>0\). From \(G=m\exp((1/2-a/3)u+e)\)
and the corrected energy,
\[
 \begin{gathered}
 |G-1/3|<0.023,\qquad |G_x|<0.09,\qquad
 |GL/(mL_0)-1|<0.095,\\
 6G+L+J-4+3(e_s+\widehat r e/2)^2+0.75\widehat r^2e^2
       <12d^3\widehat r.
 \end{gathered}
\]
The third inequality uses \(GL/(mL_0)=\exp(2au/3-2e)\).
The fourth uses \(2e^\chi Y<12\).

In the [jet estimates](ADS_EXTERIOR.md#3-the-regular-jets-and-the-finite-check),
if \(\ell\ge0\), then \(P_0\le0.59,\ \ell\le0.59/0.119<4.96\),
\(D_g<6.14\), and
\(0.310-0.09/4-4.96/32<g<0.357+0.125\).
If \(\ell<0\), then \(P_0\le1.18,\ D_g\le2.36\),
\(0.310<2g+0.045\) and \(g\le0.357+0.125+2.36/32\).
Since \(K>0.043\), both cases again have
\((g,P_0)\in[1/8,5/8]\times[1/256,321/256]\).
The exterior replay covers this box times
\(z\in[4096,6561]/1048576\).
It tests the necessary conditions above, relaxing the bounds to
\(-u\le9.52z, |e|\le0.467d\). Direct acceptance uses
\[
                  -u_i<10z,\qquad |e_i|<2d^{3/2}.               \tag{3}
\]
Every box passes by exclusion or by these initial inequalities.

## 3. Forward comparison

From (3) start at the axis. The
[comparison with hyperbolic functions](STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box)
applies while \(|e|\le0.056\). Now
\[
 D_i\le -2M_i+47+46.8/d
\]
using \(0.435 M_i^2+0.55 M_i^2|e_i|+11.7 E_i^2\).
For \(t\le1/4\), \(8.55E^2\le1.04D_i+2M_i\le1.04(47+46.8/d)\).
For \(t\ge1/4\), use \(8.55E^2\le2\cdot4.084\cdot10\cdot8.042+20\).
Both give \(|e|<0.056, z E^2<1\), closing the continuation.

Whenever \(R\le1.32\) holds throughout the future, in particular at
\(t\ge1\), the half-unit test gives \(p\le4M\).
Hence \(E^2\le1.47M\le1.481N, M\le1.007N\).
The previous barriers
\[
 f_\pm(N)=N\sqrt{1\pm0.065-2N/15},\qquad f_-(N)\le Y\le f_+(N)
\]
still hold for \(N\le6\). To check this, at contact up to
\(N=6.1\), \(|f_\pm'|\le1.1\), \(Y\le1.033N\), and
\(E^2\le0.56N, |E|<1.85\) by the corrected energy.
The replay verifies via (2) that
\[
 |Y'+N-N^2/5|+1.1|N'+Y|<0.065N
\]
there for positive \(N\). This gives the required strict derivative
signs, and §2 places the trajectory between the barriers eventually.
As before, once \(N\le6\), monotonicity of \(M\) keeps \(N<6.1\).
The successive-cut comparison (5) in the previous strip holds
with step \(1/64\) and \(0.0095\) replacing \(0.0061\), since
\(|N'+Y|\le0.75z\cdot1.32\cdot1.481N<0.0095N\)
for positive \(N\). The constant case holds directly.

## 4. Stable tangent estimate in the new band

Use [the canonical tangent proof](ADS_CANONICAL.md#3-forward-bounds-and-weights).
In this section \(i\) denotes the finite cut there, with its hypotheses
\(M_i,p_i\le2, |E_i|\le1.5, R_i\le1.2\).
Write \(n\) for the angular norm called \(N\) in that proof.
We verify its criterion (3) with constants **23 and 10**, respectively.

On the tangent box \(0.32<D_U\le2\) and
\(9.69E^2+3Z^2\le2Rp+2M\) by the same Taylor bounds.
The bootstrap \(|E|\le1.5, R\le1.2\) closes since \(p\le4.4\) and
\(|E|<1.23\). Also \(R\ge-1\), and negative \(R\) can occur only
initially. The comparison in §3 applies throughout this future.
Thus \(0\le N\le2\), and
\[
 0.81M\le Y\le1.033 M,\qquad
 |p-Y|\le0.14d(2RY+2M)\le0.0111\cdot4.48M .
\]
Here use the corrected energy and \(N\ge M/1.007\).
Consequently \(0.75M\le p\le1.09M, E^2\le0.48M, |E|<1\)
and \(\int M\le M_i/0.75\).

On \(-2\le X\le0\) the canonical estimates on \(g\) give
\(-1\le g'\le-0.685,\ -0.18\le g''\le0\), using
\(0.726\le B\le1,\ 0.131\le B'\le0.138,\ |B''|\le0.001\)
for the scalar function there. In particular its defining integral
gives \(B\ge1-2\cdot0.82/6>0.726\). In equation (6) of that proof
\(|\rho_1|\le2.68, |(\rho_1)_U|\le0.24, |(\rho_1)_E|\le0.016\)
by the tangent ranges. For instance the deviation of \((\rho_1)_U\)
from \(g''R\) costs at most
\(z(|E|+0.47|X-U|/2)/2\).
The Taylor estimates used there now give
\[
 \begin{aligned}
 |H|&\le0.25M+4.31E^2\le2.32M, & |W|&\le3.5z M,\\
 |H_U|&\le0.25M|E|+0.21 E^2, & |H_R|&\le2.56 E^2,\\
 |H_E|&\le0.125 M^2+7E^2+4.03|E| .
 \end{aligned}
\]
For \(W\) integrate backwards using \(-g'\ge0.685\).

With the running minimum \(b_*\) and \(m_i=\sqrt{M_i}\), the
five estimates (9) of the canonical proof hold with constants
\(1.454,1.97,0.84,0.98,0.61\) in that order. Indeed
\(M/b_*\le p_i/0.75\), giving the first three. Then
\(3\int Z^2/b_*\le(1+1.2/0.75)p_i\).
For \(C=\|E/\sqrt{b_*}\|_2\), integration of \(d(EZ/b_*)'\)
gives
\[
 3.23C^2\le(0.98^2+0.035+z\cdot1.97^2/12)M_i+
                   2.2d\cdot0.98m_i C.
\]
Here the energy gives
\(d|E_i Z_i|\le0.0792(2+2.4\cdot1.09)M_i/(2\sqrt{3\cdot9.69})
<0.035 M_i\) for \(M_i>0\), with zero cost on the constant shot.

In [the weighted variation equations](ADS_CANONICAL.md#4-tangent-bounds)
one can use damping **0.42** for \(\omega n\). For \(R\ge0\)
the damping starts at one and the correction costs at most
\(d(2+55)/(12\cdot1.82)\). For \(-1\le R\le0\) the energy sharpens
the correction since \(E^2\le2(2+1.5R)/9.69\). The replay checks
\[
 1+R/2-d(2+55\sqrt{2(2+1.5R)/9.69})/(12\cdot1.82)>0.42
\]
in 100 bins. The forcing norm is at most
\(0.98m_i A+(2.58d/6)m_iB_1\). Using the same kernel integrations gives
\[
 \begin{aligned}
 C_2&\le1.10 n_i+2.34m_i A+0.084m_i B_1,\\
 C_\infty&\le n_i+1.08m_i A+0.038m_i B_1,\\
 A&\le|\delta R_i|+0.82 B_1+0.0045m_i C_2 .
 \end{aligned}
\]
For the last coefficient use \(2.58z/(2\cdot1.82)\).
The slow kernel costs at most \(\exp(0.18\int M)<1.62\).
Thus the same slow integrations give
\[
 \begin{aligned}
 |B_1-B_2|&\le0.7z m_i C_\infty,\\
 D_1&\le1.62z(0.44 M_i B_1+4m_i C_2+0.96 M_i A+0.85M_iB_2),\\
 B_2&\le|\delta U_i|+0.7z m_i n_i+
 0.60(D_1+0.75z(0.71 M_i A+1.11m_i C_\infty)).
 \end{aligned}
\]
For \(D_1\) the four coefficients bound respectively
\(0.25/0.75+0.21\cdot0.61^2\),
\((0.25\cdot1.97+11.03\cdot0.61)/1.82\),
\(2.56\cdot0.61^2\), and \(0.18\cdot3.5/0.75\).
Substituting with \(m_i^2\le2\) gives
\[
 |\delta Y_i-g'(X_i)\delta X_i|\le D_1\le
 z\big[23M_i(|\delta U_i|+|\delta R_i|)+10m_i n_i\big].
\]
The replay does this substitution by rational coefficient triples.
Since \(1-0.18M_i\le-g'(X_i)\le1\), a violation over the tested
interval proves the required planar transversality.

## 5. Replay and conclusion

Run `python3 -B extended_strip.py` with SymPy and Clang C++20.
It uses the [previous driver](verify_stable_corridor.py) to generate
temporary programs under the same [arithmetic assumptions](ADS_INNER.md#6-arithmetic-and-replay).
The inner check covers \(\sqrt d\in[16,18]/64\) in two dyadic bins,
each with \(\mu\in[-10,0]\) and both half-ranges of \(\nu\in[-2,2]\).
There are no auxiliary faces because (3) is already at \(d=\gamma\).
The shorter step preserves the previous rounding margins.
The germ check retains its stronger \(|e|<0.055\) requirement.
The exterior log-series radius and remainder are unchanged.

| Test | Replay |
|---|---:|
| Exterior cells | 853,173 |
| Direct inclusions | 146,485 |
| Scalar trials | 704,703 |
| Tangent tests | 10,854 |
| Inner exclusions | 3,289 |
| Inner trial steps | 5,778,812 |

Every inner box is either excluded or passes the tangent test. Together
with the exterior check and the previous strip this gives transversality
over the stated full band. Applying the same [compact-band argument](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion)
from \(K_e\) to a fixed level in the upper disk range excludes any
sequence of critical points of unbounded order there. The product collar
attaches to the upper disk and respects its affine arc, proving the
topological conclusions. The argument and replay are outside Lean.
