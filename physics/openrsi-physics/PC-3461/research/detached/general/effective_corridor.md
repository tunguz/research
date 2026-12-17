# A finite-order exclusion in the two upper corridors

For ordered negative Λ profiles write
\[
 m=(1+\gamma^2)/3,\quad K=8m^3(1-m)^2(1-2m),\qquad
 \mathcal M=10^{220}\gamma^{-10},\quad N=n\gamma,\quad
 H=(2.1\cdot10^{13}+2100\log\mathcal M)/\gamma .
\]

**Theorem, computer-assisted.** If
\[
       0<\gamma\le81/1024,\qquad N\ge10^6 H,
\]
the matching equations at every non-affine profile give regular
coordinates including \(K\). This supplies the fixed-level step
needed between the [upper disk](effective_top.md) and the
[interior test](effective_shadow.md). It makes no claim about the
sign of an individual angular derivative.

The difficulty in using the two stable corridor certificates at
finite order is that the nearby stable orbit need not be regular
at the original axis. We take two cuts. The backward bounds on a
stable orbit give necessary tests at a quarter-volume cut of the
true profile. At the second cut we keep the true germ and change
both its state and its tangent by a small amount. The future from
this cut is exactly stable. We verify the comparisons across this
change, including the one-sided bound by the original axis height.

## 1. A reserve of positive pressure

Suppose the conclusion fails. Use the smaller end first, normalized
to unit inward slope, and the [fixed-level comparison](effective_shadow.md#1-cases-in-which-the-test-applies).
In particular \(a=5,\ s_c\le H\). Use the notation of
[positive pressure through the cut](../../../FINITE_VERTICES.md#1-positive-pressure-through-the-cut)
with scaled time \(\tau=\gamma(s-s_c)\), \(s\) proper distance.
Here \(U_{\rm phys}=\log(G^3L)\), \(P_t=(U_{\rm phys})_s/\gamma^3\),
\(V=(\log G)_s/\gamma^2\). The mode satisfies
\[
 \|\xi(0)\|>e^{-10^{16}}\mathcal M^{-100000}>e^{-N/5000}.
\]
Indeed \(\log\mathcal M/N<.08/(2100\cdot10^6)\) and
\(1/N<.08/(21\cdot10^{18})\).

We claim \(P_t(0)>e^{-N/100}\). In the opposite case use
\[
 (wP_t)'=-w Z,\qquad w=\exp(-\int_0^\tau R_t/2),\qquad
 Z=3V^2-3\gamma P_t V+\gamma^2P_t^2\ge3V^2/4 .
\]
Up to \(N/4\) one has \(.95<R_t/2<1.05\) and \(|P_t|<1\).
Integrating gives \(P_t(0)\ge-e^{-.95N/4}\) and
\(\int_0^1 V^2<e^{-N/110}\). On this unit interval
\(|V'|,|V''|<\mathcal M\) by the cited pressure argument.
A value of magnitude at least \(e^{-N/500}\) would retain half
that magnitude on a one-sided interval of length \(e^{-N/400}\),
contradicting the integral. A forward difference at zero of step
\(e^{-N/1000}\) now bounds \(|V'(0)|\) by
\((2+\mathcal M)e^{-N/1000}\). The
[shell identities (3)](../../../EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell)
give \(\|\xi(0)\|<\mathcal M^2e^{-N/1000}\), impossible.

Let \(q=\sqrt Q\) in proper distance. Since \(q_{ss}=(3G-1)q\)
and \(0<G<1\), the function \(q_s/q\) is bounded above by
\(\sqrt2\coth(\sqrt2s)\). In particular
\(q(s_c)/q(s)\le e^{10H}\) for \(.1\le s\le s_c\)
by the integrated comparison. Monotonicity of
\((U_{\rm phys})_s/q\) yields
\[
  (U_{\rm phys})_s\ge\gamma^3 e^{-10H-N/100}>e^{-N/90}
                 \qquad(.1\le s\le s_c).                     \tag{1}
\]
It is positive also before this interval. The global volume bound
gives \(U_{\rm phys}\le U_0=\log(2m^3(1-m))\).

## 2. The quarter-volume cut

Take the [stable comparison orbit](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent)
from \(s=.1\) onwards, with physical error at most \(e^{-N/40}\)
through \(s_c\). Use the [canonical coordinates](../../../ADS_CANONICAL.md#1-coordinates-and-criterion)
\[
 u=U_{\rm phys}-U_0,\qquad e=\log(G/m)-\rho u,\quad
 \rho=1/2-a/3,\quad \chi=ae-bu,\qquad dt=d e^\chi ds .
\]
Here \(a=3m/(4-2m),\ b=a^2/6+1/8\), and initially \(d=\gamma\).
Write \(U=u/d^2,\ E=e/d^2,\ M=-U,\ p=U',\ Z=d E'\) with prime
denoting canonical time. Put \(r=dR=e^{-\chi}(q_s/q+\chi_s)\).
Only the logarithmic derivative of \(q\) is used on the stable
orbit. We have \(p,M\ge0\) there by monotonicity and the positive
future equilibrium.

Use the [first reverse estimate](../../../STABLE_CORRIDOR.md#3-every-stable-cap-reaches-the-inner-box)
for \(d\le1/16\), and the
[second reverse estimate](../../../EXTENDED_STRIP.md#2-reverse-control-and-transfer-to-the-regular-axis)
for \(1/16<d\le81/1024\). These are continuation arguments from the
positive end up to \(r=1.7\) and \(1.8\), respectively. Their only use
of axis regularity is to ensure this crossing. Here the stable transfer
from \(s_c\) has \(r<1\) throughout its future by
[the decaying solution](../../../EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels)
with reference 2 and pointwise norm at most \(10^{-22}\). If no
crossing occurred before reaching \(.1\) backwards, the respective
bounds below would imply \(q_s/q<2\) there on the stable orbit.
The true value is at least \(\cot(.1)>9\) by the lower comparison
\(q_{ss}\ge-q\). Thus a crossing occurs in \([.1,s_c]\).

Here are the two sets of strict bounds on the stable segment,
using the corrected quantity \(Y=p+1.5d E(Z+rE/2)\).

| Quantity | First range | Second range |
|---|---:|---:|
| \(M\) | \(<9.63\) | \(<8.9\) |
| \(\lvert e\rvert/d\) | \(<.368\) | \(<.466\) |
| \(Y\) | \(<5.2\) | \(<5.79\) |
| \(p\) | \(<7.9\) | \(<9\) |
| \(\exp(\lvert\chi\rvert)\) | \(<1.014\) | \(<1.022\) |
| \(u_s\) | \(<.0021\) | \(<.0055\) |
| \(\lvert e_s\rvert\) | \(<.048\) | \(<.085\) |

At the crossing \(q_s/q=e^\chi r-\chi_s>1.66\) in the first
range and \(>1.7\) in the second, with slack exceeding \(10^{-10}\).
Transfer this bound to the true profile at the same proper distance,
and call its volume coordinate there \(x_c\).
Use \(Q_{xx}\le4\) as in the
[fixed-volume comparison](../../../ADS_EXTERIOR.md#2-returning-to-a-fixed-volume-cut).
Since \(1-2(1.66)(.396)+2(.396)^2<0\), this coordinate
satisfies \(x_c\le.396\sqrt{Q(x_c)}\), hence \(x_c<.23\).
The true cut \(x=1/4\) lies in \(.5<s<1.1\) by
\(x(1-x)\le Q\le x(1+2x)\). The reverse bounds thus hold on the
stable trajectory **at the time of the true cut**.

At this cut put \(\widehat r=q_s/q+\chi_s\) and
\[
 C=6G+L+J-4+3(e_s+\widehat r e/2)^2+.75\widehat r^2 e^2 .
\]
On the stable side \(C=2d^3e^\chi Y\widehat r\) by corrected
energy. On the true side \(Q\ge3/16, Q_x\ge1/2, Q\le3/8\)
give \(\widehat r>.37\). We obtain the following bounds on the
**true** profile.

| Quantity | First range | Second range |
|---|---:|---:|
| \(-u\) | \(\le .0378\) | \(\le9.52d^2\) |
| \(\lvert e\rvert\) | \(<.025\) | \(<.467d\) |
| \(u_s\) | \(<.0021\) | \(<.0055\) |
| \(\lvert G-1/3\rvert\) | \(<.016\) | \(<.023\) |
| \(\lvert G_x\rvert\) | \(<.045\) | \(<.09\) |
| \(C/\widehat r\) | \(<.00260\) | \(<12d^3\) |

Indeed use \(G=m e^{\rho u+e}\), \(G_x=G(\rho u_s+e_s)/\sqrt Q\)
on the finite profile, and in the second range additionally
\(\lvert GL/(m L_0)-1\rvert=\lvert\exp(2au/3-2e)-1\rvert<.095\).
The [arithmetic check](effective_corridor.py) leaves \(10^{-10}\)
slack in the tests, sometimes after squaring. All conversions
from the six physical coordinates cost less than \(10^{10}\)
for these errors, using \(G>.3, L>.5\) on the stable segment,
\(\widehat r>.36\) at the cut, and the displayed formulas. Exact
one-sided signs \(u\le0, u_s\ge0\) come from §1.

The jet arguments and outer programs of the two cited proofs
now apply to the true regular profile. They use only these tests
and true finite scalar bounds through \(x=1/4\). They give
\[
 \begin{array}{lll}
 -u_i<10(1/16)^2, & |e_i|<(7/4)(1/16)^{3/2} &\text{first range},\\
 -u_i<10\gamma^2,& |e_i|<2\gamma^{3/2}&\text{second range},
 \end{array}                                                    \tag{2}
\]
where \(i\) is the actual axis.

## 3. Preserving the inner comparisons at a finite cut

In the first range choose the scale
\[
 d=\max(\gamma,\sqrt{-u_i/10},(4|e_i|/7)^{2/3})\le1/16.
\]
In the second keep \(d=\gamma\). Set \(z=d^2,\lambda=\gamma^2/z\),
\(\mu=u_i/z,\nu=e_i/d^{3/2}\). Start canonical time at zero
at the true regular axis. We use this profile through
\(t_0=1.5d\), and a stable orbit from that cut with its time
origin chosen to agree there.

On the true germ \(0\le M\le M_i=-\mu\le10\) and \(p\ge0\)
by §1. In the angular box \(|e|\le.045\) or \(.056\) respectively,
the [first forward comparison](../../../STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box)
and [second forward comparison](../../../EXTENDED_STRIP.md#3-forward-comparison)
give \(R'\le1-R^2\), hence \(R\le\coth t\) and
\(p/\sinh t\le D_i/2\) by regularity. Here \(D_i\) is the canonical
potential at the axis. The early estimates below with zero errors
give strict improvement of the angular bound. Also
\(|\chi|<.03\) in this box, so the germ reaches \(t_0\) at proper
distance \(1.4<s_0<1.6\), well before \(s_c\).

Use [the comparison lemma](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent)
at this station. The absolute changes in \(M,p,R\)
are at most \(\delta=e^{-N/50}\). In fact in the physical coordinates
of that lemma, \(u_s=\sqrt2 p_f,\ e_s=\sqrt2(a_f-\rho p_f)\)
and
\[
 (p,Z,R)=e^{-\chi}
   (d^{-3}u_s,d^{-2}e_s,d^{-1}(\sqrt2 R_f+ae_s-bu_s)).
\]
These and the logarithms have first and second derivatives
bounded by \(10^{10}d^{-3}\) here, since \(G>.25,L>.5\) and the
physical velocities in the lemma have modulus below 100.
The compositions with the corrected variables below thus cost
less than \(\mathcal M^{10}\), even allowing three such factors,
as \(d\ge\gamma\). By (1)
the decrease in \(M\) from the true axis exceeds \(e^{-N/90}\).
Thus **the stable orbit still satisfies \(M\le M_i\)** at this
station and thereafter. On the stable side \(p,M\ge0\) by the
same positive-end argument for this choice of \(d\).

Continue the angular bootstrap on the stable side. There
\(R\le\coth t+\delta\) by the Riccati comparison. In fact
\[
                      R\le1/t+t/3 .
\]
For \(t_0\le t\le4\) use
\((1/t+t/3)\sinh t-\cosh t\ge t^4/45\) by the power series,
and \(\delta\sinh4<t_0^4/45\). For \(t\ge4\) the bound follows
directly. For \(t_0\le t\le1/4\),
\[
 p(t)\le e^{\delta/4}(D_i/2+\delta/\sinh t_0)\sinh t
\]
by \(p'\le Rp\). Hence the early estimates are
\[
 \begin{aligned}
 8.65 E^2&\le1.04(47+36.75/d)+20+10^{-10}
                       &&\text{first range},\\
 8.55 E^2&\le1.04(47+46.8/d)+10^{-10}
                       &&\text{second range}.
 \end{aligned}
\]
Here \(D_i\ge0\) from the true germ, with upper bounds
\(47+36.75/d\) and \(-2M_i+47+46.8/d\). Use
\(D\le2Rp\) and the two potential lower estimates in the cited
comparisons. All perturbation terms cost less than \(10^5\delta/d\).

For \(t\ge1/4,\ 0\le l\le1/4\) integrate backwards, allowing
one jump of size at most \(\delta\) in \(p\), to obtain
\[
 p(t-l)\ge e^{-\delta/4}
    \frac{\sinh(1/4-l)}{\sinh(1/4)}p(t)-\delta .
\]
Indeed the ratio with \(t\) in place of \(1/4\) is increasing
in \(t\). The integral of \(p\) over this quarter interval is
at most \(10+\delta\) by the height bounds and the possible
jump in \(M\). Thus
\[
 p(t)\le e^{\delta/4}(10+2\delta)\coth(1/8)<10\cdot8.042,
 \qquad R<4.084 .
\]
In both ranges the corresponding multiple of \(E^2\) is at most
\(2\cdot4.084\cdot10\cdot8.042+20\). Substitution closes the
angular bootstrap, including at the jump by the strict margins.
It gives \(zE^2<2.2\) or \(<1\) respectively. Now \(R\ge-1\)
on the stable side by the Riccati inequality and the future
limit. Also \(R\le1.32\) for \(t\ge1\). These are precisely the
bounds needed to start the inner comparisons. The narrowing
region and tangent inequalities of the two proofs use only the
future on the stable side.

## 4. The tangent and the replay

At fixed \(K,d\) the actual regular derivatives with respect to
\(\mu\) and \(\nu\) at fixed \(t_0\) are axis variations evaluated
at a moving proper-distance station. Both annihilate the finite
residual under the failure hypothesis, as explained in the
comparison lemma. The [germ computation](../../../ADS_INNER.md#2-the-regular-axis)
encloses these derivatives before changing the trajectory. In
each successful inner test the code checks midpoint and radius
below \(10^{50}\) in modulus for the state and tested derivative
of \(r_*,p,U,V,W\), where
\[
 dR=1/1.5+1.5z r_*,\qquad V=\sqrt d E,\quad W=\sqrt d Z .
\]
These give physical variation less than \(\mathcal M^{10}\)
by inversion of the displayed changes and hence less than
\(e^{20000H}\). We may therefore change to a tangent of the
same stable trajectory. At this cut the six values
\[
 X=U+.75zE^2,\quad Y=p+1.5d E(Z+dRE/2),\quad S=R-1/t,
 \qquad \partial X,\ \partial Y,\ \partial S
\]
and the upper bound needed for the oscillator norm
\[
 \sqrt t\,\big\|(\Omega\partial E,
                  \partial Z+d R\partial E/2)\big\|_2
\]
change by less than \(e^{-N/500}\). Indeed use
\(\mathcal M^{10}(1+e^{20000H})e^{-N/40}\) by the first and
second derivative bounds, applying the norm inequality to the
two-vector. The code adds \(2^{-60}\) independently to the six
radii and to the norm bound. The evolution after the cut now
applies to the exact stable orbit and tangent.

When \(\lambda<1\) only the first range occurs, and one of the
faces \(\mu=-10,\ \nu=\pm7/4\) applies by definition. The face
program uses state exclusions alone, with zero tangent. On the
main box \(\lambda=1\) each surviving cell violates the necessary
stable tangent inequality in at least one of the two actual
regular variations, even after the enlargement. In either case
the supposed failure is impossible.

Run from the project directory with assertions, SymPy and Clang C++20.

~~~sh
python3 -B research/detached/general/effective_corridor.py --jobs 5
~~~

The driver checks the generated source digests, the new margins
and the earlier potential and barrier bounds. It uses the original
[interval arithmetic conventions](../../../ADS_INNER.md#6-arithmetic-and-replay).
The two outer programs are unchanged. The inner changes are confined
to the germ output checks and radius enlargements. The completed
replay gave these counts.

| Test | First range | Second range |
|---|---:|---:|
| Outer cells | 4,265,115 | 853,173 |
| Direct inclusions | 441,089 | 146,485 |
| Scalar trials | 3,820,367 | 704,703 |
| Inner exclusions | 17,838 | 3,289 |
| Tangent violations | 9,376 | 10,854 |
| Inner trial steps | 3,098,135 | 5,778,812 |

The proof uses the finite transfer and comparison estimates as
written mathematics. The interval computation and the analytic
argument remain outside Lean.
