# Order one · Tripling the interval of exact angular and slope counts

Use ordered axes on \([-1,1]\), \(\Lambda=-1,\ c=1\),
\(b=5/26,\ m=7/26\), and \(K_1=8m^3(1-m)^2(1-2m)\).
Define
\[
  \delta=.006b^2,\qquad
  L'_1=K_1(1-\delta)=\frac{5021146473}{130516915360}.
\]

**Theorem.** The completed order-one space over \(K\ge L'_1\)
is one disk. The [global angular counts](ONE_GLOBAL.md) hold with
\(L'_1\) in place of \(L_1\), as do the
[prescribed slope-ratio counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed).
In the added interval \(L'_1\le K<L_1\) there is one open arc
per sign. Both belong to components meeting Kerr in closure.
Any detached component of order one lies wholly below \(L'_1\).

We use the original order-one proof with three changes. A moment
of the phase coordinate improves the mean test. Concavity gives a
sharper pointwise bound for the logarithmic variable. Higher
Taylor degrees extend the curvature and slope estimates.

## 1. Phase and mean

Write \(\langle\cdot\rangle\) for the mean in \(dx/2\),
\(E=(G/m-1)/b,\ e=bE,\ h=\langle E\rangle\). Use the phase
variables \(X,H,t,d,w\), multiplier \(j\) and correction
\(\Omega_0\) of [the matrix comparison](ONE_COMPARISON.md).
Set \(k=\log(K/K_1),\ D=\delta/(1-\delta)\), and
\[
 f=\log(G/m),\qquad u=\log(G^2P/(2m^3(1-m))),\qquad
 v=u-3f,\quad \zeta=3f-2u,\quad p=\exp(\zeta+k).
\]
In the matrix comparison the two logarithms called \(u,v\)
are \(f,u-2f\) here. Put \(\beta=2(1-2m)\),
\(c_b=(5+4b)/((2+b)(1+2b))\) and \(R(y)=\exp(y)-1-y\).
For \(S_0=3R(f)+2R(v)+R(\zeta)\), let
\(S=S_0-R(\zeta)+R(\zeta+k)\). The
[mean identities](FIVE_JACOBI.md#1-variables-and-preliminary-estimates)
give
\[
 \langle p\rangle=1-4mbh/\beta,\qquad
 \langle S\rangle=3c_b b^2h-k,\qquad
 \langle S_0\rangle=3c_b b^2 h-(1-e^{-k})\langle p\rangle .
\]
Since \(k\ge-D\), \(h\ge-D/(3c_b b^2)>-r\) with \(r=.00106\).
Then \(\langle p\rangle<1.001\) and
\[
 \max(\langle S_0\rangle,\langle S\rangle)\le
 3c_b b^2(h+r)=:s(h).
\]

We prove \(h<.021\) by assuming \(h\ge.021\).
The [phase proof](ONE_PHASE.md) still gives
\(.55<H/b<1.04,\ |w|<4.5,\ u<4.96b\). Indeed \(L'_1>.03847\)
suffices for all its tests except the averaging upper bound.
There \(a=2m/[3(1-m)]+2m/[3(1-2m)]\),
\((1-\delta)^{-1/3}<1+.34\delta\) and \(1-abh\le1\).
The inverse mean loss in that proof is thus at most
\(.34\delta\), giving
\[
 H/b \le 1+\frac{1-b}{b}
 \left[\frac{(1-a)(32/(3\pi^2)-1)}{(1+\sqrt a)^2}
 +\frac{.34\delta}{1-a}\right]<1.04 .
\]
The bound \(u<4.96b\) itself holds for *all* profiles under
consideration since its proof only requires \(K>.03847\).

The nodal trial matrix before the correction has a nonpositive
integrated direction, also for divided modes. The correction satisfies
\(\langle\Omega_0\rangle\le D\langle jp\rangle\).
If \(H/b\le.80\), repeat the first five intervals of the
matrix proof with \(\chi=0\) and \(.0045\) replacing \(.0015\)
in both diagonal corrections. Their mean is strictly negative
since \(0<j<20,\ \langle p\rangle\le1,\ 20D<.0045\).
The [new interval check](one_wide_replay.txt) proves positivity
for both endpoints of each interval, a contradiction.

For \(.80\le H/b\le1.04\) use the **unchanged** \(\chi=3\)
matrices. Their positivity implies
\[
 .0015+3b(h-.0196)\le D\langle jp\rangle .                 \tag{1}
\]
Otherwise the integrated correction would again be strictly
negative. The polynomial checks give
\[
 3.5<j(X)<16,\qquad j(X)<3.52+14.4X^2 .
\]
First use \(16D\) in (1) to get \(h<h_0=.0232\).

## 2. Two bounds from entropy

For either upper bound \(h\le h_*\) in the table below,
the corresponding \(\|E\|_{L^2(dx/2)}<N_*\) holds.

| \(h_*\) | \(A\) | \(B\) | \(N_*\) |
|---|---|---|---|
| .0232 | 1.253 | 1.125 | .228 |
| .021 | 1.24 | 1.12 | .218 |

Indeed \(3f+v=u,\ v+\zeta=-u\). Group the six exponentials
in \(S_0\) in groups of four and two. Arithmetic-geometric mean
and the cubic lower Taylor polynomial, with \(u<4.96b<1\), give
\[
 S_0\ge4e^{u/4}+2e^{-u/2}-6
 \ge 3u^2/8-u^3/32\ge11u^2/32.
\]
Also \(\langle u\rangle=3\langle f\rangle+\langle v\rangle
\le3bh_*\). For the last term use
\(\langle e^v\rangle=(1-\langle G\rangle)/(1-m)\),
so the whole mean is at most \((3-m/(1-m))bh\).

By [concavity of \(u\)](ONE_DISK.md#4-capturing-competitors-and-the-shooting-peak)
one has
\[
 \max u\le\langle u\rangle+\sqrt3\|u\|_2
 \le 3bh_*+\sqrt{96s(h_*)/11}=:U_* .
\]
To see this, parametrize each side linearly from a maximum to
its endpoint. For the resulting function \(g(y)\), \(0\le y\le1\),
\(\int_0^1(4-6y)g(y)\,dy\ge g(0)\), by integration by parts
twice with kernel \(-y(1-y)^2\). Combine in proportion to the side
lengths. The kernel \(4-6y\) has mean 1 and variance 3.
This also works for a maximum at one endpoint.

The check gives \(e^u\le(1-U_*/128)^{-128}<A\).
With \(Y=1+e,\ Z=e^u/Y^2\), use the
[pointwise formula](ONE_CAPTURE.md#1-a-real-starting-bound)
\[
 S_0=\frac{3e^2+(2Z+1)(1-Z)^2/Z^2}{Y}\ge3e^2/B.
\]
For \(Y>B\), this follows from \(B^2>A\) and
\(B(Y^2-A)^2-3A^2(Y-1)^2(Y-B)>0\).
The latter polynomial has no root on \([B,\infty)\) by exact
root counting. Thus \(\|E\|_2^2\le Bc_b(h_*+r)<N_*^2\).

## 3. Using the phase moment to improve (1)

Use the first row of the table. In phase coordinates
\(\langle T'+wT/d\rangle=0\) for \(T=Xd,dw\), since the
integrand is \((tT)'/t\) and \(tT\) vanishes at the axes.
The [phase identity](ONE_COMPARISON.md#1-phase-box-and-nodal-sign)
for \(w'\) yields
\[
 3\langle X^2\rangle-1=\langle Xw\rangle
 =\left\langle d\,\frac{3me+H-b}{H}\right\rangle .
\]
Since \(d\in[0,1]\), its standard deviation is at most \(1/2\).
The covariance bound and \(.80\le H/b\le1.04\) give
\[
 \langle X^2\rangle\le
 \big[1+1/26+(1-b)(h_0+.228/2)/.80\big]/3 .
\]
For \(p>0\), \(p-1-\log p\ge3(p-1)^2/(4p+2)\), as seen by
differentiating the difference on each side of 1.
Cauchy–Schwarz and \(\langle p\rangle\le1\) imply
\(\langle |p-1|\rangle\le\sqrt{2s(h_0)}\).
Subtract the midpoint \(9.75\) of the range bound on \(j\)
in the error term to obtain
\[
 \langle jp\rangle\le3.52+14.4\langle X^2\rangle
 +6.25\sqrt{2s(h_0)}<10.
\]
But \(10D<.0015+3b(.021-.0196)\), contradicting (1).
Thus \(h<.021\). The second row of the table now applies at
**every** profile over \(K\ge L'_1\).

## 4. Confinement and counting

Repeat [the volume comparison](ONE_CAPTURE.md#3-finite-jets-and-their-residuals)
with mean bound \(.021\) instead of \(.0196\), retaining
\(N_*=.218,\ L=.25,\ d_{\rm Taylor}=34\).
The starting bounds change to
\[
 V_*=\frac{1.08N_*}{1-3.05N_*-2.21(.021)}<.82,\qquad
 U=.408N_*\sqrt{1+V_*^2},\qquad N_* /(1-U)<.25 .
\]
The verifier rounds \(V_*\) up to a multiple of \(10^{-12}\).
The comparison on \((|s|,|z|)\) takes 73 terminal boxes.
It again gives the chart bounds for \(\rho=\sqrt{s^2+z^2}\le.075\)
and \(|K-\bar K|<.001 K_1 b^2\) on the full starting domain.
Here \(\bar K\) denotes the degree-34 polynomial.
The [quadratic completion](ONE_CAPTURE.md#5-a-polynomial-test-for-the-angular-level)
now gives \((\bar K/K_1-1)/b^2<-.007\) throughout
\(.075\le\rho\le.25\). Thus \(\rho<.075\).

In the chart extend [the Taylor calculation](ONE_DISK.md#5-exact-taylor-calculation-and-separation)
to degree 59, use \(r_0=.068,\ \epsilon=.0023\), and retain
the same complex radius \(.11\) and majorants.
For \(\Phi=(K/K_1-1)/b^2,\ J=\log(k_R/k_L)\), the checks give
\[
 \begin{aligned}
  \Phi&<-.006 &&(.068\le\rho\le.075),\\
 5I<-D^2\Phi&<36I,\qquad
 \|D^2 J\|<.45,\quad |\nabla J|>.89 &&(\rho\le.068).
 \end{aligned}
\]
The first inequality again follows by convexity of the upper bound
in \(\rho^2\) and testing both endpoints. The level normal turns
at rate at least \(5/(.746+36r_0)>.45/.89\). The
[disk and counting argument](ONE_DISK.md#6-the-transition-diagram)
therefore applies to the enlarged disk, with all competitors
accounted for.

## Replay and scope

Run the checks in [the global proof](ONE_GLOBAL.md#3-checks-and-scope)
and the following additional check, with assertions enabled.

~~~sh
python3 -B one_wide.py --jobs 4
~~~

The [verifier](one_wide.py) reuses the ten high-phase matrix tests.
In each of the ten low-phase endpoint matrices it subtracts a
further \(.003\) times the original diagonal weights, and reruns
the interval proof on all 256 slabs. The [replay](one_wide_replay.txt)
also covers the new scalar estimates, real comparison and chart.
These are written and computer-assisted results outside Lean.
The argument does not determine the topology below \(L'_1\).
