# Order two with a polynomial phase moment

Use ordered axes on \([-1,1]\) with \(\Lambda=-1,\ c=1\) and put
\[
 b=5/41,\quad m=12/41,\quad q=3m,\quad
 K_2=\frac{197641728}{4750104241},\qquad
 L=K_2(1-b^2/80)=\frac{332173981728}{7984925229121}.
\]

**Theorem.** The complete order-two space over \(K\ge L\),
including affine resonances, is a closed disk. Its only angular
critical point is the homogeneous maximum at \(K_2\). For
\(L\le K<K_2\) every fiber is a circle with two affine marks.
Their removal gives one open arc of each sign, exchanged by
reflection. There are no non-affine profiles at or above \(K_2\).

The [full angular proof](research/detached/order_two/README.md)
extends the marked circles to all \(0<K<K_2\) and rules out every
detached component at this order. The prescribed-slope
table below still uses \(L\), written \(L'_2\) in the
[summary of cutoffs](FINITE_PROGRESS.md).

Write \(J=\log(k_R/k_L)\) for the log ratio of the inward slopes
of \(Q\), \(r_a>0\) for its positive affine value and \(r_*\)
for its maximum on a regular circle. Then \(r_*>r_a\). The
ordered non-affine counts and first-axis signs at \(L\le K<K_2\)
are as follows.

| Prescribed \(\lvert J\rvert\) | Count | Signs |
|---|---:|---|
| Below \(r_a\) | 2 | One each |
| Equal to \(r_a\) | 1 | \(-\operatorname{sgn} J\) |
| Between \(r_a\) and \(r_*\) | 2 | Both \(-\operatorname{sgn} J\) |
| Equal to \(r_*\) | 1 | \(-\operatorname{sgn} J\) |
| Above \(r_*\) | 0 | |

The width below \(K_2\) is \(5/2\) times the
[previous one](TWO_DISK.md). We reuse its three matrix estimates
and holomorphic chart. A polynomial phase moment and an arcsine
average bring every candidate into that chart. The sign of the
mean warp deviation then gives a second, much stronger estimate.
The argument leaves the range below \(L\) open.

## 1. Setup and entropy

Use the notation of [the previous calculation](TWO_DISK.md#1-three-successive-retained-entropy-bounds),
with brackets for the mean in \(dx/2\). Write
\[
 \epsilon=1/80,\quad\delta=\epsilon b^2,\quad \eta=1-K/K_2,
 \quad E=(G/m-1)/b,\quad h=\langle E\rangle,
 \quad c_b=\frac{5+4b}{(2+b)(1+2b)},\quad \kappa=\frac{4mb}{2-4m}.
\]
For profiles in question, [rigidity](ORDER_TWO.md) gives
\(0\le\eta\le\delta\). Put \(f=\log(1+bE)\),
\(v=\log(P/(2G(1-m)))\), \(u=3f+v,\ \zeta=-3f-2v\),
\(T=e^\zeta\) and \(S_0=3R(f)+2R(v)+R(\zeta)\),
where \(R(y)=e^y-1-y\). The mean identities give
\[
 (1-\eta)\langle T\rangle=1-\kappa h,\qquad
 \langle S_0\rangle=3c_b b^2h+\eta\langle T\rangle.
\]
The shifted entropy replacing \(R(\zeta)\) by
\(R(\zeta+\log(1-\eta))\) gives
\(h\ge-\epsilon/((1-\delta)3c_b)>-.0021\), hence
\(\langle T\rangle<1.001\).

Keep the [phase coordinate](ORDER_TWO.md#1-a-common-phase-coordinate)
\(X\), \(D=1-X^2,\ t=dx/dX,\ w=Dt'/t\), and
\(H=(\pi/\int_{-1}^1 Q^{-1/2}\,dx)^2\). Primes here denote
\(X\) derivatives. The previous starting box still applies.
Indeed \(L>26/625\), so the lower phase and product bounds used
there yield \(H/b\ge.4,\ u<16/25\). For the upper bound the
[averaging proof](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
applies with the new \(\delta\). With \(a=1-bc_b\), use
\((1-\delta)^{-1/3}<1+\delta/2\) and \(1-abh<2\). This gives
\[
 H/b\le1+\frac qb\left(
 \frac{(1-a)(32/(3\pi^2)-1)}{(1+\sqrt a)^2}
 +\frac{\delta}{1-a}\right)<1.05 .
\]
In particular \(|w|<7\) and \(-1<bE<29/12\).
The three [retained matrix inequalities](TWO_DISK.md#1-three-successive-retained-entropy-bounds)
thus imply \(d\langle S_0\rangle\le\eta\langle j(X)T\rangle\)
under the following conditions.

| Weight \(d\) | Extra lower bound on \(H-b\) | Extra bound on \(\lvert w\rvert\) |
|---:|---:|---:|
| .75 | None | None |
| 5 | \(-.032\) | 1.125 |
| 12 | \(-.013\) | .39 |

As in the previous proof the verifier compares the margins with
the actual binary64 window endpoints.

For \(C\ge\langle jT\rangle,\ C>d\), it follows that
\[
 \langle S_0\rangle\le s_0=C\delta/d,\qquad
 h\le\frac{(C/d-1)\epsilon}{3c_b-\epsilon\kappa}.
\]
The latter follows by retaining the term \(\eta\langle T\rangle\)
in the mean identity and using \(\langle T\rangle\ge1-\kappa h\).
For an upper bound \(h_*\) on \(|h|\), put
\(U=3b h_*+\sqrt{96s_0/11}\). The previous entropy-to-norm
argument applies whenever
\[
 (1-U/128)^{-128}<A_*<B_*^2,\quad U<1,
 \qquad B_*(Y^2-A_*)^2>3A_*^2(Y-1)^2(Y-B_*)\quad(Y\ge B_*).
\]
Specifically concavity and \(S_0\ge11u^2/32\) give \(u\le U\).
With \(Y=1+bE\) the polynomial inequality then implies
\(S_0\ge3b^2E^2/B_*\). Thus
\(\|E\|^2\le B_*s_0/(3b^2)<n_*^2\).
All polynomial tests use rational root counting.

## 2. A polynomial identity for the full moment

For the multiplier \(j\) in [the matrix algebra](verify_order_two.py),
\[
 24<j<55.1,\qquad j_0=\int_0^1j(X)\,dX=63104/1925 .
\]
Since \(j\) is even, \(g(X)=\int_0^X(j-j_0)\,dX\) vanishes at
both ends. The polynomial
\[
 r=-\frac{493}{371263200}
 (60025X^8-279100X^6+253374X^4-955180X^2-7462991)
\]
satisfies \(D(Dr'-Xr)=g,\ 0\le Dr<10\).
For any vanishing boundary test \(F\),
\(\langle F'+wF/D\rangle=0\) by the density \(t\).
Use \(F=g\) and \(F=Drw\), recalling
\(w'=(qbE+H-b)/H+(Xw-w^2)/D\). These identities give
\[
 \langle j\rangle-j_0=-\langle gw/D\rangle
                   =\left\langle Dr\,\frac{qbE+H-b}{H}\right\rangle.
\]
Subtracting 5 from \(Dr\) in the term containing \(E\) gives
\(\langle Dr E\rangle\le5(h_*+n_*)\).
Also \((H-b)/H\le1/21\). Split \(j(T-1)\) at \(j=40\)
and use \(R(\log T)\ge3(T-1)^2/(4T+2)\) and Cauchy–Schwarz as in
[the first moment argument](ONE_WIDE.md#3-using-the-phase-moment-to-improve-1).
Given \(H/b\ge H_*\), we obtain the updated upper bound
\[
 \langle jT\rangle<
 32.79+10\left(\frac1{21}+\frac{q(h_*+n_*)}{2H_*}\right)
             +.041+16\sqrt{2.01s_0}.                                \tag{1}
\]

## 3. Controlling the change of phase

Put \(A=1-x^2,\ Q=bA(1+\nu),\ x=-\cos\theta,\ X=-\cos\phi\).
The [centered Green estimates](ONE_DISK.md#2-operator-bounds) give
\[
 |\nu+qh|\le c,\qquad |\partial_\theta\nu|\le2c,
 \qquad c=q n_*/\sqrt3.
\]
For the average in \(d\theta/\pi\), integrating twice as in
[the phase proof](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
gives \(\overline{\nu}=-q\langle WE\rangle\), with
\(W=4\sqrt A/\pi,\ \langle W\rangle=1,\ \|W-1\|^2<1/12\).
Hence \(|\overline{\nu}+qh|\le c/2\). With \(B=1-qh_*>c\),
\[
 \sqrt{b/H}=\overline{(1+\nu)^{-1/2}}
 \le\frac{3/4}{\sqrt{B-c}}+\frac{1/4}{\sqrt{B+c}} .               \tag{2}
\]
Indeed replace \(1-qh\) by its lower bound \(B\) and use the
chord of the convex inverse square root on \([B-c,B+c]\).
The centered fluctuation has average at least \(-c/2\).

Write \(a_1=d\theta/d\phi=\sqrt{b(1+\nu)/H}\) with minimum
\(\ell\) and maximum \(M\). Then \(\ell\le1\le M\) and
\(M/\ell\le\sqrt{(B+c)/(B-c)}<\xi\). Comparing distances to
both endpoints and using concavity of sine gives
\(\ell\sin\phi\le\sin\theta\le M\sin\phi\).
For example, \(\ell\phi\le\theta\le\pi-\ell(\pi-\phi)\),
and the inverse comparison gives the second inequality.
The two endpoint distances also give
\[
 |\phi-\theta|\le
 \pi\frac{(M-1)(1-\ell)}{M-\ell}
 \le \pi\frac{\sqrt\xi-1}{\sqrt\xi+1}.
\]
For \(\theta\ge\phi\), maximize
\(\min((M-1)\phi,(1-\ell)(\pi-\phi))\), and use the reversed
distances otherwise. At a fixed ratio \(M/\ell\), the worst
case occurs at \(M\ell=1\) by the arithmetic-geometric mean.
When \(M=\ell=1\) the distance is zero.

Consequently \(1/\xi\le a_1\sin\phi/\sin\theta\le\xi\).
Differentiating \(t=a_1\sin\theta/\sin\phi\) gives
\[
 \begin{aligned}
 w&=\sin\phi\,\partial_\theta a_1
    +(a_1\sin\phi/\sin\theta-1)\cos\theta+\cos\theta-\cos\phi,\\
 |w|&\le c/(B-c)+\xi-1+\pi(\sqrt\xi-1)/(\sqrt\xi+1).               \tag{3}
 \end{aligned}
\]
Here \(H/b\ge B-c\) by the minimum bound on \(1+\nu\), and
\(|\partial_\theta a_1|\le c/(B-c)\).

Starting at \(C=56\) from \(j<55.1\) and \(\langle T\rangle<1.001\),
the following rows verify (1)–(3). The last column is an upper
bound on \(\langle jT\rangle\). Each row uses the preceding bound.
The third and fourth rows give entry into the two smaller matrix
windows respectively.

| \(d\) | \(C\) | \(h_*\) | \(A_*\) | \(B_*\) | \(n_*\) | \(H_*\) | \(\xi\) | \(\lvert w\rvert\) | Updated \(C\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .75 | 56 | .1477 | 1.4959 | 1.2381 | .6207 | .6546 | 1.4604 | 1.324 | 41.2 |
| .75 | 41.2 | .1082 | 1.403 | 1.1935 | .5227 | .7321 | 1.3521 | 1.003 | 39.4 |
| .75 | 39.4 | .1034 | 1.3913 | 1.1886 | .5101 | .7415 | 1.3398 | .967 | 39.4 |
| 5 | 39.4 | .0138 | 1.1255 | 1.0619 | .1868 | .9354 | 1.101 | .283 | 35.2 |
| 12 | 35.2 | .0039 | 1.073 | 1.0369 | .1126 | .9661 | 1.0591 | .166 | 34.4 |

## 4. The sign of the mean on the real chart

Use the [order-two chart](TWO_DISK.md#2-an-order-two-chart-in-the-actual-warp-coefficients)
in the first and fifth normalized Legendre coefficients \(s,z\)
of \(E\), with \(\rho^2=|s|^2+|z|^2\). All candidates from §3
lie in that chart. Indeed take \(n=.113,\ h_*=.004\). The
real complementary estimates there give
\[
 \begin{aligned}
 V_* &= 1.26n/(1-3.58n-2.88 h_*)<.29,\\
 d_* &=1-b(h_*+2.35n\sqrt{1+V_*^2})>0,\\
 \|X\| &\le n(.95n+(4.67n+2.81h_*)V_*)/d_*<.035 .
 \end{aligned}
\]
Here \(X\) is the warp complement. The first denominator is
positive, so the mode has nonzero fifth projection before
normalization. The chart uniqueness argument applies.

On the complex chart \(\rho<R=.135\), \(|h|<.044\).
Retain the mean coefficient \(t/24\) from each degree of the
[actual-coordinate recurrence](TWO_DISK.md#3-jet-and-curvature-verification),
where \(t\) is the obstruction coefficient returned by the
polynomial solve. Interpolate on the 27 rays
\(s=i\lambda/\sqrt3,\ z=\lambda/\sqrt{11}\) for \(0\le i\le26\),
which determines the mean polynomial through degree 26.
Let \(a_j\) be the sum of absolute coefficients at degree \(j\)
after returning to normalized coordinates. The odd terms vanish
and the quadratic determinant test gives \(h_2\le-.085\rho^2\)
on real inputs. The verifier checks
\[
 \sum_{j=2}^{26}a_jR^j<.007,\qquad
 \sum_{j=4}^{26}a_j n^{j-2}
 +.051(n/R)^{27}/n^2<.05 .
\]
The second term bounds the normalized remainder by Schwarz
on complex lines. Monotonicity therefore gives
\(h\le-.035\rho^2\) for real \(\rho\le n\).

Now \(|h|\le.0021\) and the mean identity gives
\(\langle S_0\rangle\le1.001\delta\). The norm test in §1 with
\(A_*=1.042,\ B_*=1.0218\) yields \(\|E\|<.0653\).

## 5. Curvature and counting

For \(\Phi=(K/K_2-1)/b^2\), the [degree-44 exclusion](TWO_DISK.md#3-jet-and-curvature-verification)
gives \(\Phi\le-3.8\rho^2\) up to .075. Hence every candidate
has \(\rho<r=.058\) since \(3.8r^2>1/80\).
At this larger inner radius repeat the Hessian tests with
\(e=.002\). For each quantity, with its own absolute coefficient
sums \(a_j\) and remainder constant \(C\), the Hessian variation
bound is
\[
 \sum_{j=3}^{44}j(j-1)a_j r^{j-2}
     +2C((r+e)/R)^{45}/e^2 .
\]
The bounds are below .53 for \(\Phi\) using \(C=10^8+1\)
and .1 for \(J\) using \(C=1\). The quadratic and linear
terms thus give \(7I<-D^2\Phi<35I,\ |\nabla J|>.99\).
The superlevel is a closed disk by strict concavity and
exclusion on its bounding circle. Each regular oval meets
\(z=0\) twice. Its normal turns with speed at least
\(7/(35r)>.1/.99\), greater than the speed of the direction
of \(\nabla J\), which has winding zero. This gives two simple
extrema. The [affine signs](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
give the stated table exactly as in the previous proof.

## Replay

Run **python3 -B two_moment.py** with assertions, python-flint,
SymPy and an IEEE binary64 C++17 compiler as in
[the original verification](ORDER_TWO.md). The
[verifier](two_moment.py) includes all three matrix runs, the
bilinear norm and chart checks, and both Taylor calculations.
See [the full replay](two_moment_replay.txt). These analytic
estimates and certificates remain outside Lean.
