# Wider transition intervals at orders 0, 2, 4 and 6

**Extensions.** The [order-zero derivative proof](research/detached/zero_band.md) and
[order-two proof](TWO_MOMENT.md) now give both counting tables down
to \(99K_0/100\) and \(K_2(1-b_2^2/80)\), respectively.
The [order-four and order-six proof](EVEN_DISK.md) extends both
tables to \(K_4(1-b_4^2/1000)\) and \(K_6(1-b_6^2/2500)\).

Use ordered axes and the normalization of [the counting theorem](PHASE_COUNTS.md).
For each of these four orders put
\[
 l=n+3,\quad \lambda=l(l+1),\quad b=10/(3\lambda-8),\quad m=(1-b)/3,
 \quad \alpha=2-2m,\quad \beta=2-4m,\quad K_n=m^3\alpha^2\beta,
 \quad L_n=K_n\exp(-10^{-8}b^2).
\]

**Theorem.** Over \(K\ge L_n\) the completed order surface is one closed
disk whose only angular critical point is the homogeneous maximum.
Every \(L_n\le K<K_n\) gives one oval, with two affine resonances.
Deleting them leaves one arc per first-axis sign, both attached to Kerr.
At and above \(K_n\) there are no non-affine profiles of this order.
For the log slope ratio \(\mathfrak r=\log(k_R/k_L)\), let \(r_a>0\)
be its positive affine value and \(r_{\max}>r_a\) its maximum on the
oval. The non-affine counts at fixed \(K<K_n\) in this interval are

| Range of \(\lvert\mathfrak r\rvert\) | Count | Signs |
|---|---:|---|
| Below \(r_a\) | 2 | Opposite |
| Equal to \(r_a\) | 1 | \(-\operatorname{sgn}\mathfrak r\) |
| Between \(r_a\) and \(r_{\max}\) | 2 | Both \(-\operatorname{sgn}\mathfrak r\) |
| Equal to \(r_{\max}\) | 1 | \(-\operatorname{sgn}\mathfrak r\) |
| Above \(r_{\max}\) | 0 | |

At positive orders in the theorem, no smaller index occurs in the
whole band, and \(M_{n-1}<L_n\). These logarithmic widths exceed the
[previous widths](DETACH_FINITE.md) by factors
\(10^{36}(b\lambda l)^2>10^{38}\). They are still small in absolute
terms. No conclusion about components confined below \(L_n\) is implied.
The proof is computer-assisted and outside Lean.

## 1. Stronger entropy certificates

Use the variables of [the low-order proof, §§1–2](DETACH_FINITE.md).
Consider a regular profile admitting a mode of order **at most**
\(n\), with \(K\ge L_n\). Let
\[
 r=10^{-8},\quad \epsilon=b^2r,\quad k=\log(K/K_n)\in[-\epsilon,0],
 \quad T=\langle G/m-1\rangle_x,
 \quad c_b=(4b+5)/((2+b)(1+2b)),\quad a_0=1-bc_b.
\]
The upper limit on \(k\) follows from [even rigidity](FINITE_EVEN.md).
Subscript \(x\) means integration in \(dx/2\). Write
\[
 e=G/m-1,\quad f=\log(1+e),\quad v=\log(P/(G\alpha)),\quad
 u=3f+v,\quad \zeta=-3f-2v,\quad j=\zeta+k=\log(J/\beta),
 \qquad J=K/(GP^2).
\]
The inverse mean estimate gives
\[
 m\langle G^{-1}\rangle_x\le e^{\epsilon/3}(1-a_0T)
 \le 1-a_0 T+\epsilon .
\]
Indeed \(T>-1\) and \((1+a_0)/(3-\epsilon)<1\). With
\(\epsilon<2\cdot10^{-9}\), the same Jensen argument as previously
bounds the inverse mean by \(1+10^{-7}\). At order zero the Green
estimate still gives \(Q/[b(1-x^2)]<6/5+1/10000\).
At positive orders [the phase upper bound](ORDER_PHASE.md) becomes
\[
 H/b\le 1+\frac{3m}{b}\left[
 \frac{(1-a_0)(32/(3\pi^2)-1)}{(1+\sqrt{a_0})^2}
 +\frac{2\cdot10^{-9}}{1-a_0}\right].
\]
This is below 1.05 at order two and 1.06 at four and six. At all
three positive orders \(K\ge(1-10^{-9})K_n>26/625\), so the previous
lower phase and product bounds apply. The extra polynomial tests at
four and six are replayed at \((1-10^{-9})K_n\).

Put \(R_u(y)=e^y-1-y\), and
\(S_0=3R_u(f)+2R_u(v)+R_u(\zeta)\).
In [the retained remainder test](DETACH_FINITE.md#2-retaining-a-quadratic-remainder-in-the-spectral-bound)
subtract \((3d_0,2d_0,d_0)\) from the coefficients
\((g_*,l_*,j_*)\) in place of the three common subtractions.
The [verifier](low_even.py) checks the same positivity and tail
conditions for the reduced coefficients, including every matrix
test. It bounds the reduced third coefficient by \(C-d_0\).
All changed C++ literals are exact dyadics.

| \(n\) | \(d_0\) | \(C\) | Visits |
|---:|---:|---:|---:|
| 0 | 1/32 | 5 | 3,387,412 |
| 2 | 1/2 | 60 | 6,493,090 |
| 4 | 2 | 400 | 557,816 |
| 6 | 8 | 900 | 2,946,926 |

The same integrated mode inequality, divided by the positive
weighted squared norm of the polynomial coefficients, now gives
\[
 d_0\langle S_0\rangle_x\le C(e^{-k}-1)\langle J\rangle_x/\beta.
\]
Let \(S\) replace \(\zeta\) by \(j\) in \(S_0\). The mean identities yield
\[
 \langle S\rangle_x+k=3bc_bT,\qquad
 \langle S_0\rangle_x=3bc_bT+(e^{-k}-1)\langle J\rangle_x/\beta .
\]
Consequently \(T/b\ge-r/(3c_b)\),
\(\langle J\rangle_x/\beta=1-4mT/\beta\le1+4mb r/\beta\), and
\[
 .77r<\sigma^2:=T/b+r\le
      (1+1.01C/(3c_b d_0))r < (.0006)^2 .
\]
Here \(e^{-k}-1\le\epsilon/(1-\epsilon)\). This estimate uses no
assumption of proximity to a known branch.

## 2. A centered phase chart

Use the variables, normed spaces and updates of
[the projected phase chart](PHASE_CHART.md#1-variables-and-projected-equations)
and the notation of [the finite extension, §4](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball).
In particular \(X=-\cos\theta,\ d=1-X^2,\ t=dx/dX,\ g=t_\theta/t,\)
\(h=H/b=1-\delta,\ F=f/b,\ U=u/b,\ v_s=v/b,\ j_s=j/b,\ \kappa=k/b\).
Unmarked means and norms use \(dX/2\). Fix the parameters
\(s=\langle\sqrt3 X F\rangle,\ Z=\langle\sqrt{2l+1}P_l F\rangle\)
in the complex Euclidean ball of radius \(R=.005\). Denote by
\(F_\perp\) the projection off degrees \(0,1,l\).

The only change in the iteration is to use in the phase and potential
updates the expression
\[
 \widetilde a=\frac{1-b}{h}\big(E_s(F)-\langle w E_s(F)\rangle\big)
       +\langle wg^2\rangle,\quad
 w=4\sqrt d/\pi,\qquad E_s(F)=(e^{bF}-1)/b .
\]
This removes the linear dependence on \(\delta\) in the numerator.
It agrees with \(a=((1-b)E_s(F)-\delta)/h\) on every genuine profile,
by \(\langle w(a-g^2)\rangle=0\). It also agrees at every fixed point
because the unchanged constant update imposes exactly this identity.

Use the following input factors, each multiplied by \(R\).

| Quantity | Factor |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | 1.22 |
| \(\|F_\perp\|_2\) | .25 |
| \(\|F\|_\infty/\sqrt l,\ \|U\|_\infty/\sqrt l\) | 3.5, 4.8 |
| \(\|U\|_2,\ \|\sqrt d\, U_\theta\|_\infty\) | 3.6, 9 |
| \(\|v_s\|_2,\ \|j_s\|_2\) | 4, 6 |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | 1.2, .9 |
| \(\lvert\delta\rvert,\ \lvert\kappa\rvert\) | .30, 2 |

The centering map \(y\mapsto y-\langle wy\rangle\) has norm at most
\(\|w\|_2<1.05\), by splitting off the ordinary mean and using
\(1+\|w-1\|_2^2=\|w\|_2^2\). Put
\[
 h_*=(1-.30R)^{-1},\quad e_*=(1-b(3\cdot3.5+2\cdot4.8+2)\sqrt l R/3)^{-1},
\]
\[
 A(z)=1.05(1-b)h_*\left(z+b e_*\,3.5\sqrt l\,1.22R/2\right)+1.2^2 R,
 \qquad V(z)=35A(z)/6+35\cdot1.2^2R/4 .
\]
The exponential remainder bound follows by successive term ratios.
Thus \(\|\widetilde a\|_2\le A(1.22)R\). Its **even part** has norm
at most \(A(.25)R\), since the constant is removed and the linear
terms in degrees 1 and \(l\) are odd. The linear phase operator
\(\mathcal T/2-I/6\) commutes with reflection and has norm at most
\(1/6\). Also \(\|I/4-\mathcal T/2\|\le1/4\).
Consequently \(\|V\|_2\le V(1.22)R<9R\), and the even part has norm
at most \(V(.25)R\).

The [complementary inverse](PHASE_CHART.md#2-the-simple-eigenvalue)
uses the [finite spectral sum](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
\(S_*<1\) and diagonal norm \(K_n'<1.35\). Since the diagonal
kernel is even, the shift equation on \(|\tau|\le l/10\) has
right side bounded by \(\tau_*R\) with
\[
 \tau_*=1.35\left(V(.25)+\frac{81RS_*}{.95-9RS_*}\right),\qquad
 \tau_*R<l/10,\quad
 \frac{\tau_*}{\lambda-8/3-\tau_*R}<.30 .
\]
The same uniform bounds apply on the straight segment from zero
potential, so the simple root has index \(n\) for smooth real inputs.

All other rows are computed by the strict inclusion formulas of
[the finite extension](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
with the displayed factors, \(A(1.22)\) for the phase bound, and
the following replacements.

* For the inverse of \(\mathcal D-2\) use
  [the telescoping bound](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030)
  \(\sqrt{49/108}<.674\). For the complementary inverse at degree
  \(l\) use .56 on the unscaled derivative by the two adjacent
  gaps. Thus the derivative estimate uses \(.62+.56=1.18\).
  The partial fraction coefficient is bounded by
  \(\alpha h_*/(b(\lambda-2))<.45\).
* The moment of \(w\) against degree \(l\) vanishes by parity.
  The complex disk for \(\xi=b(\lambda-2+2\delta)/\alpha\) has
  real center between 0 and 3 and radius smaller than both distances
  to the endpoints, and \(|\xi|\le b\lambda/\alpha\).
* Check also the additional row \(f_2 R<.25\) where
  \(\|F_\perp^+\|_2\le f_2R^2\). The computed angular bound
  \(K_*\) from (9) there satisfies both \(K_*<900\) and
  \(bK_*R<2\).

Thus the strict inclusion and [holomorphic fixed point argument](PHASE_CHART.md#existence-uniqueness-and-analytic-dependence)
apply in the equivalent norm including the additional projection.
On the local bifurcation sheet all the modified updates hold. The
[analytic continuation of the omitted equations](PHASE_CHART.md#4-why-this-chart-describes-genuine-solutions)
therefore applies unchanged, with the same endpoint regularity and
index. We obtain genuine real profiles and a holomorphic
\(\Gamma=\log(K/K_n)/b^2\) satisfying \(|\Gamma|<900R^2\).

## 3. Exhaustion of the band

Here are details of the real estimates so that no large-degree
hypothesis is needed. Let \(s_0=.0006\). From §1,
\(|T|\le b\sigma^2\), and
\[
 |k|,\langle S\rangle_x\le7.5 b^2\sigma^2,\qquad
 \langle e^2/(1+e)\rangle_x\le bc_bT+\epsilon\le2.5 b^2\sigma^2 .
\]
These follow by writing \(T=b(\sigma^2-r)\) and using
\(1.5<c_b<2.5\). Cauchy–Schwarz gives
\(\langle|e|\rangle_x\le1.6 b\sigma\). The log bound
\(f^2\le e^2/(1+e)\) and
[positive and negative parts](ODD_EXTEND.md#1-bounds-on-all-competitors)
give \(L^2_x\) bounds on \(f,v,j,u\) respectively of
\((1.59,4,8.8,7.3)b\sigma\).
The [centered Green estimate](FINITE_EVEN.md#3-relative-length-shift)
gives
\[
 |Q/(b(1-x^2))-1|,\ |\delta|\le.94\sigma,\quad
 Q/(b(1-x^2)),h>.999,\qquad .998<t<1/.998 ,
\]
using \(s_0+\sqrt{10(1/12+.4bs_0)}<.94\).

Use the fluxes \((Qf_x)_x=2mf+\alpha v+N_f\) and
\((Qu_x)_x=-2bu+D_u\) of [the finite extension](ODD_EXTEND.md#1-bounds-on-all-competitors).
Then
\[
 \langle N_f\rangle_x,\quad\langle Q(1+e) f_x^2\rangle_x,
 \quad\langle |D_u|\rangle_x\le6b^2\sigma^2 .
\]
For the first two use \(\alpha\langle S\rangle_x/2\) by
[testing with \(e\)](FINITE_EVEN.md#2-inputs-and-a-stronger-mean-square-estimate).
For the third use \(D_u\ge-\beta\epsilon\) and
\((6-4m/\alpha)bT+2\beta\epsilon\) as in
[the shifted proof](ODD_BELOW.md#2-the-shifted-mean).

With \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\),
both remainders are pointwise bounded by \(10e^M\).
The [two-ended endpoint estimate](SEVEN_CAPTURE.md#2-endpoint-and-entropy-bounds)
bounds their contributions to either sup norm by
\[
 \frac{12 b\sigma^2}{.999}\big(1+\log(2/(b\sigma)^2)+M\big)
 <(.07+.003M)\sigma .
\]
This uses monotonicity in \(b\sigma\) and \(2/(bs_0)^2<e^{24}\).
Include the linear sources at cost \(2\sqrt2/(.999b)\) times
their \(L^2_x\) norms and add the absolute means. This gives
\[
 \|f\|_\infty\le(22+.003M)\sigma,\qquad
 \|u\|_\infty\le(18+.003M)\sigma,\qquad
 M\le(103+.015M)\sigma<.065 ,
\]
where the final bound follows by moving the \(M\) term to the left.
Thus \(1+e>.93,\ \langle e^2\rangle_x\le2.7b^2\sigma^2\) and
\(R_u(y)\le.52y^2\) for the three inputs.

The [real phase estimates](SEVEN_CAPTURE.md) with
\(A_0=\sqrt{2.7+.94^2+2\cdot.94s_0}/.999,\ W=A_0/.998^{3/2}\)
give
\[
 \|g\|_\infty<1.7\sigma,\quad \|g/\sqrt d\|_2<1.2\sigma,
 \quad\|V\|_2<12\sigma .
\]
If \(n>0\) and the index were smaller, the first \(n\) reference modes
would have perturbation matrix norm at most \(n\cdot1.9\cdot12s_0\).
But \(E_n/h-E_{n-1}\ge2l-\lambda\cdot.94 s_0\) exceeds this bound,
contradicting the [variational condition](EVEN_BANDS.md#2-preserving-the-length-dependence-of-the-fourth-moments)
on this subspace. Thus the index is exactly \(n\).
The strict bound on \(M_{n-1}\) follows by
[compactness including affine limits](COMPACTNESS.md) at positive
angular levels.

After converting measures, \(F,U,v_s,j_s\) have \(L^2\) bounds
\((1.61,7.4,4.1,9)\sigma\). The flux estimates give
\(\|F_\theta\|_2<14\sigma\) and
\(\|\sqrt d U_\theta\|_\infty<16\sigma\) by the identities in
[order-seven capture, §2](SEVEN_CAPTURE.md#2-endpoint-and-entropy-bounds).
In addition \(|\kappa|<.01\sigma\). Put
\(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\).
In [the scaled sources (8)](ODD_EXTEND.md#4-analytic-chart-on-a-larger-ball)
the quadratic terms \(N/h,B/h\) have \(L^2\) bounds
\((16,50)\sigma M_0\) using one factor in each norm. Thus
\[
 \|D\|_2\le50\sigma M_0+35\sigma^2,\qquad
 \|J_{\rm chart}\|_2\le16\sigma M_0+165\sigma^2 .
\]
Here \(J_{\rm chart}\) is the scaled source in the \(F\) equation,
distinct from the positive variable \(J\) in §1.
The inverses of §2 give
\[
 \|U\|_\infty\le 2\cdot7.4\sigma+.674\|D\|_2,\quad
 \|F\|_\infty\le\sqrt{2l+5}\cdot1.61\sigma+\|D\|_2+.76\|J_{\rm chart}\|_2 .
\]
Indeed \(1.3/\sqrt l<.76\) and
\(.45(.674+\sqrt{2l+1}/(\lambda-2)+.76)<1\).
Hence \(M_0\le15\sigma+63\sigma M_0+161\sigma^2<16\sigma\).
This places every input strictly in the ball of §2, including
\(\|F_\perp\|_2\le\|F\|_2\), and gives
\(\sqrt{s^2+Z^2}\le1.61\sigma<.001\). The eigenvalue is the
index-\(n\) root already identified in §2. Fixed point uniqueness
therefore captures all competitors.

## 4. Curvature, counts and replay

On the real disk of radius \(\rho=.001\), apply the
[exact degree recursion and Cauchy bound](ODD_EXTEND.md#6-hessian-and-transition-counts)
to the genuine profiles. The recursion uses the original equations
since the centering identity holds at the fixed point. The
[jet calculator](odd_extend_jets.py) checks both linear coefficients vanish.
The tail in the Hessian after degree 10 is bounded by
\(5400\sum_{j>10} j^2(\rho/R)^{j-2}\).
Adding the terms of degrees 3 through 10 gives total drift below .44.
Including the full quadratic cross term, one obtains
\[
                 -38 I<D^2\Gamma<-3.5 I .
\]
The boundary lies below \(-10^{-8}\) by integration from the seed.
Strict concavity and exhaustion prove the disk and oval claims.
The affine intersections and sign changes follow by
[monotonicity and transversality](PHASE_COUNTS.md#counts-at-a-fixed-angular-constant).

The [log slope estimates](ODD_EXTEND.md#ratio-levels) with the
factors of §2 and Cauchy radius \(R-\rho\) give
\(\|D^2\mathfrak r\|<30\) and
\(\|\nabla\mathfrak r\|>2(1-b)/\sqrt3-30\rho>.7\).
Since \(38\rho\cdot30<3.5\cdot.7\), the oval normal turns faster
than the slope gradient. The same winding argument gives precisely
two nondegenerate extrema. The [affine sign theorem](AFFINE_SIGN.md)
then gives the count table.

Run the following with assertions enabled, Python with SymPy and
python-flint, and an IEEE binary64 C++17 compiler.

```sh
python3 -B low_even.py
```

The [saved replay](low_even_replay.txt) includes the four generated
C++ source hashes and 13,385,244 interval visits. The option
`--bounds-only` skips the interval certificates. Rounded diagnostic
numbers in the log are for reading only. The scalar tests use rational
bounds, and the program checks the source hashes of its input
certificates before modifying temporary copies.
