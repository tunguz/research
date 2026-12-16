# Order zero through 159/160 of the maximum

The [centered variance and derivative proof](research/detached/zero_band.md)
extends both counting tables down to \(99K_0/100\).

Work with the ordered axes, \(\Lambda=-1,\ c=1\), and averages in
\(dx/2\) on \([-1,1]\). Set
\[
 m=3/14,\quad b=5/14,\quad q=3m,\quad K_0=3267/117649,\qquad
 L=\frac{159}{160}K_0=\frac{519453}{18823840}.
\]

**Theorem.** Over \(K\ge L\) the order-zero space completed by its
affine resonances is a closed disk. The homogeneous maximum is its
only angular critical point. Every \(L\le K<K_0\) gives a circle
with two affine marks and one open arc of each sign upon their
removal. There are no non-affine profiles of this order at or above
\(K_0\). In particular every detached component lies below \(L\).

On such a circle write \(J=\log(k_R/k_L)\) for the log ratio of
inward slopes, \(r_a>0\) for its positive affine value, and \(r_*\)
for its maximum. Then \(r_a<r_*\) and the counts of ordered
non-affine profiles are as follows.

| Prescribed ratio | Count | Sign |
|---|---:|---|
| \(\lvert J\rvert<r_a\) | 2 | One of each |
| \(\lvert J\rvert=r_a\) | 1 | \(-\operatorname{sgn}J\) |
| \(r_a<\lvert J\rvert<r_*\) | 2 | Both \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert=r_*\) | 1 | \(-\operatorname{sgn}J\) |
| \(\lvert J\rvert>r_*\) | 0 | |

The width below \(K_0\) increases by 25% over [the previous
interval](ZERO_WIDE.md). The proof first confines **every** candidate,
then uses a larger complex chart to control the Taylor series near
the edge of that confinement. It does not settle the lower levels.

## 1. Variance capture

Use \(H=\log(Q/[b(1-x^2)])\), \(u=\log(G/m)\),
\(v=\log(P/[2m(1-m)])\), \(\psi=2u+v\), \(e=e^u-1=bE\),
\(T=\langle e\rangle\), \(\zeta=-u-2v\), \(t=e^\zeta\),
\(D(y)=e^y-1-y\), and \(S=3D(u)+2D(v-u)+D(\zeta)\).
Put \(\epsilon=1/160\) and \(\eta=1-K/K_0\).
[Global rigidity](ORDER_ZERO.md) gives \(0\le\eta\le\epsilon\)
for the profiles in question.

We use the [comparison and flux identities](ZERO_WIDE.md#1-three-bounds-from-one-pointwise-inequality)
with the following refinements. For \(\alpha=1-.335\epsilon\)
we have \(\alpha^3<1-\epsilon\). Consequently the
[inverse mean estimate](ZERO_ATTACHMENT.md#5-consequence-for-the-angular-interval)
gives
\[
 1-T\le m\langle G^{-1}\rangle\le(1-19T/44)/\alpha,
 \qquad T\ge-\tau=-\frac{1-\alpha}{\alpha-19/44}.
\]
Thus \(m\langle G^{-1}\rangle\le1+\tau\),
\(e^H\le(1-8m/[3(1+\tau)])/b\) and
\(\langle t\rangle\le t_*=(1+3\tau/4)/(1-\epsilon)<1.01\).

The [verifier](zero_schur.py) uses the [previous interval
algorithm](ZERO_WIDE.md#2-the-nine-comparisons) to prove the same
pointwise comparison \(R\ge a e^2+c S+\delta D(\zeta)\) on the
following domains. Every entry is in units of \(1/256\). A dash
means no condition. Steps 1–6 use the original multipliers and
7–11 use the second set of multipliers from that algorithm.

| Step | Lower \(H\) | Upper \(H\) | Upper \(\psi\) | \(a\) | \(c\) | \(\delta\) |
|---|---:|---:|---:|---:|---:|---:|
| 1 | — | 49 | — | 0 | 12 | 8 |
| 2 | — | 49 | — | 20 | 0 | 20 |
| 3 | −245 | 49 | 490 | 56 | 0 | 12 |
| 4 | −147 | 49 | 490 | 122 | 0 | 16 |
| 5 | −126 | 39 | 490 | 0 | 38 | 8 |
| 6 | −78 | 39 | 250 | 190 | 0 | 16 |
| 7 | −60 | 33 | 250 | 430 | 0 | 16 |
| 8 | −46 | 25 | 250 | 0 | 64 | 16 |
| 9 | −37 | 24 | 178 | 515 | 0 | 16 |
| 10 | −33 | 21 | 175 | 0 | 68 | 12 |
| 11 | −32 | 21 | 170 | 556 | 0 | 16 |

Write
\[
 j=\frac{8\cdot77}{7\cdot1250}(5+45x^2+15x^4-x^6),\qquad
 j_0=\langle j\rangle=1408/875 .
\]
The integrated comparison bounds the mean of the right side by
\(\eta\langle jt\rangle\). Put \(w=\eta(j-j_0)/\delta\), so
\(|w|\le d=3\epsilon/\delta<1\).
Use \(w(t-1)\le D(\zeta)-w-\log(1-w)\), cancel the entropy term,
and average the power series for the last two terms **before**
taking absolute values. This yields
\[
 a\langle e^2\rangle+c\langle S\rangle
 \le \epsilon j_0t_*+\delta\left[
 \sum_{k=2}^{32}\frac{(\epsilon/\delta)^k}{k}
       \left|\langle(j-j_0)^k\rangle\right|
       +\frac{d^{33}}{33(1-d)}\right].
\]
All moments here are exact rational polynomial integrals.

Use the latest bounds \(U,V\) on \(\langle e^2\rangle,\langle S\rangle\).
The centered Green estimate gives \(e^H\le1+(9/5)(\tau+\sqrt{U/3})\)
and
\[
 e^H\ge1-(9/5)(T+\sqrt{(U-T^2)/3}).
\]
Since \(T\le44V/75\), the worst lower bound is at
\(T=\min(44V/75,\sqrt{3U/4})\). For the upper bound on \(\psi\),
start with \(y=2.1\) as in the previous proof. When \(\psi\le y\),
the bound \(S\ge(3/8-y/32)\psi^2\), the mean estimate
\(\langle\psi\rangle\le(30/11)T\) and the
[concave maximum inequality](ONE_WIDE.md) give the valid update
\[
 y\gets\frac{30}{11}\frac{44V}{75}+
                \sqrt{\frac{3V}{3/8-y/32}}.
\]
Six updates suffice in each step that needs \(\psi\).
The verifier checks each successive domain with outward-rounded
square roots and the degree-12 lower polynomial for the exponential.
Step 11 gives
\[
 \|E\|\le\sqrt U/b\le489902414491/2500000000000<.196 .
\]
In particular \(\operatorname{sd}(G)<.015\), so
[variance capture](ZERO_ATTACHMENT.md#4-capturing-every-order-zero-profile-of-small-variance)
applies.

## 2. A weighted Gram estimate for the complex chart

Use the [orthogonal decomposition and operators](ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients)
\(E=h+N,\ N=L_1+X,\ L_1=sp_1+zp_3,\ w=p+v\).
Here \(v\) denotes the mode complement, independent of the log
variable in §1. Put \(\rho^2=|s|^2+|z|^2\).
Improve four entries of the bilinear norm table as follows.

| Inputs | \(F\) | \(T\) |
|---|---:|---:|
| \(N,p\) | .76 | .884 |
| \(L_1,v\) | .96 | .424 |

For the first row let \(C\) majorize the absolute entries from
input \(p_j\), \(1\le j\le20\), on outputs \(2\le i\le16\).
Use the exact tensor integrals with normalized basis factors
rounded up. For positive weights \(a_j\), the squared operator
norm on these outputs is bounded by
\[
 \max_j \frac{(C^\mathsf{T}Ca)_j}{a_j}.
\]
Indeed the diagonal similarity with diagonal \(a\) bounds the
spectral radius of the Gram matrix by its maximum weighted row
sum. For \(F\) take weights \(7832,10001,5107,1117,72,7\) on
the first six odd indices. For \(T\) use \(10001,8433,1720,187,3\)
on the first five odd indices. All other weights are one.
Add the [output tail](ZERO_ATTACHMENT.md#bounds-for-the-bilinear-maps)
in quadrature. For the second row use the existing row and column
sums with the same tails, retaining tighter rational bounds.

Take \(R=.207,\ C_*=.068,\ V_*=.374,\ N_*=.2179,\ H_*=.156\)
for \(\rho,\|X\|,\|v\|_3,\|N\|,|h|\) respectively.
The [fixed point argument](ZERO_ATTACHMENT.md#2-a-disk-in-the-first-and-third-coefficients)
applies because
\[
\begin{aligned}
 R^2+C_*^2&<N_*^2,\qquad .8 C_*+1.24 N_* V_*<H_*,\\
 .76N_*+(.96R+2.05 C_*+1.4H_*)V_*&<V_*,\\
 R[.884N_*+(.424R+1.74 C_*+.67H_*)V_*]&<(1-.6N_*V_*)C_* .
\end{aligned}
\]
The new chart agrees with the previous one on their overlap by
uniqueness, since the new fixed point lies in the previous product
of balls there. In particular the profiles captured in §1 are on
this chart. The verifier repeats the bounds depending on the
changed radii in the [complex estimates](ZERO_DISK.md#2-complex-bounds).
In particular \(|\nu|<.19,\ \|E\|_\infty<2,\ \|E'''\|_3<11\),
and the derivative bounds at a common central point are unchanged.
Thus \(\Phi=(K/K_0-1)/b^2,\ J,\ h\) have bounds \(10^8,.5,.156\)
on the complex ball.

## 3. Taylor bounds, curvature and counting

Compute all three series through degree 80 on 81 rays using the
[exact recurrence](ZERO_DISK.md#3-exact-taylor-coefficients-in-the-actual-warp-parameters).
For a monomial \(s^i z^j\) of degree \(k>0\), its maximum absolute
value on the complex unit ball is
\[
 \mu_{ij}=\sqrt{(i/k)^i(j/k)^j}
\]
by maximizing over \(|s|^2+|z|^2=1\), with the endpoint convention
\(0^0=1\). Let \(a_k\) sum the absolute coefficients of the
normalized polynomial at degree \(k\) times their respective
\(\mu_{ij}\). The sums of \(a_k R^k\) are below \(1,.5,.045\)
for \(\Phi,J,h\). Thus by Schwarz on complex lines the remainder
of each function at radius \(r\) is at most \(M(r/R)^{81}\),
where \(M=10^8+1,1,.21\), respectively. Put
\[
 B_f(r)=\sum_{k=3}^{80}a_k r^{k-2}+M(r/R)^{81}/r^2.
\]

The verifier checks the quadratic bounds \(h_2\le.12\rho^2\) and
\(3.2\rho^2\le-\Phi_2\le18\rho^2\) on real inputs.
For \((r,Z,y)=(.196,.2,.165),(.165,.128,.151)\) we have
\(.12+B_h(r)<Z\). Thus when \(\rho\le r\), the
[projection estimate](ZERO_WIDE.md#3-shrinking-the-radius-by-the-mean)
gives
\[
 3b^2\rho^2\le[1+b(Zr^2+3C_*)]
          [(75/44)bZ\rho^2+1.01\epsilon],
\]
which implies \(\rho<y\). Hence all candidates lie within .151.
This includes the affine marks by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
and the uniform strict margins. On this ball
\(3.2-B_\Phi(.151)>3\). Since \(3(.128)^2>\epsilon/b^2\),
the superlevel stays strictly inside \(\rho=.128\).

Finally at \(r=.128\), bound each entry of the polynomial Hessian
degree by degree by applying the same monomial formula **after**
differentiation. Bound the norm by the maximum absolute row sum
at each degree. Add the Cauchy bound on the remainder in each
real unit direction,
\[
            2M((r+.003)/R)^{81}/.003^2 .
\]
The Hessian variations from the origin are below \(1.6\) for
\(\Phi\) and \(.22\) for \(J\). Since \(|\nabla J(0)|>.74\),
\[
  4.8I<-D^2\Phi<37.6I,\qquad |\nabla J|>.71,\qquad
  \frac{4.8}{37.6r}>\frac{.22}{.71}.
\]
Consequently the whole superlevel is strictly convex in these
coordinates. Its regular levels are ovals with the normal turning
faster than the direction of \(\nabla J\), which has winding zero.
There are exactly two simple extrema on each oval. The
[transverse signs](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
give the table as in the [disk proof](ZERO_DISK.md#4-exclusion-and-curvature).

## Reproduction and scope

Run the following in this directory with Python assertions enabled,
python-flint, SymPy and a C++17 compiler.

~~~sh
python3 -B zero_attachment.py
python3 -B zero_disk.py
python3 -B zero_schur.py
~~~

The [new replay](zero_schur_replay.txt) records 12,776,522 interval
visits, the source digests and the exact rational checks. This
extension is computer-assisted. The analytic estimates and new
certificates here remain outside Lean.

