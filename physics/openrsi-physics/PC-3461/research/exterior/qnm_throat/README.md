# The invariant angular spectrum and power-law growth on three exact throats

**Result for the isolated near-horizon geometries.** The negative-amplitude example has a third negative gravitational angular eigenvalue where Kerr with the same two angular momenta has two. Both positive-amplitude examples have two where their Kerr comparators have three. On all three non-Kerr throats the entire torus-invariant Durkee–Reall angular spectrum is **strictly above** the effective AdS₂ Breitenlohner–Freedman bound $-1/4$.

For a particular family of smooth perturbations with rapid decay at the AdS₂ end, the extra negative eigenvalue gives an extra channel of growing gauge-invariant horizon curvature. At $\tau=-0.10$ its power is only about $v^{0.00014352}$. This statement concerns an exact throat with a boundary condition at its own timelike end. It does **not** establish a global unstable frequency of a black hole with fixed conformal boundary. For that exterior problem the middle part of the geometry must also be included.

## Certified intervals

Use the reflection-symmetric $n=1$ backgrounds of the [global calculation](../qnm/README.md), with $\tau=(G'''/G)'(0)$, and the [angular conventions](../../spectrum/README.md) with $\mathrm{Ric}=-g$. The eigenvalues $\lambda$ and weights are invariant under the constant change of length units to $\mathrm{Ric}=-4g$. The intervals below have radius $10^{-7}$ around the displayed centers. The first three columns of levels are the **three lowest eigenvalues** of the invariant angular operator with multiplicity. The rest are $\ge 0.20$. The order shown is odd, even, even under interchange of the two rotation axes. The Kerr labels of the dominant components are $j=3,2,4$, respectively, by the numerical decomposition.

| $\tau$ | $\lambda_1$ | $\lambda_2$ | $\lambda_3$ | Matched Kerr $j=4$ lowest |
|---:|---:|---:|---:|---:|
| $+0.10$ | $-0.24278648$ | $-0.17777541$ | $+0.00013707$ | $-0.00013859$ |
| $-0.10$ | $-0.24303636$ | $-0.17775566$ | $-0.00014350$ | $+0.00014198$ |
| $+0.25$ | $-0.24259916$ | $-0.17778947$ | $+0.00033063$ | $-0.00034018$ |

The common Kerr seed has $s=7/5$ and exact $j=4$ eigenvalue zero. The [charge comparison](../../spectrum/matched.py) instead fixes both spins separately at each amplitude. It brackets $m$ within $10^{-13}$ of $0.26924180807822,0.26921946313521,0.26925786802420$ respectively. Thus $s=m/(1-3m)$ is approximately $1.400298541846,1.399694337087,1.400733061270$. This comparison does not fix the applied source at infinity.

For these $s$, the homogeneous $j=0,1$ blocks are positive. For $j\ge2$ put $S=4j(j+1)$. The [homogeneous determinant](../../durkee_reall.py) has a positive two-dimensional block which also occurs as a positive principal submatrix of the remaining three-dimensional block. Its last Schur complement has the sign of $S-24-40s$ at zero. This gives the stated negative counts and the seed zero. The checker brackets the $j=4$ root using that Schur complement. The [Kerr BF test](../../spectrum/README.md#2-what-happens-near-each-homogeneous-seed) excludes BF violation here since $5/9<s<11/7$.

## Physical interpretation on the exact throat

Write $\nu=\sqrt{1/4+\lambda}$ and $h=1/2+\nu$. The zero-frequency radial powers in the ingoing patch are $r^{-h}$ and $r^{h-1}$. They are real throughout this sector. In the lowest odd channel $2\nu$ is about $0.167$ to $0.172$, so dependence on a small frequency through this power can be slow. For example, for real Laplace parameter $p>0$, the neutral horizon-decaying static-chart radial solution on the throat is $\sqrt z K_\nu(pz)$ with $z=1/r$. The ratio of its fast to slow coefficients at $z=0$ is $\Gamma(-\nu)(p/2)^{2\nu}/\Gamma(\nu)$ for the three low levels. The isolated fast-falloff condition excludes this solution. In an exterior the effective ratio imposed by the outer solution is a separate question.

Here is an explicit power-law effect. For $\lambda$ one of the three levels above choose an eigentensor $U$ in the sign convention of the [metric reconstruction](../../reconstruction/hertz.md) by reversing the two angles. Its factors $c_d=\lambda-d(d-1)$ for $d=1,2,3,4$ are all nonzero. Use advanced time $v=T-z$. Put $a=v+i$ and take the real part of
$$
 f=\partial_v\left[a^{-h}(1+ra/2)^{-h}\right],
$$
using the upper-half-plane logarithm, continuous to $1$ at $r=0$. The field is smooth at every finite future-horizon time. Direct differentiation gives $2 f_{rv}+\partial_r(r^2 f_r)-\lambda f=0$ since $\lambda=h(h-1)$. Before the derivative the field in static coordinates is $(2z)^h(T-z+i)^{-h}(T+z+i)^{-h}$. At $z=0$ it and its time derivative have the fast power $z^h$ with no slow coefficient. This makes the neutral radial Wronskian flux zero between such solutions of the same equation. At large $z$ the original field is $O(z^{-h})$ on a fixed time slice. These falloffs and $h>1/2$ imply finite reduced wave energy. The Hardy inequality on the half-line makes the Friedrichs radial form for $-\partial_z^2+\lambda/z^2$ nonnegative. Exponential growth in this isolated radial problem is excluded for the fast condition.

The reconstruction solves the linearized Einstein equations. Its [gauge-invariant curvature](../../reconstruction/hertz.md#5-nontriviality-and-the-role-of-the-hertz-potential) at the future horizon is
$$
 \Omega_{ij}=-\frac{f_{rr}}{2G}U_{ij}
 =-\frac{h(h+1)(2-h)}{8G}\operatorname{Re}(v+i)^{1-h}\,U_{ij}.
$$
The real part here is taken after raising $v+i$ to the power. In particular the norm grows for $h<1$ and decays for $h>1$. At $\tau=-0.10$, the third power $1-h$ is about $+0.00014352$ versus $-0.00014196$ on the matched Kerr throat. The two positive amplitudes reverse this comparison. The choice of one time derivative matters. The undifferentiated wave would have the power $2-h$ and gives curvature growth on **both** sides. The sign test concerns this class of data, not a transition from general stability to instability. Neither the complete non-Kerr throat spectrum outside this symmetry nor a black-hole evolution is described by this argument.

## Proof of the angular bounds

### Removing axis poles

The [background proof](../../spectrum/audit.md#1-existence-proof) uses a contraction of the analytic power series equations. [certify.py](certify.py) uses the same proof at the exact rational amplitudes in this note with initial polynomials from [the positive](../outward/) and [negative](../qnm_ingoing/) archives. It temporarily supplies the new decimal profile to the existing checker, runs its full tests and verifies the sharper uniform bound $10^{-13}$ for errors in $G,G',G'',B,B',P,P',K$ by the same product estimates. No assumed precision of the numerical exteriors enters. The backgrounds in this certificate are the exact horizon solutions inside those balls.

Use the [invariant quadratic form](../../spectrum/audit.md#2-a-single-rayleigh-quotient) with the angular sign $k^\flat=(0,-\sqrt P,0)$ in the radial, fibre, horizontal frame. Expand $GY$ for the angular tensor $Y$ in the orthonormal basis
$$
 \mathrm{diag}(-1,2,-1)/\sqrt6,\quad E_{01},\quad E_{12},\quad
 \mathrm{diag}(1,0,-1)/\sqrt2,\quad E_{02},
$$
where $E_{ij}$ has $1/\sqrt2$ in its two symmetric slots. Write $u_i$ for the coefficients, numbered from 0. The mass is $\int |u|^2dx$, $d=1-x^2$, and the spins are $s_i=0,1,1,2,2$. Define
$$
 T_s y=\sqrt d\, y'+s x y/\sqrt d,\qquad (Tu)_i=T_{s_i}u_i.
$$
The form becomes
$$
 H[u]=\int_{-1}^1 \big[B|Tu|^2+2(Tu)^T W u+u^T V u\big]\,dx. \tag{1}
$$
[check_form.py](check_form.py) gives all scalar coefficients in its function **coefficients**. Its return values are $B,W,M,\mathrm{diag}(V)$ with $V_{ij}=V_{ji}=d^{(s_j-s_i)/2}M_{ij}$ for listed $i<j$ and other off-diagonal entries zero. $W$ has entries only for $s_j=s_i+1$.

[derive.py](derive.py) symbolically checks the identity before discarding total derivatives. More explicitly, set $v_0=\sqrt{B/G}$, $w=-v_0G'/G$, $L=Gv_0w$. To recover the original integrand, add the derivatives of $(dL-s_i x B)u_i^2$ on each diagonal, and subtract the derivatives of $\sqrt d W_{ij}u_i u_j$ on the listed adjacent pairs. All endpoint terms vanish since $u_i$ carries $d^{s_i/2}$ and a smooth factor. The exact symbolic check uses the Ricci expression from the horizon equation and the frame connection. A separate numerical evaluation uses the curvature directly.

### Uniform coefficients

A tube consists of a monomial polynomial of degree at most 22 with Arb ball coefficients and a uniform absolute error. For each product bound the discarded tail by the sum of its absolute coefficients on $[-1,1]$, and include the cross terms from both input errors. For an inverse, use the truncated formal series $q$ and bound $|1/f-q|$ by $\sup|1-fq|/\inf f$. For a square root, bound $|\sqrt f-q|$ by $\sup|f-q^2|/(\sqrt{\inf f}+\inf q)$. The code verifies positivity in each use. Recenter the retained polynomials on 16 subintervals to estimate their sup norms where needed.

With subscript 0 for the Kerr seed and a hat for degree-22 coefficient approximations, the checks yield
$$
\begin{array}{r|rrr}
 & B & W & V\\ \hline
 \text{difference from Kerr} & 0.00017&0.0055&0.082\\
 \text{error from hats} &10^{-11}&2\,10^{-11}&3\,10^{-9}
\end{array}
$$
as strict upper bounds in sup norm, using Frobenius bounds for matrices. For $V$ the hats leave the explicit factors of $d^{(s_j-s_i)/2}$ intact, bounded by one. Also $B>0.192$, $\|W_0\|<1.59$, $V_0>0.76 I$, hence $\|W\|<1.6$, $V>0.67 I$. The approximation error of (1) is at most $3\,10^{-11}\|Tu\|^2+(3\,10^{-9}+2\,10^{-11})\|u\|^2$ by $2ab\le a^2+b^2$.

### Harmonics and the infinite complement

With the positive derivative convention use normalized functions
$$
 u_{js}=\sqrt{\frac{(2j+1)(j-s)!}{2(j+s)!}}\, d^{s/2}P_j^{(s)}(x),\qquad j\ge s.
$$
The superscript denotes ordinary differentiation. Then $T_su_{js}=\sqrt{(j-s)(j+s+1)}\,u_{j,s+1}$, zero at $j=s$. Orthogonality makes $\|Tu\|^2$ diagonal with entries $(j-s)(j+s+1)$. Legendre derivative expansion is complete by Jacobi polynomial orthogonality. Finite sums are a form core, for example by polynomial approximation including first derivatives of the smooth factors of $d^{s/2}$ followed by smooth density. Kerr preserves each $j$ since $B_0,W_0,V_0$ are constant and $V_0$ diagonal. Reflection splits the whole form into even and odd $j$, using the even input profiles and the angular frame signs.

Decompose $u=a+b+c$ into $j\le4$, $5\le j\le28$, $j\ge29$. Then $\|Ta\|\le5\|a\|$, $\|Tb\|\ge\sqrt{24}\|b\|$, $\|Tc\|\ge29\|c\|$. For a threshold $\mu\le0.20$,
$$
 H[c]-\mu\|c\|^2\ge (0.192-3.2/29)\|Tc\|^2>0.08\|Tc\|^2
$$
for $c\ne0$. The Kerr cross terms vanish. The polarized $b,c$ cross term obeys
$$
 |H(b,c)|\le \left[0.00017+0.0055(1/\sqrt{24}+1/29)+
 0.082/(29\sqrt{24})\right]\|Tb\|\|Tc\|.
$$
Thus $2|H(b,c)|\le0.0001\|Tb\|^2+0.07\|Tc\|^2$.

For $a,c$ the hatted form has no coupling. Indeed multiplication by a polynomial of degree 22 between equal spins shifts $j$ by at most 22. Between spins $s,t$ with the factor $d^{|s-t|/2}$ the maximum shift is $22+|s-t|\le24$. After removing the receiving Jacobi weight $d^t$ the degree is at most $j-s+22+2\max(s-t,0)$. The other factors $T_s$ preserve $j$. The gap from 4 to 29 is 25. Thus only the coefficient error contributes. Its polarized estimate gives
$$
 |H(a,c)|\le 5[10^{-11}+2\,10^{-11}(1+1/29)+3\,10^{-9}/29]
 \|a\|\|Tc\|.
$$
Hence $2|H(a,c)|\le 10^{-11}\|a\|^2+0.001\|Tc\|^2$.

### Finite inertia test

Set $u_0=a+b$, $E(u_0)=5\,10^{-11}\|Tu_0\|^2+4\,10^{-9}\|u_0\|^2$. A lower form for the shifted operator on the whole space is
$$
 \widehat H[u_0]-\mu\|u_0\|^2-E(u_0)-0.0001\|Tb\|^2
 +0.009\|Tc\|^2 .
$$
On the finite space the upper form is $\widehat H[u_0]-\mu\|u_0\|^2+E(u_0)$. The negative inertia of the lower finite matrix bounds the full count below $\mu$ from above. Negative trial subspaces of the upper matrix bound it from below. All entries are obtained by direct polynomial integration in the normalized derivative basis. The code uses symmetric elimination with interval pivots strictly of one sign. For each listed eigenvalue the lower form at the left endpoint has the required number of preceding negative pivots in its parity and the upper form at the right endpoint has one more. At $0.20$ the lower forms give just two even and one odd negative pivots. This proves the table and excludes missed low levels at arbitrarily large $j$.

## Reproduction

Run from this directory with NumPy, SciPy, SymPy and python-flint and leave assertions on.

~~~sh
python3 -B derive.py
python3 -B check_form.py
python3 -B certify.py
python3 -B spectrum.py
~~~

[Arb run log](proof.txt) · [Floating-point exponents and residuals](spectrum.csv)

The floating-point check also evaluates the [transverse operator](../../spectrum/transverse.py) independently of the intrinsic curvature formula. The six lowest numerical levels agree to $5\,10^{-14}$ across the seven backgrounds. Only the interval assertions and mathematical arguments above are used for the angular bounds. This work is outside Lean.
