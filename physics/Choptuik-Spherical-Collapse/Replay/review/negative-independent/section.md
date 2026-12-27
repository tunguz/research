# Independent weighted responses at the last two kinds of physical section

[Program](section.py) · [Controls](section_tests.py) · [Physical row and its derivation](../../paper/stage4_transfer/terminal.tex) · [Secant argument](../../paper/stage4_transfer/handoff.tex)

The response calculation uses the terminal *proposals*, the new terminal error arrays, the section profile data and the polygonal weight. Separate checks below derive both nominal clock residuals from the polynomials and the RT period interval. The [wave calculation](nominal.md) uses those same proposed times. The moving-section calculation here handles amplification and the effects of the full incoming errors.

## Running the calculation

Use Python with python-flint. The reviewed run used 160-bit ball precision and 16,384 closed angular cells. From the repository root with fresh sweeps already written, run

~~~sh
s=review/negative-independent
t=tmp/negative-independent
.venv/bin/python -B "$s/section.py" tmp "$t/sweeps" > "$t/section.json"
.venv/bin/python -B "$s/pred_clock.py" tmp
.venv/bin/python -B -S "$s/section_clock.py" tmp
.venv/bin/python -B -S "$s/target_weights.py"
.venv/bin/python -B "$s/section_tests.py" -v
~~~

The predecessor and negative signed cut use elapsed label time windows $[.513137,.5131432]$ and $[.51313,.51344]$. Both are inside the last slab $[.512,.516]$. The two clock checks also verify the ranges of both proposed times, separately from the residuals.

The whole-slab responses from the sweep must bound every intermediate time, including a displaced crossing time. In each column the first pair is the maximum, followed by the 1024 closed radial cell bounds on log density and momentum. For the predecessor forced response divide by $(3.63\cdot10^{-6})^2+2\cdot10^{-25}$, as this was the common multiplier charged before the sweep. The resulting response is per unit of $t^2+2\cdot10^{-25}$, by positive homogeneity of the forced comparison. The input column is per unit weighted input discrepancy. The signed cut has three columns with multipliers $1,\theta,h$ for $\theta=|t|/.0003624$ and input discrepancy $h$.

## Polynomial fields on the whole window

For the predecessor use normalized amplitude $\alpha=t/(3.63\cdot10^{-6})$ with the five physical nodes $t=i\,2^{-27}$. The cut uses $\alpha=2\theta-1$ with the nine nodes $\theta=i/8$. In both cases $-1\le\alpha\le1$. For a window $[a,b]$ take the centered coordinate $u$ so that
$$
 500\tau-257=250(a+b)-257+250(b-a)u,\qquad |u|\le1 .
$$
The program uses exact rational Vandermonde inversion and binomial substitution, performing the resulting matrix products with ball enclosures. It retains every amplitude and time power. The two proposal fields $L,M$ have Chebyshev coordinate $\xi=2y-1$. The predecessor and cut coefficients have scales $2^{-164}$ and $2^{-104}$ respectively. Recompute $Y(y)=\int_0^y L$, $E=Y(1)$, the derivatives $L_\tau,M_\tau,Y_\tau,E_\tau$ and the target derivative $G'$. In particular $Y$ is integrated directly from $L$. For $j\ge2$ an antiderivative of $T_j(2y-1)$ is
$$
 \frac{T_{j+1}(2y-1)}{4(j+1)}
 -\frac{T_{j-1}(2y-1)}{4(j-1)} .
$$
The low modes use $T_1/2$ and $T_2/8$. Adjust the constant term to vanish at zero.

The predecessor target is $P+mtD+(mt)^2Q_2$ with $m=100.15346556405219474910905$. The ray wave gives $P$ and the refined mode and quadratic profile give $D,Q_2$ after applying $2+y\partial_y$. For the negative cut interpolate the signed target templates in the nine raw cut files, in order $-453000000 i$ for labels $i=0,\ldots,8$. Their wave coefficients are in units of $2^{-104}$. The derivative recurrence follows from $dT_j(\xi)/dy=2j U_{j-1}(\xi)$. Multiplication by $y$ uses $yT_j=T_j/2+(T_{j+1}+T_{|j-1|})/4$.

Partition $y=(1-\cos\phi)/2$ into $n$ equal intervals of $\phi\in[0,\pi]$. For each coefficient of $\alpha^p u^q$ through total degree two, use a complex ball DFT of length $2n$, with real input $(-1)^j c_j$ padded by zeros. Its real parts enclose $\sum_j c_j T_j(-\cos\phi)$ at the endpoints. Interpolation between endpoints costs at most
$$
 \frac{\pi^2}{8n^2}\sum_j j^2 |c_j|
$$
by the second derivative in angle. Keep the signed constant hull. For all other low-order terms add the larger endpoint magnitude and the chord error. Add the absolute coefficient sums for higher total degrees. These bounds include the entire amplitude and time box. At $y=1$ take signed sums in radius first, then bound each nonconstant amplitude/time term by its absolute value.

## Target weight bounds with integer arithmetic

The separate [target check](target_weights.py) starts with the [mode](../../plan/centre_cone/results/bondi_stage4_refined_mode.json) and [quadratic profile](../../plan/centre_cone/results/bondi_stage4_quadratic_profile.json) in units of $2^{-160}$ and $2^{-54}$. Convert the radial Chebyshev series by $T_0=1$, $T_1=2y-1$, $T_{j+1}=(4y-2)T_j-T_{j-1}$. Multiplying each resulting coefficient of $y^j$ by $j+2$ gives the restored wave profile $F$, either $D$ or $Q_2$.

For $F=\sum_{j=0}^d a_jy^j$ compute the degree-$d$ Bernstein controls
$$
 b_i=\sum_{j=0}^i a_j\binom{i}{j}/\binom{d}{j}.
$$
The identity follows by expanding $y^j(y+(1-y))^{d-j}$. A common denominator from the least common multiple of the binomial coefficients clears all divisions. Seven de Casteljau bisections give the controls $b_{ki}$ on each interval $[k/128,(k+1)/128]$. At each bisection the checker adds adjacent numerators, moving their factors of two into a common denominator at the end. On this interval the [weight](../escape-independent/weight.json) has positive degree-$d$ controls
$$
 w_{ki}=\frac{(d-i)w_k+i w_{k+1}}{10000d}
$$
in terms of the stored knot integers $w_k$. The nonnegative Bernstein basis gives $|F|/w\le\max_i |b_{ki}|/w_{ki}$ pointwise. Rounding all ratios upwards in units of $10^{-24}$ and maximizing over $k$ gives
$$
 \|D\|_w\le3.082003307408074842754150<3.0824,\qquad
 \|Q_2\|_w\le.190931644064172811607370<.192.
$$

## The common clock period

Both clock checks use the [raw RT endpoint reduction](early.md). For clarity write $G_{\rm RT}=\nu-B_-(\tau,1)$ for the edge clock speed, distinct from the target profile. It is $2\pi$ periodic by the even temporal indices. Its period integral gives $T=2\pi\widehat G_{\rm RT}(0)$. The [endpoint parser](early.py) supplies the exact zeroth coefficient of the proposed speed. The [joint Stage 1 bound](../rt-independent/geometry/README.md) controls the sum of the scalar error and the weighted field errors by $2^{-277}$. Taking the mean at $x=1$ costs at most the field norm, so one allowance of $2^{-277}$ covers this entire coefficient before multiplication by $2\pi$.

Use $\pi=16\arctan(1/5)-4\arctan(1/239)$ with the alternating lower and upper bounds from 80 and 81 terms, respectively. Indeed, doubling twice gives $\tan(4\arctan(1/5))=120/119$. Subtracting $\arctan(1/239)$ yields tangent one, with angle strictly between zero and $\pi/2$. The resulting period bounds use only rational arithmetic.

## The signed-cut clock from exact integer polynomials

The separate [clock verifier](section_clock.py) needs only the nine negative time templates, the corresponding nine last-slab density proposals and the raw RT table. It uses standard-library rational arithmetic throughout. Write $A(\alpha)$ for the degree-eight interpolant of the 88-bit time proposals. Construct it with the cardinal products $\prod_{j\ne i}(4\alpha+4-j)/(i-j)$. Use the same products to interpolate each time coefficient of the integrated proposed density. The radial integration is particularly simple. For $j$ odd the integral of $T_j(2y-1)$ on the unit interval vanishes. For even $j$ it is $1/(1-j^2)$ by the elementary angular integral. Substitute $500 A(\alpha)-257$ into the time polynomial by exact Horner evaluation. The result $E(\alpha)$ has degree at most $8+16\cdot8=136$. Direct coefficient sums give

$$
 .51313999 < A(\alpha) < .51342871,\qquad
 E(\alpha)\ge e_*:=E_0-\sum_{j\ge1}|E_j|>.298.
$$

Set $C=A-\log E-T$ for the fixed true period $T$. Instead of approximating this whole logarithm, form the **signed** numerator polynomial $P=A'E-E'$. For $|\alpha|\le1$, the fundamental theorem of calculus gives

$$
 |C(\alpha)|\le |A_0-\log E_0-T|
    +\frac1{e_*}\sum_{j=0}^{143}\frac{|P_j|}{j+1}.
$$

Only $\log E_0$ needs a transcendental enclosure. Enclose $4E_0$ between consecutive multiples of $2^{-160}$ and use $\log E_0=\log(4E_0)-2\log 2$. For each endpoint and for $x=2$, let $z=(x-1)/(x+1)$ and sum $2z^j/j$ for odd $1\le j\le119$. Integration of the geometric expansion bounds the positive remainder by $2z^{121}/(121(1-z^2))$. The output rounds each resulting upper bound upwards in multiples of $10^{-42}$. The center term is below $1.424404\cdot10^{-20}$, the variation below $4.815\cdot10^{-24}$, and the total is at most $1.4248845052136155597272\cdot10^{-20}<1.43\cdot10^{-20}$. This calculation uses the same prescribed crossing polynomial as the nominal wave bound.

## An explicit predecessor polynomial and all its clock coefficients

The [predecessor clock checker](pred_clock.py) takes [ten integers](pred_clock.json) $n_j$ as a witness. Use
$$
 A(t)=2^{-448}\sum_{j=0}^9 n_jt^j,\qquad R=3.63\cdot10^{-6},\quad d=.00075 .
$$
Here $t$ is the physical amplitude. This new choice is independent of all earlier time proposals. The mode `verify(raw, generate_witness='fresh')` reconstructs a candidate in memory. The optional flag `--generate` also replaces the saved integer list. Newton steps for $E(t,A)-\exp(A-T)=0$ in truncated series with the period midpoint provide a guess. Acceptance depends solely on the verification below. The verifier returns the ten exact rational coefficients for the nominal wave check.

Use the same exact integration as for the signed cut, with the five last-slab densities and cardinal factors $\prod_{h\ne i}(2^{27}t-h)/(i-h)$ on the indices $-2,\ldots,2$. The radial coefficients are integers in units of $2^{-164}$. Substitute $500A-257$ in all 24 rows by Horner evaluation in 640-bit ball polynomials. This gives $E=E(t,A(t))$ through its full degree at most $4+23\cdot9=211$. Direct bounds by the sum of the absolute nonconstant coefficients times the corresponding powers of $R$ show
$$
 .51313725<A(t)<.51314303,\qquad E(t)>.298\qquad (|t|\le R).
$$

For $C=A-\log E-T$, obtain $c_0$ from the real logarithm at $E_0$ and the common period interval above. Form $P=A'E-E'$, and compare powers in $EC'=P$ to obtain
$$
 u_i=\left(P_i-\sum_{k=1}^i E_k u_{i-k}\right)/E_0,\qquad
 c_{i+1}=u_i/(i+1),\qquad 0\le i\le8.
$$
Each $|c_j|$ passes the strict cap $10^{-66}$, with computed upper bounds below $2.588\cdot10^{-83}$ for $j=0$ and at most $10^{-90}$ for $1\le j\le9$.

In the absolute coefficient norm at radius $d$ put $q=\sum_{j\ge1}|E_j|d^j/E_0$. The checker finds $q<1$ and $-\log(1-q)<.000599<.0012$. Indeed, the positive majorant $\sum_{h\ge1}q^h/h$ bounds the norm of $\log(E/E_0)$ by submultiplicativity. Since $A$ has degree nine, only this logarithm contributes to degrees ten and above. The tail costs at most $.0012 (|t|/d)^{10}$, so the clock price $2\cdot10^{-66}+.0012 (|t|/d)^{10}/(1-|t|/d)$ is valid throughout the predecessor range.

## Variation of the restored wave

In nominal fields compute
$$
 X=Y/E,\quad w=EM/L^2,\quad S_\tau=1-E_\tau/E,\qquad
 X_\tau=(Y_\tau-XE_\tau)/E,\qquad
 w_\tau=(E_\tau M+EM_\tau)/L^2-2wL_\tau/L .
$$
For fixed amplitude and $y$, strict positivity of $S_\tau$ places the secant of $w+G(X)$ against $S$ between the extrema of
$f=(w_\tau+G'(X)X_\tau)/S_\tau$ on the window. The same bound holds by continuity for equal times. Subtract the secant times $S-T$ from the proposal wave mismatch. Its nominal values at the two times agree, so the clock error at the proposed time costs at most the weighted absolute secant times the nominal clock residual.

For variations $(u_1,v_1)$ in $(\log L,M)$ write $I_-=\int_0^y Lu_1$ and $I_+=\int_y^1 Lu_1$. Differentiating gives $\delta E=I_-+I_+$ and $E\delta X=(1-X)I_- -XI_+$. Holding the secant fixed and denoting it by $f_0$, the derivative of the corrected mismatch is
$$
 \frac E{L^2}v_1-2wu_1+
 \frac{w+f_0+(1-X)G'}E I_-+
 \frac{w+f_0-XG'}E I_+ .
$$
Only after forming each signed coefficient do we take its magnitude. The state segment to the true crossing stays within $10^{-9}$ in both variables by the terminal guard. Thus $L,E$ may be multiplied independently by factors in $\exp([-10^{-9},10^{-9}])$ and $M$ enlarged additively by that radius. Positivity of $L$ allows the same multiplicative allowance on $Y$, hence two factors on $X$. The nominal values are recomputed on the whole window and the enlarged ranges are used for the derivative on the segment.

For each angular cell enclose the incident uniform source cells using outward dyadics in units of $2^{-48}$. Use both incident cells at equality. Maximize each component of the column on the incident cells. Multiply the first component by the enlarged density bound and the upper radial length to bound each contribution to $I_\pm$. Prefix and suffix sums both include the whole angular cell under consideration. The analogous outward enclosure for the image $X$ is intersected with $[0,1]$ since $0\le Y\le E$ for every state on the segment. Take the union of the derivative ranges on all overlapping target cells, also including contacts at endpoints. Divide the resulting row and clock gain bounds by the minimum weight over the whole image, found exactly at the two dyadic ends and all intervening knots. This uses the same polygon for every label on the segment. No differentiation of the error in the labels or in time is used.

The printed gains are rounded upward and the density, endpoint and clock speed floors downward in multiples of $10^{-40}$. The arithmetic assumptions here are the ball enclosures of Arb and Acb in python-flint, including DFT, and exact rational operations. The independent tests exercise the derivative and integral, profile normalization at the axis, five-node extrapolation, angular enclosure on an explicit polynomial, an interior weight minimum, malformed responses and outward decimal rounding.
