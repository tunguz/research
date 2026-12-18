# Order zero at prescribed slopes for every positive angular level

15 December 2026 · Negative cosmological constant · Computer-assisted proof

Use ordered axes and \(\Lambda=-1,\ c=1\). Write \(K_0=3267/117649\),
\(\beta=k_R/k_L\) for the ratio of positive inward slopes of \(Q\),
\(J=\log\beta\), and measure the sign by \(W=G'''/G\) at the left axis.

**Theorem.** For every
\[
                 7/25\le\beta\le25/7
\]
the complete order-zero count is known at **every** \(K>0\).
This includes every slope ratio occurring on the order-zero affine
resonance curve. At \(J=0\) each \(0<K<K_0\) gives exactly one
profile of each sign. The non-affine count vanishes for \(K\ge K_0\).

For \(0<|J|\le\log(25/7)\), let \(K_*(J)\) be the unique level in
\((K_0/4,K_0)\) with \(r_*(K_*)=|J|\), using the
[upper range](slope_counts/local.md#upper-range). Let \(r_a(K)>0\)
be the positive affine log ratio on the completed circle. The following
table counts **ordered non-affine profiles**.

| Condition | Count | Signs |
|---|---:|---|
| \(K>K_*(J)\) | 0 | |
| \(K=K_*(J)\) | 1 | \(-\operatorname{sgn}J\) |
| \(0<K<K_*(J),\ \lvert J\rvert<r_a(K)\) | 2 | One of each |
| \(0<K<K_*(J),\ \lvert J\rvert=r_a(K)\) | 1 | \(-\operatorname{sgn}J\) |
| \(0<K<K_*(J),\ \lvert J\rvert>r_a(K)\) | 2 | Both \(-\operatorname{sgn}J\) |

Here and below only the order-zero resonances are adjoined on completion.
For every nonzero log ratio in this range the completed fixed-\(J\) locus
is one open arc. Its two ends have \(K\to0\). Its unique maximum of
\(K\) is nondegenerate. Indeed the two points below the maximum form
two graphs in \(K\) by regularity and compactness on positive closed
subintervals. They join at the fold of the upper-range calculation.
A finite affine crossing, if present, lies in exactly one of the graphs.

The other new counts are independent of the explicit ratio bound.

* For all \(K\ge K_0/4\) the [upper range](slope_counts/local.md#upper-range)
  gives the full diagram at every ratio.
* For all \(0<K<K_0\) the [same-sign quadrant](slope_counts/local.md#same-sign-quadrant)
  gives the count with \(WJ>0\). There is one profile when
  \(0<|J|<r_a(K)\) and none when \(|J|\ge r_a(K)\).

Thus any remaining gap is confined to \(K<K_0/4,\ |J|>\log(25/7)\)
and \(WJ<0\). The [limiting result](zero_faces.md) and
[large-ratio theorem](../../SLOPE_ARCS.md) also apply there with
unspecified thresholds. There is no proof here that these regions
overlap.

## Equal slopes

The three panels below certify one assertion in the **positive**
orientation. At every non-affine match in the panel, \(J\) has
nonzero derivative along the fixed-\(K\) circle. This assertion does
not require the local Legendre continuation.

| Panel | Positive levels through | Interval for \(\beta\) | Terminal boxes | Strict derivative tests |
|---|---|---|---:|---:|
| 2 | \(3K_0/4\) | \([4/5,5/4]\) | 1,179,525 | 326,644 |
| 0 | \(K_0/2\) | \([2/5,5/3]\) | 2,796,758 | 1,393,710 |
| 1 | \(K_0/4\) | \([7/25,2/5]\) | 1,303,406 | 530,639 |

Here is the order of the deductions. First use only panel 2 and the
[earlier upper quarter](slope_counts/README.md). At \(J=0\), there
are two regular points at \(3K_0/4\), one per sign. Reversal changes
\((W,J)\) to \((-W,-J)\) as regards signs, so panel 2 applies to both.
There is no equal-slope affine mark at \(0<K<K_0\). By the
[order-zero theorem](../../ORDER_ZERO_CONNECTIVITY.md) the completed
solution surface is regular over this interval. Consequently at
\(J=0\) the two coordinates \((K,J)\) are independent. The implicit
function theorem continues the two solutions and
[compactness](../../COMPACTNESS.md) over closed positive subintervals
prevents extra ones from appearing. This proves the equal-slope claim,
independently of the same-sign quadrant proof that uses it.

## Combining the counts

The [upper range](slope_counts/local.md#upper-range) gives
\(e^{-r_*(K_0/2)}<2/5\) and \(e^{-r_*(K_0/4)}<27/100\).
Since \(r_*\) decreases strictly to zero, \(K_*(J)\) is well-defined.
In particular, all the prescribed ratios in the theorem have two
**completed** points at \(K_0/4\).

For \(J<0,\ W>0\), use panel 0 or 1 according as
\(\beta\ge2/5\) or \(\beta\le2/5\). For \(J>0,\ W<0\), reverse the
axes and use the same panels. For \(WJ>0\) use the same-sign result.
Thus at every non-affine point of the required levels below \(K_0/4\),
the fixed-\(K\) derivative of \(J\) is nonzero. At the affine marks
the [transverse sign theorem](../../AFFINE_SIGN.md) says in local
coordinates \((J,\epsilon)\) with \(\epsilon=W(-1)\) that
\(\operatorname{sgn} K_\epsilon=-\operatorname{sgn} J\). This gives
the same rank assertion there and determines which sign crosses the
mark. As in the equal-slope argument, properness on closed positive
subintervals continues both points down to arbitrary positive \(K\).

The [affine curve](../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
has \(r_a\) strictly decreasing in \(K\), since the tilt equals
\(-\tanh(J/2)\). At fixed nonzero \(J\) there is at most one mark as
\(K\) varies. Moving down through that level, one branch changes from
sign \(-\operatorname{sgn}J\) to sign \(\operatorname{sgn}J\).
The other keeps its sign. Removing the affine point at equality gives
the table, also when the mark is at the joining level \(K_0/4\).

### Why this includes all the affine ratios

On the [limiting A face](zero_faces.md#1-the-limiting-curves), use
\(G=m(1-x)\), \(Q=(1-x^2)(1-3m+mx)\). Its slope ratio is
\((1-2m)/(1-4m)\), strictly increasing in \(m\). The ground-state
form is positive for small \(m\). At \(m=9/43\) put
\(w=1-2x+3x^2-2x^3\). Exact integration gives
\[
 \int_{-1}^1 Q^4(w')^2+(6-28G)Q^3w^2\,dx
       =-\frac{2926287872}{2617998147765}.
\]
By continuity and uniqueness of the limiting order-zero mark, it
occurs before this test point, whose slope ratio is \(25/7\).
Hence \(r_a(K)<r_a(0^+)<\log(25/7)\). Reversal gives the other
bound. The [continued fraction and calculator](zero_ratio.md) sharpen
the limiting larger-to-smaller ratio to \(3.43324926898649\ldots\)
and locate the crossing for rational input data.

## The differential test

Use the [unit left slope and divided flow](zero_divided.md) with
\(W>0\), \(g=G_L,\ p=P_L,\ D=K/(2gp),\ q=D/(p+D),\ w=p+D\).
Then \(K=2gq(1-q)w^2\). Write \(\lambda=D-2(1-g)(p-g)<0\).
At a fixed time \(s\), \(dx/ds=\sqrt Q\), the state is
\[
 G,\quad A=\sqrt Q G_x,\quad r=Q_x/\sqrt Q,\quad
 u=QG_{xx}/\lambda,\quad v=-Q^{3/2}W/\lambda,\quad
 \ell=\log(32\sqrt Q).
\]
Use the two independent directions in the plane \(dK=0\)
\[
 X=(g,0,-w/2)/16,\qquad
 Y=(0,q(1-q),-(1-2q)w/2)/16 .
\]
The code may swap the columns and add a binary multiple of the second
to the first before integration. This leaves them a basis. The second
column is integrated on the same time grid only if needed.

At a return put \(b=-r,\ t=b^{-2},\ C=6G-2,\ H=1-2Ct,\ a=-bA,\)
\(d=b^2\lambda u,\ h=bv/u\). On the [regular cap](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
we have
\[
 HG_t=a,\quad Ha_t=Ca+d,\quad Hd_t=(2C+Gh)d,\quad
 tHh_t=-10-3h+tCh-tGh^2 .
\]
Evaluate the two variations at fixed \(b\) by adding
\(\delta r/(b^2/2-C)\) times the vector field, including
\(\ell_s=r/2\). This section is transverse for \(b\ge 3\).
Only use the derivative test if the initial cut \(T=b^{-2}\le1/25\)
has \(|a|<2,\ |d|<3,\ u<0\).

### Sharper terminal estimates

As in the regular-cap proof, along \(0<t\le T\) one has
\(|a|\le4.5,\ |d|\le6,\ -4\le h\le-3\). Define
\[
 Z=\max(|\delta G|,|\delta a|/8,|\delta d|/20),\qquad
 N=b\,\delta v-h\,\delta u .
\]
At the cut every regular variation obeys
\[
                         |N|\le 3|u|Z.                       \tag{1}
\]
Indeed the proof of the earlier factor 12 gives
\(d^+ Z/dy\le30tZ\) in \(y=-\log t\) whenever
\(|\delta h|\le12 Z\). At \(|\delta h|=3Z\) the logarithmic
growth of \(|\delta h|\) is at least
\[
             \frac52-\frac{43t}{3(1-8t)^2}>30t .
\]
A strict violation persists and forces unbounded growth towards
the regular axis. This proves (1) since \(N=u\,\delta h\).
It also gives \(Z(t)\le e^{30(T-t)} Z(T)\).

A more precise estimate of the log slope variation is essential.
Use \(\tau\in[T,1/25]\) as any upper bound, put
\(H_*=1-8\tau,\ A_*=8/H_*+54\tau/H_*^2\). Then
\[
 \delta J=\delta\ell(T)-j\,\delta G(T)+e,\quad
 \frac{6T}{1+4T}\le j\le\frac{6T}{1-8T},\quad
 |e|\le\frac{6A_*}{900H_*^2}(e^{30\tau}-1-30\tau)Z(T).       \tag{2}
\]
Indeed \(d\log(-Q_x)/dt=C/H\) and the right slope is its
exponential at zero. Varying at fixed \(t\) gives
\[
 \delta J=\delta\ell(T)-\int_0^T 6\delta G(t)/H(t)^2\,dt .
\]
Take \(j=\int_0^T6/H(t)^2\,dt\) and compare with the integrals for
\(C=-2,4\). The derivative of \(G_t=a/H\) varies by at most
\(A_*Z(t)\) in absolute value. Integrating once to bound
\(|\delta G(t)-\delta G(T)|\), and once over \(0<t<T\), gives
(2). The code uses the enclosure \(6T/(1+[-8,4]T)\) for \(j\).

### Intersecting the two constraints

Call the input columns \(x,y\). If
\(\mu=|N(y)|-3|u|Z(y)>0\), no multiple of \(y\) other than zero
is regular. A nonzero regular tangent can thus be normalized as
\(x+ky\). With any binary estimate \(k_0\) and \(c=x+k_0y\),
(1) implies
\[
           |k-k_0|\le(|N(c)|+3|u|Z(c))/\mu.
\]
The routine freeSlope encloses that whole interval, then checks
that (2) excludes zero. In evaluating \(N\), use \(h\in[-4,-3]\).
It is enough that one of the two column orderings succeeds. The
test applies directly to the derivative of any actual curve of
matches. Existence of the fixed-\(K\) tangent is provided by the
order-zero theorem.

## Cover and exclusions

The [axis and energy bounds](../../ORDER_ZERO_CONNECTIVITY.md#1-what-must-be-shown-at-one-end)
give \(0<g<1/2,\ 0<q<2/3,\ 0<w<16\). The [code](zero_strip.cpp)
uses unit squares in \(128g,128q\) up to 64 and 86. On each square
write \(w=z+s_1(g-g_c)+s_2(q-q_c)\), using its center and two
constants of absolute value at most 128. Trial shots suggest them.
The proof only uses the size bound. The displacement is at most one,
so \(z\in[-1,17]\) suffices. The 56 closed tiles are \([-1,0]\),
48 intervals of length \(1/32\), five of length \(1/2\), then
\([4,16]\) and \([16,17]\). Subsequent dyadic bisection keeps both
endpoints. At depth at most 43 even the finest possible input grids
are exact in binary64. Angular rejection uses binary cutoffs strictly
above the levels stated in the table.

The integration uses the [initial series and logarithmic scale](zero_faces.md#5-coverage-arithmetic-and-replay)
with degree 22 on both disks, and the [degree-14 Taylor step and rounding
bounds](zero_interval.md#cover-and-arithmetic). The tilt is included in
the three immutable input columns. The nominal step numerator .42 and
the bisection choices affect efficiency only. Each accepted step must
independently pass the tail bound. Along an actual candidate these
finite enclosures cannot pass the axis, where \(r\) diverges.

The necessary tests are \(0<G<1,\ v>0,\)
\(GP=G(2G(1-G)+rA+\lambda u)-A^2>0\), the
[rising-warp exclusion](zero_peak.md), and the cap bounds
\(u<0,\ -6\le h\le-2\) from \(b\ge3\), tightened to
\([-4,-3]\) from \(b\ge4\). Three more rejections bound the slope
without a tangent calculation. Along a final decreasing segment of
\(Q\), integrate \(d(Q_x^2)/dQ=12G-4\) to obtain
\[
        \beta^2=Q\,(b^2+4-12\bar G),
\]
where \(\bar G\) is the average in \(Q\) over the remaining segment.
Use \(0<\bar G<1\) for \(b\ge3\). For \(b\ge4\) with
\(|a|<2,\ |d|<3\) use \(|\bar G-G|\le9T\) from the cap bounds.
Finally if \(b>0,\ A>0,\ \lambda u>0,\ G>1/3\), then
\(G_{xxx}=GW>0\) forces \(G\) to keep increasing. Thus \(Q_{xx}>0\)
and \(Q_x\) stays negative because its terminal value is negative.
Use \(\bar G\ge G\) in this case. Here \(Q=e^{2\ell}/1024\), evaluated
by the [bounded exponential](zero_faces.md#5-coverage-arithmetic-and-replay).

## Replay

At the project root with Python, SymPy and Clang run

~~~sh
python3 -B research/detached/verify_zero_strip.py --jobs 10
~~~

The [driver](verify_zero_strip.py) checks exact constants, the
rational cubic integral, the parameter tilings and all interval
subdivisions against the [record](zero_strip_replay.txt).
Use `--records-only` to skip the trajectory integrations or
`--panel 2` for the independent comparable-slope calculation.
Each panel covers 5,504 squares and 308,224 initial boxes.
The terminal counts measure the amount of interval subdivision.
Individual boxes need not contain any profiles.

[Lean and Nanoda](../../lean/ZERO_SLOPE.md) check (1), (2) and the
column argument for the given differential equations and cap data.
Verifying the actual interval inputs and the global counting argument
remains outside that replay.
