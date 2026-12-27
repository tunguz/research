# The last 21 returns and the earlier boundary histories

[Transfer checker](window_exterior.py) · [Record](window_exterior.json) ·
[Unit source checker](window_source.py) · [Unit source record](window_source.json) ·
[Tests](../../../tests/test_reduced_window_exterior.py)

The input is an actual solution on the fixed generator, with the signs,
normalization and weighted norm of the [two-sided comparison](threshold_proof.md).
Let \(t_j=\eta p\mu^j\), \(W_j=(-1)^jw(jT,\cdot)\) in the current radius unit,
\(u=|t_{n-1}|\), \(U_+=.0003322,\ U_-=.0003624\).
Here \(n\ge44\) is the first \(j\) with \(|t_j|\ge U_\pm\). Write
\(f,V\) for the exact base and growing mode, \(P,D,Q_2\) for the rational
templates in physical coordinates and \(G(t)=P+tD+t^2Q_2\). Set
\[
 E_j=|t_j|^{-2}\|W_j-f-t_j V-t_j^2Q_2\|_{q_w}.
\]
We require the [small-amplitude comparison](window_core.md) through
\(j=n-21\) with
\[
 E_{n-21}\le1.3\,10^{11},\qquad
 \|W_j-f\|_{q_w}\le10^{-20}\quad(0\le j\le n-21).
\]
These are the **only** early trajectory bounds used below. The allowed
\(u\) interval in that comparison contains both closed ranges
\([U_\pm/\mu,U_\pm]\) since
\(.000003303125<U_+/\mu_+\) and \(U_- = .0003624\).
The output covers the 47 positive launches, the 14 negative launches,
every preceding negative boundary strip and the positive boundary through
\(s=(n-4)T\). The separate [exterior estimates](window_mass.md) address
the remaining travel and mass bounds. Neither a qualitative onset nor
the older \(n\ge96\) condition enters the recurrence.

## 1. A source estimate for the early trajectory

This estimate is independent of the preceding hypotheses. It is used
*to obtain* the small-amplitude input. Use the \(Z=\log L,M\)
[incoming-ray system](signed_transfer.md) and the exact RT neighborhood
of log-density and momentum radius \(10^{-4}\) from the
[constrained range check](shape_kernel.md). On the whole return
\(0\le\tau\le.516\), suppose the two errors start at zero, have no
jumps, and each additional right-hand side has absolute value at most
\(a\). Then inside that domain
\[
  |\delta Z|\le162a,\qquad |\delta M|\le198a .
\]
The same assertion applies to differential inequalities dominated by
the checked nonnegative Jacobians, with the \(M\) damping on the left.
A simultaneous homogeneous input can be added by subadditivity. A
nonlinear application must still close the domain by first contact.

The new computation starts from zero on 4,096 origins, with source
one in **both** equations throughout. It reconstructs the
[Jacobian matrices](jacobian_kernel.md) for 1,032 time strips and
1,024 spatial cells, authenticating both the input stream and the
matrix stream against the weight comparison. In the order of the
[constrained reconstruction](shape_kernel.md), \(L>.21\) and strict
absolute upper bounds on the full boxes are

| \(L\) | \(N\) | \(g\) | \(R\) | \(J\) | \(A_0(W)/K\) | \(W/L\) | \(g-Rd\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.01 | 13 | 7 | 1.01 | 170 | 23 | 30 | 5 |

Here \(W=M/L\) is the ray quantity, distinct from the section \(W_j\).
The cap 13 applies to \(N=a_{\rm ray}\psi_r\) in label units, while
the smaller physical normalized \(n\) used below is in radius units.

At each step \(h=1/2000\) the floating iteration proposes a tube \(B\),
a rate \(g_0\) and an endpoint. The [integer checks](transport_kernel.cpp)
verify \(g_0\ge{\cal J}B+\mathbf1\) entry by entry in the output,
paying for all 4,328,521,728 matrix products. For an origin \(b\)
let \(r_b\) be the componentwise maximum rate over incident cells.
Every incident tube must strictly exceed its origin's preceding value
plus \(h r_b\). The endpoints dominate
\[
  z_b+h r_{b,Z},\qquad
  e^{-h}m_b+(1-e^{-h})r_{b,M}.
\]
The next step receives exactly these computed upper endpoints. The
reported peaks cover **all** tubes, including times before the final
slab. Multiplication by \(a\) proves the assertion for \(a>0\),
and the zero case follows by comparison with every positive \(a\).

## 2. A quantitative recurrence

Use the [positive](family_proof.md) and [negative](negative_family.md)
reset calculations with their actual signed time windows. For
\(b=6\,10^{-6}\) the tested hypotheses at a step are
\[
 K\ge1,\qquad K|t|\le b,\qquad E_j\le .02K.
\]
Write \(F,A_h\) for the forced and homogeneous response arrays of the
129-slab comparison. The displacement from the degree-four surrogate
with exact base and linear terms is bounded by
\(t^2(F+.02K A_h)\le Kt^2(F+.02 A_h)\).
The same terminal **domains** therefore work for every such \(K\).

* \(Kt^2\le b^2\) pays for the widths of the log-density and momentum
  intervals, including every intermediate state of the straight
  segment. The whole-slab guard is below \(10^{-4}\), since the forced
  and homogeneous running peaks are below .000208 and 38 and the
  [displacement check](mass_tubes.json) uses the larger constant 100.
* The clock displacement divided by \(|t|\) uses \(K|t|\le b\).
  Hence the existing enclosures of the true crossing
  \(\tau_*+\lambda t\) hold. The two first-order cancellations of the
  signed physical row apply to every allowed \(\lambda\), including
  the one for this particular solution.

In each radial cell let \(c\) be the bound on the absolute nominal
second-order quotient in the physical weight and \(r\) the corresponding
bound on the differential applied to \(F+.02A_h\).
The nominal cost \(c\) has already been divided by \(t^2\).
Its only dependence on the response is through the allowed crossing
window. Consequently the new cost in that cell is at most
\[
 c+Kr=(c+r)+(K-1)r\le G_0+(K-1)R_0 .
\]
Here \(G_0\) bounds the maximum of the **cellwise sum** \(c+r\) and
\(R_0\) bounds the maximum of \(r\). The checker can rebuild both
sets of 32,768 cells. This use of the sum preserves the correlation
between large nominal and large response cells.

| Sign | \(G_0\) | \(R_0\) |
|---|---:|---:|
| Positive | 92.166545012012 | 29.862340371691 |
| Negative | 92.226299215342 | 29.862182932510 |

Starting with the stated bound at \(n-21\), take \(j=n-i\) for
\(i=21,\ldots,2\). For the current upper bound \(e_i\) on \(E_j\)
set
\[
 K_i=\max(1,e_i/.02),\quad r_i=U_\pm/\mu_-^{i-1},\qquad
 e_{i-1}=\left\lceil\frac{G_0+(K_i-1)R_0}{\mu_-^2}\right\rceil_{10^{-20}} .
\]
The ceiling rounds up to the stated lattice. The code checks
\(K_i r_i<b\) and \(K_i r_i^2\le b^2\) at every step, including
the first step where \(K_i\) is large. The largest \(K_i r_i\) is
below \(3.619\,10^{-6}\). The denominator uses
\(|t_{j+1}|^2=\mu^2|t_j|^2\). Regularity and compatibility of these
successive sections follow from the bounded ray tube, the positive
clock derivative and relabeling by the current radius on each section.

| Bound | Positive | Negative |
|---|---:|---:|
| \(E_{n-6}\) | .05805 | .05805 |
| \(E_{n-5}\) | .014851 | .014858 |
| \(E_{n-i}\) for \(1\le i\le4\) | .009189 | .009195 |

Thus the required .015 holds at the first four-step seed \(n-5\).
The checker inserts it at \(n-1-k\) for each selected depth \(k\)
in the rational [predecessor recurrence](family_proof.md#3-from-the-small-packets-to-the-finite-wave).
This comparison includes the detuning of the polynomial label from
the exact label. It is a second bound on the same true solution by
uniqueness, so taking it in place of a weaker reset estimate introduces
no change of trajectory. On the positive side 46 groups use depth four
and one uses depth three, including the charged subgroup corrections.
The negative groups all use depth four. The largest fractions of
the prefix budgets, including \(41\,10^{-14}\) extra, are below
.900294 and .974597 respectively.

## 3. The repeated negative prior

For every turn \(j<n\) we need the input error from \(G(t_j)\).
Write \(B=41(2\,10^{-39})\), \(\epsilon=2.62\,10^{-17}\). The
[template bounds](graph_residual.json) give
\(\|D\|_{q_w}<3.083\), \(\|Q_2\|_{q_w}<.192\), and
\(\|V-D\|_{q_w}\le105\epsilon\) by the growing-mode comparison.
For \(j\le n-21\) use \(10^{-20}+B+r_{21}(3.083+.192r_{21})\).
For \(j=n-i\), \(21\ge i\ge2\), use
\(B+105\epsilon r_i+e_i r_i^2\). Together these give less than
\(1.21\,10^{-13}\) through \(n-2\).

At \(n-1\) a direct application of \(e_1 r_1^2\) would exceed the
cut allowance. The four-step predecessor from \(n-5\), evaluated at
\(U_-\), gives less than \(1.856\,10^{-12}\) there. All prices fit
the common \(10^{-11}\) input and every label is in \([-U_-,0]\).
The sum of the running caps of the constant and scaled channels,
plus \(10^{-11}\) times the homogeneous channel, is below
\(4.233\,10^{-10}<2^{-23}\). Thus the same 516 narrow edge boxes in
the [negative transfer](negative_family.md) hold at each such turn,
through its true clock. Undoing the half-period reflection changes
the signs of both scalar traces together. The
[negative exterior](negative_exterior.md) uses absolute bounds.
This checks the validity of repeating the prior packet an arbitrary
finite number of times. At each return the initial error is already
priced from the actual trajectory, so no sum of prior costs is used.

## 4. The positive edge through the earlier cut

To reach \((n-4)T\), the last input is \(j=n-5\). Its norm and those
of all earlier inputs relative to \(f\) are bounded by
\[
 P_*=\max\big\{10^{-20},\,
  \max_{5\le i\le21}r_i(\|D\|_{q_w}+105\epsilon+
                     (\|Q_2\|_{q_w}+e_i)r_i)\big\}
 <1.018\,10^{-11}.
\]
Using the homogeneous comparison on the two exact solutions gives
\(|\Delta Z|,|\Delta M|,|\Delta S|\le e=38P_*<3.87\,10^{-10}\).
There is no polynomial jump or residual in this difference.
The RT clock reaches \(T\) before \(\tau=.513141\). The whole-strip
bound \(S_*<2\) in the reset calculation and \(b_X\le1.6\) give
\(L_*\ge e^{-1.6S_*}\ge e^{-3.2}\). Since \(E_*\le1\) and
\(\bar g_*\ge1\), the RT clock derivative
\(L_*(0)\bar g_*(1)/E_*\) exceeds \(e^{-3.2}\) up to .516.
The remaining clock margin exceeds \(e\). The true clock therefore
passes \(T\) even on the earliest homogeneous comparisons.

Use the [matched-radius comparison](family_proof.md#4-matched-radius-throughout-the-earlier-history)
at equal ray time, then at equal radius clock. The multiplier
\(E/L^2\) relative to RT costs at most \(\exp(3e)\), including
both inverse density factors. The bound on \(2X(1-X)|w_X|\)
pays for the change in normalized radius along a log-linear density
segment, and that on \(|w_s|\) pays for the remaining clock shift.
The resulting bounds are
\[
 d_w=e\big(\exp(.516+2.2(T+e)+3e)+134+168\big)+13(\exp(3e)-1),
 \qquad d_k=1.65\big(\exp((3.84+d_w/4)d_w)-1\big).
\]
Indeed \(|\Delta n|\le d_w/2\) by averaging, and comparing the
integrals for the reciprocal normalized lapse at the generator
gives the indicated exponential in \(d_k\). The [record](window_exterior.json)
checks the following values by interval arithmetic.

| Error | Upper bound | Required by the \(C=3000\) comparison |
|---|---:|---:|
| \(\lvert\Delta Q\rvert\) | \(1.606\,10^{-7}\) | \(1.7\,10^{-7}\) |
| \(\lvert\Delta q\rvert\) | \(8.029\,10^{-8}\) | \(8.5\,10^{-8}\) |
| \(\lvert\Delta k\rvert\) | \(1.018\,10^{-6}\) | \(1.1\,10^{-6}\) |

## Replay

Run from the repository root. The unit source replay uses the
authenticated weight field capture or regenerates it from the original
return proposals if absent. It compiles the existing native Jacobian
and integer guards in temporary directories. The transfer command
rebuilds the reset costs and rechecks the signed joins against the
pinned downstream material. The older joins are used only for their
identified inputs and finite implications.

~~~sh
.venv/bin/python -B output/verification/reduced/window_source.py
.venv/bin/python -B output/verification/reduced/window_exterior.py --replay
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_window_exterior.py
~~~
