# Wider upper transition diagrams at orders 8, 10 and 12

Use ordered axes at normalized negative \(\Lambda\) and the notation of
[the finite phase proof](ODD_EXTEND.md). For \(n=8,10,12\) put
\[
 l=n+3,\quad\lambda=l(l+1),\quad b=10/(3\lambda-8),\quad
 m=(1-b)/3,\quad\alpha=2(1-m),\quad\beta=2(1-2m),\quad
 K_n=m^3\alpha^2\beta,\quad L_n=K_n\exp(-10^{-5}b^2).
\]

**Theorem.** At each of the three orders the entire completed surface
over \(K\ge L_n\) is a closed disk. The homogeneous maximum at \(K_n\)
is its only angular critical point. Below \(K_n\) down to \(L_n\) the
completed fiber is a circle and the non-affine fiber has one open
arc of each sign, both reaching Kerr. At and above \(K_n\) there is
no non-affine profile of this order. The
[exact signed counts at prescribed slope ratio](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
hold throughout the same interval.

This extends the logarithmic widths of the
[common even-order intervals](DETACH_FINITE.md) by a factor
\(10^{39}b^2(\lambda l)^2>10^{42}\). In fact **no lower order**
can occur at \(K\ge L_n\), even with resonances included. In
particular \(M_{n-1}<L_n\) by [attainment](BRANCH_TOPOLOGY.md).
The theorem leaves open the diagrams below \(L_n\).

## 1. Controlling every possible competitor

Fix a profile with a mode of order **at most** \(n\) and \(K\ge L_n\), allowing affine
resonances. Put \(r=10^{-5},\ e=G/m-1,\ T=\langle e\rangle_x,\)
\(\sigma^2=T/b+r\). We will show \(\sigma<.006\). The proof
adapts [the order-nine confinement argument](NINE_BOUND.md).
Here \(l\) is odd, so both the resonant term in the length test
and the resonant term in the final diagonal vanish by parity.

In [the medium phase argument](MEDIUM_PHASE.md) use this new row.

| \(n\) | \(k\) | \(\rho\) | \(g_{\max}\) | \(g_0\) | \(g_-\) | \(g_c\) | \(r_{\max}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | .0437877 | .999178 | .3429 | .342 | .3237 | .347 | .05272 |

| \(A\) | \(\Omega\) | high shift | weight scale | last weight | \(C\) | lower bound for \(H/b\) |
|---:|---:|---:|---:|---:|---:|---:|
| .575 | 1.848 | .18 | 1.2 | 30 | 6.09 | .752 |

The [band verifier](verify_medium_phase.py) checks this for all
orders from 8 whenever \(K\ge.0437877\), including the bounds for a mode of lower index, since
the length bound is increasing in the index. The cutoff applies
since \(K_n(1-rb^2)>.0437877\). It gives \(h=H/b>.752\) and
\(G^2P<.05272\), hence \(\exp u=G^2P/(m^3\alpha)<1.142\).

In [the mean and flux estimates](NINE_BOUND.md#1-a-new-length-row-and-the-mean-estimates)
use \(2.3<c_b<2.5\) for \(c_b=(4b+5)/((2+b)(1+2b))\).
Then \(T/b\ge-r/(3c_b)\) and
\(.85r<\sigma^2<1.014^2,\ |T|\le b\sigma^2\).
The same estimates (2) there apply replacing \(1.6\) by \(1.61\),
since \(2.5/(1-b)<1.61^2\) and
\(\langle1/(1+e)\rangle_x<1.001\). For the mean-square estimate
use \(a=1.142,\ c=1.10\), which obey
\(c^2>a,\ c(c^2-a)^2>3a^2(a-c)(c-1)^2,\ 4c^2>3a^2\).
Thus \(\langle e^2\rangle_x\le e_2b^2\sigma^2\) with \(e_2=2.75\).
Use \(N_0=5.07>3.75\alpha\) in (3) there. Equation (4) holds
with \(7.8+6\sigma\) in place of \(7.6+6\sigma\), by
\(\sqrt{12.5}+10 b\cdot1.014<3.9\).

For \(\sigma\le z\) use
\[
 x_*=\sqrt{10(1/12+1.61bz/4)},\qquad q=(1-b)(z+x_*).
\]
The [twice-integrated length inequality](NINE_BOUND.md) gives
\[
 \delta=1-h\ \ge(1-b)(d_p\sigma^2-r),\qquad
 d_p=1-2.5b-\frac{(1+E_h)N_0+
 \sqrt{2.5}(q E_2+2\sqrt{e_2/3}\,E_1)}{\lambda}.
\]
Use the same sums and tails for \(E_h,E_1,E_2\) through 1024.
The exact checks give \(E_h<2(4/\pi-1)\).
At \(z=1.014\), \(d_p>.73\), and the resulting lower bound at
\(\sigma=.60\) exceeds \(1-.752\). Thus \(\sigma<.60\).

## 2. Preserving the length dependence of the fourth moments

Use closed slabs \(y\le\sigma\le z\) covering \([.006,.60]\) with
the integer hundredths as interior boundaries and the additional
thousandths from .571 through .579. Recompute \(d_p\) on each slab.
Here \(T>0\) and
\[
 d_-=(1-b)(d_p y-r/y)>0,\qquad
 \delta/\sigma\ge d_-,\qquad h\le h_+=1-d_-y .
\]
Start with \(h_-=\max(.752,L)\), \(L=1-qz>0\), and exclude
if \(h_+<h_-\). In the [four passes of the trial-space test](ODD_EXTEND.md#length-and-trial-spaces)
use \(d_c=0,\ t_-=L/h_+,\ G=E_n(1/h_+-1)\). Thus
\(E-E_n\ge G>0\) for \(E=E_n/h,\ E_n=\lambda-8/3\). All
coefficients of the trial matrix obey the bound \(M\sigma\) there,
where \(M=(35/6)k_2\sqrt{a_2/(Lh_-)}\) before outward rounding.
Use \(e_2\) in \(a_2\) and \(k_2<1.45\) from the exact Jacobi norms.

Retain the actual \(h\) instead of its lower bound just in the
[fourth-moment test](FINITE_EVEN.md#4-a-spectral-test-with-fourth-moments).
In that comparison the potential has norm at most
\[
 (Mz/k_2)\sqrt{h_-/h}.
\]
In each of the four factors absorb \(1/\sqrt h\) into a reciprocal
gap, using
\[
 \frac1{\sqrt h(E-E_i)}=\frac{\sqrt h}{E_n-E_i h}
        \le \frac1{\sqrt{h_+}(G+E_n-E_i)},\qquad i\le n.
\]
The denominators are positive and \(E_i>0\). The test thus gains
the factor \((h_-/h_+)^2\) over using \(M\) separately. Each pass
may exclude the slab by this improved fourth-moment bound. The
remaining gap and shift tests are unchanged.

Where the last diagonal is needed, the improved \(h_-\) is at
least .8, giving \(2/h\le2.5\) in the Legendre inverses. Use
[the weighted Gram bound](NINE_BOUND.md) and the same final
coefficient \(\mathcal A\), now with \(d_0=d_p\), \(1.61\) in
the two absolute means and \(7.8+6z\) in the second flux.
Both \(H_l\) and \(B_l\) vanish since their kernels are even.
The necessary inequality therefore reduces to
\[
                  \mathcal A\sigma^2\le(1+b_m/E_n)r.
\]
The verifier proves the strict reverse at \(y\) in every such slab.

| Order | Shift | Fourth moments | Gap | Last diagonal |
|---|---:|---:|---:|---:|
| 8 | 4 | 49 | 0 | 16 |
| 10 | 13 | 45 | 0 | 11 |
| 12 | 15 | 19 | 27 | 8 |

All these tests use only the [variational necessary condition](EFFECTIVE_EVEN.md#the-mode)
for a mode with at most \(n\) interior zeros. The spectral energy
\(E=10/(3H)=E_n/h\) is independent of the number of zeros.
Thus \(\sigma<.006\) holds for every such candidate.

**Excluding indices below \(n\).** With \(s_0=.006\), the Green
kernel and real potential bounds verified in §3 below use only
the preceding estimates. They give \(|\delta|<.94s_0\) and
\(\|V\|_2<11.6s_0\). If the mode had at most \(n-1\) interior
zeros, apply the variational condition on the first \(n\)
reference modes. Each perturbation entry is bounded by
\(1.45\cdot11.6s_0\), so the perturbation norm is less than
\(n\cdot1.45\cdot11.6s_0<1.22\). Yet
\[
 E-E_{n-1}\ge 2l-E_n\frac{.94s_0}{1+.94s_0}>20 .
\]
Every Rayleigh quotient on this subspace is below \(E\), a
contradiction. Therefore each remaining candidate has exactly
the index required in the chart.

## 3. Chart and capture

Use the [order-nine holomorphic estimates](NINE_PEAK.md#1-a-holomorphic-chart-with-radius-030)
on radius \(R=.025\) with the following bounds, all in units of \(R\).

| Quantity | Factor |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(1.17\) |
| \(\|F\|_\infty/\sqrt l\) | \(3\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(2.78,\ 2.85\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(8.65\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(4.05,\ 4.8\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(1.08,\ .78\) |
| \(|\delta|,\ |\kappa|\) | \(\Delta,\ .088\) |

Use \(V_*=8.05,\ S<.65,\ K_n'<1.45\) and the order-specific
\(\Delta\) from the same shift formula, rounded up as recorded
in the [replay](even_bands_replay.txt). The constant projection
uses \(\langle(4\sqrt d/\pi)\eta\rangle=0\). The other estimates
use these new factors in the same expressions, including the two
different exponential bounds and the inverse bound .674. The
verifier checks every inclusion anew. This gives the holomorphic
chart with \(|\Gamma|<125R^2\) for \(\Gamma=\log(K/K_n)/b^2\).
The same analytic continuation from the bifurcation sheet applies
at this parity by [the parity argument](PHASE_BELOW.md#1-which-parts-of-the-chart-work-at-both-parities).

To see that every profile lies in the chart, apply
[order-nine capture](NINE_PEAK.md#2-capture-of-every-competitor)
with \(s_0=.006\), now \(Q/(bA),h>.992,\ .988<t<1/.988\).
Use \(2.75\) in the square of \(A_0\), and 1.45 and .65 in the
shift bound. The estimates on \(g,F,V\) and
\(\lambda|\delta|<20\sigma\) are unchanged. For the endpoint
integrals use \(2/(bs_0)^2<e^{20}\), obtaining the same nonlinear
contribution \((.072+.004M)\sigma\). The first linear part is
bounded by \(6.47b\sigma\). The suprema of \(f,u\) are bounded
by \((19+.004M)\sigma,(1.5+.004M)\sigma\), hence
\(M\le(61+.020M)\sigma<.91\) and \(1+e>.71\).
The same entropy bounds then hold. Use \(25\sigma\) instead of
\(19\sigma\) on \(\|F_\theta\|_2\). With \(M_0\) as there,
\[
 \begin{aligned}
 \|D\|_2&\le30\sigma M_0+14\sigma^2,&
 \|J\|_2&\le15\sigma M_0+76\sigma^2,\\
 \|U\|_\infty&\le8.8\sigma+.75\|D\|_2,&
 \|F\|_\infty&\le10\sigma+.50\|D\|_2+.40\|J\|_2 .
 \end{aligned}
\]
These use \(1.3/\sqrt l<.40\) and
\(.41(.75+6/(\lambda-2)+.40)<.50\). Consequently
\(M_0\le10\sigma+23\sigma M_0+38\sigma^2\), so \(M_0<15\sigma\).
All bounds lie strictly inside the chart rows. Its real parameter
radius obeys \(\sqrt{s^2+Z^2}\le\|F\|_2<1.61\cdot.006<.0097\).

## 4. Counts and verification

On radius .0097 the [bivariate Taylor calculation](odd_extend_jets.py)
of [the finite proof](ODD_EXTEND.md#6-hessian-and-transition-counts)
through degree 15 gives \(-35I<D^2\Gamma<-8I\). The total
Hessian drift including the tail is less than .61. At the origin
the gradient vanishes by parity. The seed is therefore the unique
maximum and every nontrivial level in the interval is one strictly
convex oval. In fact \(\Gamma\ge-r\) implies
\(4(s^2+Z^2)\le r<4(.002)^2\). This also puts the boundary
below the cutoff.

On this smaller disk the slope calculation gives
\(\|D^2\mathfrak r\|<12,\ \|\nabla\mathfrak r\|>1\).
Since \(35\cdot.004\cdot12<8\), the same rotation argument
gives exactly two nondegenerate ratio extrema. The transverse
affine intersections and signed counts follow as in
[the angular and slope proof](PHASE_COUNTS.md).

Run the [verifier](even_bands.py) with Python, assertions enabled
and python-flint.

~~~sh
python3 -B even_bands.py
~~~

The proof uses rational calculations and analysis outside Lean.
