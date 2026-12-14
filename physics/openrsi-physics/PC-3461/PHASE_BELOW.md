# Capturing the full order surface below a high resonance

Use the ordered volume interval and the phase coordinates from
[the projected chart](PHASE_CHART.md). The following result uses
[the shifted estimates](ODD_BELOW.md) for the initial bounds.
It supplies the coverage needed for [the counts](PHASE_COUNTS.md).

**Theorem.** Put
\[
 l=n+3\ge200,\quad \lambda=l(l+1),\qquad
 b=10/(3\lambda-8),\qquad \varepsilon_n=10^{-12}b^2 .
\]
At **each** such order, of either parity, all regular profiles
of that order with
\[
                 K\ge K_n \exp(-\varepsilon_n)
\]
are in the unique projected chart of [§§1–4](PHASE_CHART.md).
In its coordinates \((s,Z)\) they satisfy
\[
 \sqrt{s^2+Z^2}\le0.0000288<r_*=0.000029.
\]
Conversely all real chart points on the closed disk of radius
\(r_*\) give regular profiles of that order, with affine
resonances included. In particular the angular constant is
strictly below the stated cutoff on the boundary. On this disk
the scaled logarithm \(\Gamma=\log(K/K_n)/b^2\) has
\(D^2\Gamma<-0.95I\).

There is no exclusion here of other orders at these levels.
The interval has width of order \(l^{-4}\) in log angular
constant, whereas consecutive homogeneous resonance spacings
are of order \(l^{-5}\). This distinction matters in identifying
the eigenvalue.

## 1. Which parts of the chart work at both parities

Retain the symbols \(d=1-X^2,\ h=1-\delta,\ g=t_\theta/t\) and
\(F,U,v,j,\kappa,a,B,N,D,J,V\) of the projected chart. Means
use \(dX/2\). Write \(R_0=1/200\) and \(L=\log(3l)\).

The construction in [§§1–3](PHASE_CHART.md) works for every
integer \(l\ge200\). The only projection there involving
Legendre parity uses
\(w=4\sqrt d/\pi,\ \eta=\sqrt{2l+1}P_l\) and
\(|\langle w\eta\rangle|\le3/(l^2\sqrt{2l+1})\). At odd \(l\)
this inner product is zero. The eigenvalue argument uses the
same neighboring gaps on either side, regardless of parity.
The local coordinates of §4 use the nonzero third derivative
mode \(P_l'''\) and the tilt, independent for either parity.
Thus its analytic continuation and endpoint reconstruction
give regular profiles of index \(n\) for every real point
of the chart. In §5 the test function \(H_*=4\sqrt A/\pi-1\)
is even. At odd \(l\), \(H_l=0\), and the projected test is
the ordinary even inverse from [the effective even argument](EFFECTIVE_EVEN.md).
Its derivative bounds and the sign of the test against the concave
\(U\) are unchanged. All other estimates on the Hessian use norms
or squared coefficients in orthogonal degrees. Hence the same
Hessian conclusion holds at both parities. At odd \(l\) the
first derivative of \(\Gamma\) vanishes at the seed by reflection
\((s,Z)\mapsto(-s,-Z)\).

## 2. Capture at the shifted level

Consider a genuine profile with a regular mode of **exactly**
order \(n\) and the stated lower bound on \(K\). Write
\[
 \sigma^2=\frac{\langle G/m-1\rangle_x}{b}
             +\frac{\varepsilon_n}{b^2},
 \qquad m=(1-b)/3.
\]
Here the mean defining \(\sigma\) is in the original volume
variable. We use the following [shifted bounds](ODD_BELOW.md),
with some constants rounded up.
\[
 \begin{gathered}
 0\le\sigma\le 0.000018,\quad
 |\delta|\le1.08\sigma,\quad
 |\kappa|\le7.5 b\sigma^2,\quad
 \|a\|_2\le2.17\sigma,\quad
 \|g\|_\infty,\ \|g/\sqrt d\|_2\le3\sigma,\\
 \|F\|_2\le1.6\sigma,\quad \|F_\theta\|_2\le2l\sigma,\quad
 \|F\|_\infty\le12l\sigma,\quad
 \|U\|_2\le8\sigma,\quad \|U\|_\infty\le l\sigma,\quad
 \|\sqrt d\,U_\theta\|_\infty\le18\sigma .
 \end{gathered}                                                   \tag{1}
\]
By projection \(\sqrt{s^2+Z^2}\le1.6\sigma\).
Also \(\|v\|_2\le13\sigma,\ \|j\|_2\le21\sigma\).

First identify the eigenvalue. The real potential is bounded
for each smooth profile. The phase estimate gives
\[
 \|V\|_2\le (35/6)\,2.17\sigma+(35/4)(3\sigma)^2
          \le 13\sigma<7.2R_0 .
\]
Thus [§2 of the chart](PHASE_CHART.md) constructs a unique
simple eigenvalue near \(E_n\) which has index \(n\), by
continuation of the spectral boundary under real perturbations.
The actual divided mode also has index \(n\) by its zero count.
Therefore its eigenvalue \(E_n/h\) equals the constructed one.
This proves the stronger estimate
\[
                  |\delta|<34.1\sqrt L R_0/l^2 .                 \tag{2}
\]
Starting with \(|E_n\delta/h|<l/10\) would require a separate
justification when \(l\) is unbounded. The index argument obtains
the estimate directly from the potential.

### Improving the sup norms

The two preliminary sup bounds in (1) grow like \(l\sigma\).
To get the necessary \(\sqrt l\) dependence, set
\[
              M=\max(\sigma,\|F\|_\infty,\|U\|_\infty).
\]
All exponential arguments have modulus below \(0.00007\) by
(1) and \(b\le10/(3l^2)\). Hence
\(|R(y)|\le1.0001|y|^2/2\) in the notation of the chart.
Use \(\|v\|_\infty\le4M,\ \|j\|_\infty\le6M\).
From the definitions in (1) of the projected chart,
\[
 \begin{aligned}
 \|N\|_2&\le36\sigma M,\qquad
 \|B\|_2\le 80\sigma M,\\
 \|D\|_2&\le 300\sigma M,\qquad
 \|J\|_2\le37\sigma M+0.004 l\sigma .
 \end{aligned}                                                    \tag{3}
\]
For \(D\) use \(\|gU_\theta\|_2\le3\sigma\cdot18\sigma\).
For \(J\) the bound on \(\lambda|\delta|\|F\|_2/h\)
uses (2), \(\lambda/l^2\le1.005\) and
\(\sqrt L/l\le2.53/200\), while
\(\|gF_\theta\|_2\le6l\sigma^2\).

For genuine profiles the projections are exact. Thus
\[
 U_\perp=D_2^{-1}D,\qquad
 F_\perp=\frac{\alpha}{b h(\lambda-2)}
 [(I-\Pi_l)D_2^{-1}D+R_lD]+R_lJ
\]
by the partial fraction identity of the chart. In sup norm,
\[
 \begin{aligned}
 \|U\|_\infty &\le 16\sigma+225\sigma M,\\
 \|F_\perp\|_\infty &\le
 0.401\left(0.75+\frac{\sqrt{2l+1}}{\lambda-2}
                 +\frac{1.3}{\sqrt l}\right)300\sigma M
     +\frac{1.3}{\sqrt l}(37\sigma M+0.004l\sigma)\\
 &\le110\sigma M+0.0052\sqrt l\,\sigma .
 \end{aligned}
\]
Use the \(L^2\) to sup bounds of §3 of the chart and the norm
\(2\) for point evaluation on the span of \(1,\sqrt3X\).
On adjoining \(\eta\) that evaluation norm is at most
\(\sqrt{2l+5}\). Therefore
\[
 M\le2.3\sqrt l\,\sigma+225\sigma M,\qquad
                   M\le2.4\sqrt l\,\sigma .
\]
This gives both missing sup norms with strict slack.
All other input rows of the chart follow immediately from (1),
(2) and the two \(L^2\) estimates for \(v,j\). Uniqueness of
the holomorphic fixed point now captures the original profile.
In particular a chart point of radius \(r_*\) cannot meet the
lower angular cutoff, completing the proof.

## 3. Simultaneous coverage at one angular level

For any \(n\ge197\) and \(K\ge K_n\), the result applies
simultaneously to every order
\[
            n,\ n+1,\ldots,\ n+\left\lfloor
                        \frac{n+3}{16\cdot10^{12}}\right\rfloor .
\]
In particular at \(K_n\le K<K_{n+1}\) this gives an explicit
block starting at the only order whose feasibility can be in
doubt. Its guaranteed size grows without bound as
\(K\to32/729\) from below. The numerical scale is large, with
the first additional order guaranteed at \(n+3=16\cdot10^{12}\).

Indeed extend the formulas to real \(x\ge200\) in place of \(l\),
writing \(b(x)=10/(3x(x+1)-8)\), \(\lambda=x(x+1)\) and
\(\mathscr K(x)=K_{\rm hom}((1-b(x))/3)\). Then
\[
 \frac{d}{dx}\log\mathscr K(x)
 =\frac{25\lambda}{(\lambda-1)(\lambda+4)}
   \frac{3(2x+1)b(x)^2}{10(1-b(x))}
 \le15.1\, b(x)^2/x .
\]
For \(0\le i/l\le10^{-12}\) we have
\[
 \frac{b(l)}{b(l+i)}
   =1+\frac{i(2l+1+i)}{l(l+1)-8/3}
   \le 1+3i/l .
\]
Integration therefore gives
\(\log(K_{n+i}/K_n)\le16(i/l)b(l+i)^2\).
For the indicated block this is at most
\(10^{-12} b(l+i)^2\), as required.

The extra constant comparisons run with
`python3 -B verify_phase_below.py`. The input estimates and the
projected chart have their own replays. This argument is outside Lean.
