# A long interval at the natural scale for every angular constant

The [dyadic estimates](research/detached/general/phase.md#5-effective-orders-for-interior-control)
give this comparison for \(n\gamma\ge4\cdot10^9\), with at most
\(10^9/\gamma\) omitted zeros.

Use the [passage notation](EFFECTIVE_BAND.md), including the upper
homogeneous root \(m\), \(\gamma=\sqrt{3m-1}\), \(X=\log(G/m)\),
\(h=U_0-U\), \(v=X_s\), \(p=-h_s\), \(r=Q_x/\sqrt Q\). Write
\(t=\gamma s\), \(R=r/\gamma\). Here \(0<K<32/729\).
A regular mode of order \(n\) includes the divided mode at resonance.

**Theorem.** If \(n\gamma\ge10^{14}\), one interval of scaled
length at least \(n\gamma/2\) contains all but at most
\(4\cdot10^{13}/\gamma\) interior zeros and satisfies
\[
 |X|,\ |v|<10^{-36}\gamma^2,\qquad
 0\le h<10^{-76}\gamma^2,\qquad |p|<10^{-74}\gamma^3 .
\]
After a possible reversal, either \(|R-2|<10^{-30}\) throughout
or there is one crossing \(R=0\), at \(t_*\), with
\[
             |R-2\tanh(t-t_*)|<10^{-30}.
\]
The bounds below give a further factor of two on \(h,|p|\)
for each extra distance \(3\cdot10^7\) cut from both ends in
scaled time, as long as the interval remains nonempty.

This sharpens [the unscaled interior comparison](EFFECTIVE_CORE.md)
at the coalescing roots. The new feature is uniform smallness
**in the scaled variables** of [the matching proof](NEAR_EXTREMAL.md).
No estimate for the regular axis maps is assumed. Their control
remains necessary for a numerical connectivity cutoff. The result
does not apply when \(n\gamma<10^{14}\).

## 1. A radial comparison independent of the order

Put \(\alpha=2(1-m),\ \beta=2(1-2m)\) and
\[
 \kappa=\frac{6m}{6-8m},\qquad
 B_0=\kappa X+\tfrac32 h,\qquad
 \widehat r=r+\kappa v-\tfrac32 p.
\]
Use the [logarithmic field equations](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
and \(H=2G+L-2,\ D=6G+L+J-4,\ Z=p^2-3pv+3v^2\).
The corrected flux in [the near-extremal proof](NEAR_EXTREMAL_LIMIT.md#1-uniform-estimates-before-choosing-the-scale)
admits the **same coefficient** \(3/2\) throughout the angular range,
\[
 \widehat r_s+r\widehat r/2
       =6G-2+\kappa H-\tfrac32D\le2\gamma^2 .                  \tag{1}
\]
Indeed the three exponential terms on the right have nonpositive
coefficients since \(\kappa\le3/2\). The tangent at \(X=h=0\) has
zero \(X\) coefficient and \(h\) coefficient
\(3\gamma^2-\kappa\alpha\le0\), since
\(4m(1-m)-(6-8m)(3m-1)=2(1-2m)(3-5m)\).
Use \(h\ge0\). Equivalently, with
\(z=e^{-B_0/2}\widehat r,\ d\tau=e^{B_0/2}ds\),
\[
                 z_\tau\le2\gamma^2 e^{-B_0}-z^2/2 .
\]

Let \(I\) be [the interval retaining all but 2200 zeros](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros).
We have \(|r|\le3,\ G\le1,\ L\le13\) there. The integral of
\(P_0\) from [the reverse tangent estimate](EFFECTIVE_BAND.md#2-a-uniform-integral-estimate-on-i)
is below \(6.1\cdot10^6\), and \(\min(h^2,1)\le200P_0\).
Thus \(h\le.01\) after cutting \(1.22\cdot10^{13}\) from each end
in \(s\). Indeed the sublevel set is an interval by concavity of
\(U\) in \(x\), and the superlevel has at most this total length.

On shaving one more unit from either end, \(|p|<.05\).
In fact \(p/q=U_x\) is nonincreasing, with \(q=\sqrt Q\), and
the ratio of \(q\) at points a unit distance apart is at most
\(e^{3/2}\) by \(q_s/q=r/2\). If \(p>0\), integrate on the preceding
unit, where \(p\) is at least \(e^{-3/2}\) times its final value.
Use the following unit if \(p<0\).

Set \(A=D+2\gamma^2 h\), and \(E(y)=e^y-1-y\). We have
\[
 A=6mE(X)+\alpha E(-3X-h)+\beta E(3X+2h),\quad
 A+Z=rp+2\gamma^2 h\le.16.
\]
In particular \(|X|<.5\) by the first summand. It follows that
\(2/3<e^{B_0/2}<3/2\). Shave \(2/\gamma\) more from either end.
Comparison of (1) with \(3\gamma\coth(3\gamma\tau/2)\)
measured from the left, and the same comparison in reversed
orientation, give \(|z|\le3\gamma\coth 2<4\gamma\). Hence
\[
                         |\widehat r|<6\gamma .                    \tag{2}
\]

## 2. Uniform control of the scaled height

Suppose \(h\le H_0\le.01\) on any remaining interval. On
shaving \(1/(4\gamma)\) from either end,
\[
                         |p|\le20\gamma H_0.                     \tag{3}
\]
Indeed \((\log(qe^{B_0/2}))_s=\widehat r/2\), so \(q\) ratios
over this distance are bounded by \((3/2)^2e^{3/4}<5\).
Use monotonicity of \(p/q\) as before.

First use (3) with \(H_0=.01\). Since
\(Z\ge3v^2/4\), substituting \(r=\widehat r-\kappa v+3p/2\)
and absorbing the mixed term yields
\[
 A+3v^2/8\le6\gamma|p|+3p^2+2\gamma^2 h
              \le7\gamma|p|+2\gamma^2 h .
\]
Thus \(|v|<2\gamma\), giving \(|r|<10\gamma\). Moreover
\[
 A\ge X^2/2+(h+3X)^2/10\ge h^2/28 .
\]
Here \(E(y)\ge y^2/(2+2|y|)\), by integrating
\(1-e^{-t}\ge t/(1+t)\) for negative arguments.
Consequently wherever \(h\ge112\gamma^2\),
\(h^2\le560\gamma|p|\), using \(|r|<10\gamma\).
Each such piece has length at most \(5/\gamma\) by integrating
\(|p|/h^2\). Indeed \(p\) cannot vanish there, and
\(h\) decreases and then increases, allowing either part to be
empty. Shaving \(5/\gamma\) at each end now gives \(h\le112\gamma^2\).

## 3. A uniform halving step

Assume \(0\le h\le H_0\le\min(.01,112\gamma^2)\) on an interval
obtained so far. Apply (3) and take all integrals below on the
resulting smaller interval. Since \(p_s=rp/2-Z\), we have
\[
 \int |p|\le 2H_0,\quad \int Z\le50\gamma H_0,\quad
 \int v^2\le67\gamma H_0,\quad \int|D|\le70\gamma H_0 .
\]
Pointwise, \(A+Z\le202\gamma^2 H_0\).
Also \(|H|\le6\sqrt A\). In fact
\(yE(\log(x/y))\ge (x-y)^2/(2\max(x,y))\) for positive \(x,y\)
by integrating \((x-y)/x\) in \(x\). Therefore
\(A\ge3(G-m)^2+(L-\alpha)^2/26\). Use
\(H=2(G-m)+(L-\alpha)\) and Cauchy–Schwarz.

Repeat the [integral estimate for the first flux](EFFECTIVE_BAND.md#2-a-uniform-integral-estimate-on-i)
with \(-H_s v\le34Z\) and \(|r|\le3\).
At either endpoint \(|Hv|\le 6\cdot202\gamma^2 H_0/\sqrt{3/4}\).
Hence
\[
 \int H^2\le 2\left(|[Hv]|+34\int Z+\tfrac98\int v^2\right)
      <9300\gamma H_0
\]
for \(H_0>0\). Integration by parts of
\((6G-2)h=(r_s+r^2/2)h\) costs at most \(40\gamma H_0\)
using \(|r|<10\gamma\). Inequality (1) of the same estimate gives
\[
 \int P_0\le 50\int|D|+250\int H^2+40\gamma H_0
       <2.5\cdot10^6\gamma H_0 .
\]

On this interval \(2P_0\) is the sum for \(A\) with
\(E(y)\) replaced by \(e^y(y-1)+1\). The arguments have modulus
at most 1.52. Each forward remainder is at most five times
the reverse remainder, since their integral formulas for the
second derivative have weights of equal integral and the ratio of
the largest to smallest exponential is at most \(e^{1.52}<5\).
Thus \(A\le10P_0\), giving
\[
                \int h\le\frac{\int A+\int|D|}{2\gamma^2}
                       <1.3\cdot10^7 H_0/\gamma .
\]
Shaving \(3\cdot10^7/\gamma\) from each end of the **original**
interval of this step gives \(h\le H_0/2\) by the interval
property of its sublevel set. The zero case needs no estimate.

Take 260 steps starting at \(\min(.01,112\gamma^2)\).
Then \(h\le112\cdot 2^{-260}\gamma^2<10^{-76}\gamma^2\).
Apply (3) once more. The pointwise bounds
\(A+Z\le202\gamma^2 H_0\) and
\(A+Z\ge X^2/2+3v^2/4\) give the stated estimates on \(X,v\).

## 4. The radial trajectory and the order count

In scaled time,
\[
                |R_t-2+R^2/2|
                    =6m|e^X-1|/\gamma^2<10^{-35}.
\]
Set \(a_\pm=\sqrt{4\pm 2\cdot10^{-35}}\). At any zero of \(R\)
the derivative is positive. In the crossing case compare forwards
with \(a_\pm\tanh(a_\pm(t-t_*)/2)\), and backwards with their
reversals. The error from the stated trajectory is at most
\(2\max|a_\pm-2|\), by the derivative bound in
[the scalar comparison](EFFECTIVE_CORE.md). If there is no zero,
orient the interval so that \(R>0\). The lower comparison from the
left endpoint is the hyperbolic tangent with coefficient \(a_-\),
and the upper one is \(a_+\coth(a_+ t/2)\) measured from the same
endpoint. After 100 scaled time units both are within \(10^{-30}\)
of 2. In the crossing case retain the crossing.

The total removed from either end of \(I\) is less than
\(1.23\cdot10^{13}/\gamma\) in \(s\), including the last trim.
As \(|I|\ge3(n-2201)/4\) by zero spacing, all preceding intervals
exist, and the final length in \(t\) is at least \(n\gamma/2\).
The omitted zeros are bounded by \(2202+(8/3)1.23\cdot10^{13}/\gamma\).
This proves the theorem.

[The arithmetic checks](scaled_core.py) cover the inequalities and
the corrected flux identity. Run with assertions and SymPy.
The analysis remains outside Lean.
