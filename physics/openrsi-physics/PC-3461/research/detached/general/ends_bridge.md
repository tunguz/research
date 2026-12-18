# Finite interval proof on both sides of the double end

For the two limiting C offsets at zero angular constant, put
\(t=D_0/(2P_0)\), with the radial jet \(m=P_0\) chosen by the
stable cap condition. On closed intervals the result is
\[
\begin{aligned}
 B_+'(t)&<0 &&(7/8\le t\le 1-2^{-20}),\\
 B_-'(t)&>0 &&(1+2^{-20}\le t\le 9/8).
\end{aligned}
\]
In particular there is no candidate for the
[small angular maximum test](tilt_zero.md) here. The outer endpoints
overlap the [earlier interval ranges](tilt_offset.md). At distance
\(2^{-20}\) the result meets the [long passage proof](ends_double.md),
which extends the signs up to the puncture. Neither statement assigns
a value or derivative at \(t=1\).

Run from the problem directory with Python and a C++17 compiler.

~~~sh
python3 -B research/detached/general/ends_bridge.py --jobs 5
~~~

This is a computer-assisted proof outside Lean. The
[driver](ends_bridge.py) partitions each closed annulus
\(2^{-k}\le |t-1|\le 2^{1-k}\), \(4\le k\le20\), on each side.
All endpoints, centers and widths are exact binary rationals.
It checks that the intervals join, and any recursive subdivision
requires both closed children to pass. It accepts only the requested
strict sign, ignoring the optional second-derivative flag.
The full replay certified 3,064 intervals from 3,004 initial
intervals and 60 bisections. The counts for each \(k\) include
both signs.

| \(k\) | Initial intervals per \(k\) | Certified intervals per \(k\) |
|---|---:|---:|
| 4 | 152 | 152 |
| 5 | 152 | 194 |
| 6 | 152 | 170 |
| 7 through 8 | 152 | 152 |
| 9 through 14 | 170 | 170 |
| 15 through 20 | 204 | 204 |

The [C++ verifier](ends_bridge.cpp) uses the same disk
\(t=c+r\xi,\ |\xi|\le1\) and verifies on \(|\xi|\le1/2\), where
\(r\) is the full real width. It reuses the Taylor arithmetic,
local maps, a posteriori inverse and phase calculation of the
[original verifier](tilt_offset.cpp), under its
[arithmetic assumptions](tilt_offset.md#5-arithmetic-and-replay).
There are two changes to the estimates.

## 1. Subtracting the affine cap

At \(t=1\) the [initial recurrence](tilt_cap.md) gives exactly
\[
 G=mx,\qquad Q=x-x^2+mx^3.
\]
This holds for every radial input in the cap calculation. With
\(V=\sqrt{2Q}/(2x)\), the formulas at \(x=1/8\) give
\[
 p=3V,\qquad H=0,\qquad
 L=4-6mx+3Q_x/x-3Q/x^2=1.
\]
Thus both \(L-1\) and \(H\) are exactly differences from the
affine evaluation at the *same* \(m\), including for the radial
jet. This removes the subtraction of two nearly equal large
quantities from the cap oscillator data.

For a coefficient algebra \(A\) as in the original verifier use
pairs \((a,d)\in A^2\), representing evaluations \(a,a+d\).
Supply \((m,0)\) and \((1,t-1)\) as the arguments to the
[cap recurrence](tilt_cap.hpp). The multiplication law
\[
 (a,d)(b,e)=(ab,(a+d)e+db)
\]
makes \(\|a\|+\|d\|\) submultiplicative. The cap majorant therefore
bounds the tail in this norm, and each entry may be inflated by
that same bound. For division by \((b,e)\) the difference is
\((d-(a/b)e)/(b+e)\). For the principal square root it is
\(d/(\sqrt a+\sqrt{a+d})\). Each underlying division and square
root is checked by the original arithmetic. For \(L-1,H\) retain
only the differences, and reconstruct \(p,R,Q\) from both entries.

## 2. Independent scales at the mesh points

Let \(e_i\) denote the physical state correction in
\((p,w,x,y_{\rm osc})\) at step \(i\). Use the Euclidean norm
on \(v_i=S_i^{-1}e_i\), with positive diagonal real matrices
\(S_i\) and \(S_l=I\) at the terminal point. In these coordinates
the [inverse estimate](tilt_offset.md#2-a-posteriori-inverse-estimate)
applies verbatim with radial column \(S_0^{-1}C_m\) and step
Jacobian
\[
               S_{i+1}^{-1}Df_i S_i .
\]
The cap and step residuals acquire the same left factors
\(S_0^{-1}\) and \(S_{i+1}^{-1}\), respectively. For a trial
radius \(r_i\) the physical input tube has component bounds
\((S_i)_{jj} r_i\). The derivative of each step's integrated
log scale is multiplied on the right by \(S_i\) before taking its
norm. The final stable graph, phase and Cauchy bounds use the
original physical units since \(S_l=I\). These are changes of
coordinates on errors only. The Taylor centers and log scale
are always stored in the physical variables.

For reproducibility, let \(s\) be the time elapsed from the cap
cut and set
\[
 \delta=|c-1|,\qquad T=5.6-2\log\delta,\qquad
 d=\exp(-\min(s,T)/2).
\]
At ordinary steps use scales
\((\min(1,4d),1,h,h)\) with \(h=\min(1,\delta/\sqrt d)\).
At the penultimate point replace the first scale by its square
root. These choices track the decay of \(p\) and growth of the
oscillator near the negative equilibrium. The actual scales are
checked positive binary numbers. Their generation, including
the logarithms and exponentials, requires no validated asymptotic
formula.

The starting approximation switches to a translated hyperbolic
tangent for the radial transition while continuing to propagate
the oscillator. Six polynomial Newton sweeps use unit scales.
Only the ensuing independent residual and derivative bounds carry
proof weight. The real solution constructed on each interval is
the required one by [uniqueness on the ray](../../../TAIL_FACES.md#6-uniqueness-and-topology).
