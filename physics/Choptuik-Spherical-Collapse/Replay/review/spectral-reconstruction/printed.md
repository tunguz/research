# Two direct checks of estimates printed in the paper

The [main reconstruction](README.md) uses a smaller auxiliary disk
and direct endpoint solutions. These additional runs check the specific
intermediate bounds in the [spectral section](../../paper/four_stage_review/spectrum.tex).
Both programs use only routines from this reconstruction.

## Complex correction family

[Program](time/disc.py) · [Exact rational bounds](time/disc.json)

The [time argument](time/README.md) uses two families. The real correction
interpolation only requires \(\epsilon=2^{-277}<\eta\). To check the
paper's \(\eta=10^{-3}\), recompute the complete derivative sums,
node intervals and partial integrals with that radius. Use the exact
dyadic interval \([\nu_0-\epsilon,\nu_0+\epsilon]\), the same
2,048 radial cells and the same uniform interpolation error at fixed
time. The clock and chart obey
\[
 \Re c>.23866,\qquad\Re H_*>.47205,\qquad
 -0.889<\Re I<1.640,\quad |P_g|<10.157,\quad |G|<44155.
\]
The same triangular Taylor majorants give \(M_*<1.454\cdot10^{29}\).
Thus the correction error is below \(5.985\cdot10^{-52}\), and including
the reference Fourier tail beyond degree 194 gives
\(b_0<9.921\cdot10^{-22}\).
This verifies both the original disk and its printed cap. The tighter
allowance in the main computation belongs to the smaller disk.

## The midpoint tail

[Program](gram/midpoint.py) · [All panels](gram/midpoint.json)

Let \(A_k\) denote the elapsed-coordinate coefficients of
\(h(\mathscr D_P+B_f)\) on \([0,1]\), \(h=\pi/1024\).
The midpoint generator on \([-1,1]\) has coefficients
\[
 H_k=\sum_{j=k}^5 {j\choose k}2^{-j-1} A_j .
\]
For \(G=H\) and \(G=-H^*\) independently, enclose \(Y_0=I\) and
\(Y_{j+1}=(j+1)^{-1}\sum_{k=0}^{\min(j,5)}G_kY_{j-k}\)
through degree 22. Put \(b_k=\|H_k\|_F\) and \(t_j=\|Y_j\|_F\).
For any finite upper index \(m\ge23\), sum the recurrence in norms
from order 23 through \(m\), using submultiplicativity and
\(j+1\ge23\). For a fixed \(k\), orders on the right start at
\(22-k\), and all orders beyond 22 cost at most the same finite
tail. Hence
\[
 (23-\sum_k b_k)\sum_{j=23}^m t_j
 \le \sum_{k=0}^5 b_k\sum_{j=22-k}^{22}t_j .
\]
The implementation requires positive denominator on every panel.
Thus the coefficients have summable tails, giving uniform convergence
on \([-1,1]\). The resulting series solves the ODE in the interior
and its endpoint values follow by continuity. The ratio bounds the
uniform Frobenius error and therefore the operator error.

The 164-bit outward calculation gives the following maxima of the
upward-rounded ratio in integer units \(2^{-192}\). The panel indices
are zero based.

| Equation | Panel | Integer upper bound | Decimal upper bound |
|---|---:|---:|---:|
| Forward | 1234 | 12641479799106326203 | 2.013904e-39 |
| Adjoint | 1235 | 31299394018901037223 | 4.986282e-39 |

The larger integer is below \(6950\cdot2^{52}\). This verifies the
earlier \(6950\cdot2^{-140}\) bound and the printed \(5\cdot10^{-39}\)
ceiling. The integer margin at scale \(2^{-192}\) is
\(6950\cdot2^{52}-31299394018901037223=623391323909977\).

## Replay

These two checks are separate from the five producers in the cold
receipt. Use the paths from the [rebuild instructions](README.md).
Both output files are written in the scratch directory.

~~~sh
p=.venv/bin/python
d=review/spectral-reconstruction
w=tmp/spectral-reconstruction/external
"$p" -B "$d/time/disc.py" --out "$w/disc.json"
"$p" -B "$d/gram/midpoint.py" --temporal "$w/time/temporal.npy" \
  --out "$w/midpoint.json" --jobs 24
cmp "$w/disc.json" "$d/time/disc.json"
cmp "$w/midpoint.json" "$d/gram/midpoint.json"
~~~
