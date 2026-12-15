# Finding additional roots at a fixed inner cut

**Three distinct numerical roots appear at each of two cuts.** All six fail the pointwise extrinsic-curvature condition. The equations here are the [truncated nonlinear matching problem](../method.md) with a round outer end and two adjustable scalars. Multiple roots at fixed depth need not be separate connected components when the depth varies. None of the roots gives a smooth exterior of the prescribed horizon.

## Measurements

Each row here is a fresh Newton solve on the $52\times12$ grid with reference power 4. Root IDs are sorted by increasing clock on the $22\times6$ grid at the indicated depth. They are local labels. The starting root used to predict the other two was ID 1 for $-6$ and ID 0 for $+4$.

| $\tau$ | Depth | ID | Clock | Equatorial jump | Degree four | Largest sampled jump | RMS jump |
|---:|---:|---:|---:|---:|---:|---:|---:|
| −6 | 7.20 | 0 | 1.455367 | −0.148977 | −0.363251 | 0.382788 | 0.306655 |
| −6 | 7.20 | 1 | 1.550411 | −0.089415 | −0.369047 | 0.607713 | 0.338619 |
| −6 | 7.20 | 2 | 1.607197 | −0.200891 | −0.359128 | 0.262075 | 0.344910 |
| +4 | 6.75 | 0 | 1.102655 | +0.073422 | +0.212705 | 0.227677 | 0.179788 |
| +4 | 6.75 | 1 | 1.140251 | +0.114630 | +0.214478 | 0.164016 | 0.205732 |
| +4 | 6.75 | 2 | 1.189008 | +0.024630 | +0.210265 | 0.387269 | 0.230461 |

The equator measures outer minus inner $n(\log\sqrt{g_{\psi\psi}})$ in inverse AdS radius units. The normal points outward on both sides. This scalar uses the same labelled Hopf generator and reflection plane, independently of a base coordinate change or time rescaling. All three values differ at each cut. Changing the radial gauge cannot explain these differences. The other columns use the common orthonormal frame and the horizon volume labels of the [interface calculation](../method.md#2-geometry-of-the-inner-cut). In particular, for $f(\mu)=\Delta K_{\widehat\psi\widehat\psi}$ we compute
$$
 b_4=\frac92\int_{-1}^1 f P_4\,d\mu,\qquad
 \mathrm{RMS}^2=\tfrac12\int_{-1}^1
 \left(\sum_{a,b=\widehat t,\widehat\psi,\widehat\phi}
 |\Delta K_{ab}|^2+|\Delta K_{\widehat\mu\widehat\mu}|^2\right)d\mu .
$$
These are fixed-frame diagnostics. By Cauchy–Schwarz, $\mathrm{RMS}\ge |b_4|/3$, also for Gauss–Legendre quadrature exact on $P_4^2$. We used 48 nodes and cross-checked against 32. The largest jump and the RMS select different preferred roots in these examples. The degree-four moment is large on every candidate even where the equator or another single diagnostic looks comparatively favorable.

[The table of all 30 solves](hunt.csv) includes the physical Einstein residual, DeTurck vector, spin checks and both projection tests. Over the six finest solves the largest sampled orthonormal Einstein component was below $1.1\times10^{-5}$. The $b_4$, RMS, equatorial and largest jumps agree within $2\times10^{-5}$ between each of the two $44\times10$ reference choices and its $52\times12$ refinement. All are floating-point checks. They give no rigorous continuum lower bound.

## How the alternative roots were found

[The search](hunt.py) starts from the previous depth continuation. At $+4$ it continues from $D=6$ in steps of $1/4$. At $-6$ it follows the [deeper cut calculation](../deeper.py) through $D=7$ and proceeds in steps of $0.025$. Depth then stays fixed while the algorithm seeks other zeros of the same equations.

Write $F(x)$ for the discrete residual with both matching conditions included. Its unknowns are the free grid values, log clock and relative rotation. At a computed zero $x_0$, let $J=DF(x_0)$. Four block inverse iterations on $(J^T J)^{-1}$ followed by a small singular decomposition approximate the two right singular vectors $u,v$ of $J$ with the smallest singular values. This is a way to choose search directions. Their values and the predictor depend on the scaling of the equations.

Approximate $Q(w)=\tfrac12J^{-1}D^2 F(x_0)[w,w]$ by a centered difference with step $10^{-4}$, and project $Q(u+t v)$ onto $u,v$, obtaining quadratics $A+Bt+Ct^2$ and $D+Et+Ft^2$, respectively. Seeking a nonzero correction $y=k(u+t v)$ to second order in the projected equations gives
$$
 Ct^3+(B-F)t^2+(A-E)t-D=0,\qquad k=-1/(A+Bt+Ct^2).
$$
For each real finite direction with $\|y\|_\infty\le 1$, use $x_0+y-[(I-\Pi)Q(y)]$ as a starting guess, where $\Pi$ projects onto the two search directions. Because $\Pi Q(y)=-y$ in the predictor, the code simplifies this to $x_0-Q(y)$. Then solve the **full** nonlinear system by Newton iteration. Deduplicate and refine each candidate independently. The predictor can miss additional roots and is not a count of solutions.

## Reflection-odd test

[The complementary linear calculation](hunt_odd.py) reverses every angular parity at the symmetric roots. The log clock and the asymptotic shift along $\psi$ are even. In the odd sector allow instead a constant variation of $V/W_0$ at infinity and impose zero variation of the second Komar charge $J_\phi$. The integral conditions on total spin and mean timelike curvature are even and have zero linear response in this sector. The prescribed symmetric wall geometry stays fixed. The two gauge components obey their original wall conditions.

For each of the six roots on two grids, [the additional square Jacobian](hunt_odd.csv) was numerically invertible. The test compares one deterministic random direction against an independent interpolation on both signed hemispheres and checks the computed inverse by dense multiplication. The norm and defect refer to the unscaled discrete matrix. There was no numerical evidence for an infinitesimal reflection-breaking kernel at these samples. This is a linear test at fixed depth. It does not exclude a kernel between samples, a nonlinear asymmetric solution or failure of invertibility in the continuum limit.

## Replay

From this directory, with the [exterior dependencies](../README.md#reproduce) and assertions enabled, use single-threaded BLAS for the dense solves.

~~~sh
python3 -B hunt.py --coarse
python3 -B hunt.py --rebuild
python3 -B hunt_odd.py
~~~

The first command checks [the saved low-resolution roots](hunt_roots.npz) without changing files. The second regenerates the search and refinements. Omitting the rebuild flag retains the stored roots and repeats all refinements. The third replays the complementary linear test. The archive contains triples of fields, log clocks and relative rotations named **ym, am, wm** for $-6$ and **yp, ap, wp** for $+4$, indexed by root ID. The two cuts were chosen in regions where earlier searches suggested a rapid change of root shape. The result cannot be extrapolated to all depths.
