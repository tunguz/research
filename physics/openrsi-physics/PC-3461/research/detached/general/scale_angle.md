# Continuous angle exclusion across the middle warp range

Consider the projected direction test in
[the curvature argument](bend_normal.md). Use the entire jet band
(1) there, **before** any condition on the normal. Write
\[
 y=(2\log g,P,D),\quad X=(0,1,2(1-g)),\quad
 \mu=\frac{\nabla F\cdot X}{|\nabla F|\,|X|},\qquad K=2gPD .
\]
The derivative at issue is at fixed \(g,S\), where
\(S=2(1-g)(P-g)-D=-G_{xx}(0)\).

**Computer-assisted theorem.** On every regular stable shot in this
jet band,
\[
                 g\le9/32\quad\text{or}\quad K\le21/512
                 \quad\Longrightarrow\quad \mu>1/4 .
\]
Thus the row \(1/16<\mu<.245,\ k>120\) cannot have a witness in
these ranges. This is a direct exclusion of the requisite angle.
It gives no estimate of the actual second fundamental form there.

For **all** regular stable shots, without any band restriction,
\[
              g\le9/32\quad\text{or}\quad K\le675/16384
              \quad\Longrightarrow\quad X\Phi>0 .
\]
Indeed any nonpositive derivative would satisfy the
[necessary conditions of the contact problem](slope_contact.md#7-inside-the-polynomial-band).
These imply the wider band (including the volume restriction
\(g^2P<7/128\)), and the [previous high-warp proof](below_warp.md) gives
the stronger angular bound for \(g\ge9/32\). At a nonconstant zero
the physical derivative
\(X\Phi\) has the sign of \(XF\). Constants have a separate strict
sign and the band contains none. Their initial value is the upper
homogeneous root \(g=m\), which is greater than \(.3335\) for
\(K<K_e\).

For fixed \(g\le9/32,S\ne0\) the [signed count](slope_degree.md)
is therefore the actual count with \(K\) free. For arbitrary
\(g,S\) there is at most one regular stable shot with
\(0<K\le675/16384\). For \(S\ne0\) this follows because
\(K\) increases strictly along the single admissible
[slope interval](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign),
so the cutoff gives an initial interval with only strictly upward
crossings. For \(S=0\) there is at most the constant solution.

## 1. Continuous coverage by first variations

Use the [previous angle proof](finite_angle.md) through \(g=1/16\).
The new calculation checks every tile with
\[
 2\le i\le8,\qquad 3\le j\le7,
 \quad 32g\in[i,i+1],\quad 16P\in[j,j+1]
\]
over \(-5/8192\le s=D-f_{ij}(g,P)\le 1/1024\).
Every tile meeting the band is covered, including the shared edges,
within this warp interval. The two extreme pressure tiles include
extra points outside the band. No component assumptions, approximate
graph inputs or restrictions on the sign of \(S\) enter the check.

The [driver](scale_angle.py) uses the four variations from the
[angle inequality](finite_angle.md#1-the-finite-test), with
the common Taylor model and the same interval conditions. A terminal
box must either contain no possible stable shot in the band or
pass the orientation tests in **all four** directions. They may pass
at different cuts. These inequalities imply
\(\mu>\sqrt{1-\mu^2}/\sqrt{15}\), hence the required strict sign.

The main obstacle was the heuristic guard that prevented cone
checks at strictly negative physical radial velocity for much of
the interval. It can be relaxed. All incoming rows for
\(d=\sqrt{3m-1}>.50\) permit negative canonical radial velocity,
as do the additional rows needed when \(d>.30\).
The last variant also allows \(d\le.30\), using the
[two original rows](../../../ALL_CONE.md), whose hypotheses
include the entire incoming interval \(-1<R<0\).
See [row A](../../../UNIFORM_MODE.md#1-three-incoming-cones),
[the half cone](../../../HALF_CONE.md),
[the four broader cones](../../../BROADER_CONE.md),
[the high cones](../../../HIGHER_CONE.md) and
[the quadratic cone](../../../QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test).
The [varying angular argument](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant)
already applies to each. The positive-end tests still impose their
own lower bound on the canonical radial variable. We simply try
the tests sooner. Every state and variation hypothesis of a
successful cone remains required.

| Solver | Tiles | Negative physical radial velocity test | Maximum step | Relative split parameter |
|---|---|---|---:|---:|
| B | \(i=2\) | \(d>.50\) | \(1/4\) | .02 |
| W | \(i=3,4\), and \(i=5,\ j=3,4,7\) | \(d>.50\) | \(3/8\) | .06 |
| Z | \((8,6)\) | \(d>0\) | \(3/8\) | .06 |
| X | Remaining tiles | \(d>.30\) | \(3/8\) | .06 |

In W, X and Z, the two equal convolutions of the physical variables
\(a_f B_f\) are computed once. The common initial cut guard is
tested before entering the loop over directions. The degree-12
step with its absolute series remainder is accepted only when
the same tail, rounding and inversion tests succeed. The larger
maximum step is exact binary and at most one. For the split
parameter \(c\), put \(h=\max(r_g,.72r_P)\) using the current
box radii. Split \(s\) when
\(r_s>\min(.15h,\max(ch,.12|s_{\rm center}|))\). Otherwise
split the coordinate selecting \(h\). This is only a choice of
subdivision order.

## 2. Lower angular bounds elsewhere

The following algebraic tests are independent of how many tiles
were checked by finite integration. Each bound is strict.

| Warp range | Minimum required \(K\) for the full band | Minimum required \(K\) for a nonpositive crossing |
|---|---:|---:|
| \(g\ge7/32\) | \(147/4096\) | \(77/2048\) |
| \(g\ge1/4\) | \(317/8192\) | \(161/4096\) |
| \(g\ge9/32\) | \(21/512\) | \(337/8192\) |
| \(g\ge5/16\) | \(175/4096\) | \(11/256\) |

Use exact rational arithmetic on each closed polynomial tile with
the indicated lower warp bound. In a subrectangle take
\(g\in[u,v],\ P\in[L,H]\) with radii \(r,t\). At the midpoint let
\(f=f_{ij}\) and use its two partials there. For the quadratic
terms \(h x^2+kxy+l y^2\) one has
\[
 D>d_0=f-|f_g|r-|f_P|t-|h|r^2-|k|rt-|l|t^2-\epsilon .
\]
Use \(\epsilon=5/8192\) in the band and \(1/2048\) for a
[nonpositive crossing](band_width.md#1-two-successive-enclosures).
Accept a positive lower bound from \(2uL d_0\) if it exceeds
the target. Otherwise discard rectangles violating the raw
\(g,P,P-g\) inequalities, or with
\[
            S<2(1-u)(H-u)-d_0\le-.205 .
\]
This uses \(P-g>0\). In the stronger test every candidate also has
\(P>5/16,\ P-g>1/32\) on these tiles, and \(P>3/8\) for \(i=10\)
by [the earlier pressure restrictions](band_ratio.md#2-the-pressure-and-warp-tiles).
On \(i=7,10\), [the prescribed ratio](band_ratio.md) implies
\(S>-g(1-g)/2\ge-v(1-v)/2\). Compare this with the same upper
bound on \(S\). All other subrectangles are bisected until the
checks succeed. Failure to finish rejects the claim.

## 3. Consequences for prescribed data

Every remaining nonpositive shot must satisfy
\[
 -.191<S<.139,\qquad \frac9{17}<\frac bg<\frac43,
 \qquad b=g+\frac S{2(1-g)} .
\]
Accordingly for every prescribed \(g,S\) violating either
restriction the signed count is the actual count, with the
separate constant rule at \(S=0\).

Indeed \(g>9/32\) and the previous pressure estimates leave just
\((i,j)=(9,5),(9,6),(9,7),(10,6),(10,7)\).
Put \(T=2(1-g)(P-g)-f_{ij}\). The checker verifies
\(T_g<0<T_P\) from the affine partials on each closed tile,
and uses \(|S-T|<1/2048\).
For the lower bound take the high warp and low pressure corner,
except on \((9,5)\) where \(P>g+1/32\). There the checker
verifies that \(T(g,g+1/32)\) increases, so take its value
at \(g=9/32\). For the upper bound take low warp and high
pressure. Use [the pressure refinement](band_pressure.md)
at \(j=7\) to reduce the high pressure to \(15/32\) for
\(g\le19/64\) or \(g\ge5/16\). This gives two comparisons
on \((9,7)\), including the one at \((19/64,1/2)\).
The same endpoint tests give
\(-16g(1-g)/17<S<2g(1-g)/3\), by using the smallest
\(g(1-g)\) on each tested subrectangle. These are precisely
the stated ratio bounds.

## 4. Replay

From the problem directory with Python 3.9+ and the project's
C++20 compiler settings, run

~~~sh
python3 -B research/detached/general/scale_angle.py --algebra
python3 -B research/detached/general/scale_angle.py --jobs 4
~~~

Use `--source B`, `--source W`, `--source X` or `--source Z` for generated
code, or `--warp 5` to replay one warp tile index. In the
[root table](scale_angle.tsv), mode zero means a whole tile.
A positive mode runs one of sixteen equal warp subintervals in
that tile. In B use this split for \(j=4,5\), in W for
\(j=4,5,6\), and in X and Z for \(j\ne3\). These partitions affect
the work totals.

| \(i\) | Roots | Nodes | Four positive tests | Exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 35 | 478,677 | 117,650 | 121,706 | 22,932,287 | 20 |
| 3 | 50 | 312,116 | 70,652 | 85,431 | 11,464,006 | 18 |
| 4 | 50 | 277,874 | 69,892 | 69,070 | 11,102,168 | 17 |
| 5 | 50 | 320,828 | 61,793 | 98,646 | 14,240,232 | 20 |
| 6 | 65 | 541,211 | 71,029 | 199,609 | 26,040,982 | 23 |
| 7 | 65 | 722,379 | 77,854 | 283,368 | 36,009,282 | 23 |
| 8 | 65 | 1,409,271 | 100,421 | 604,247 | 75,209,490 | 26 |
| Total | 380 | 4,062,356 | 569,291 | 1,462,077 | 196,998,447 | 26 |

The rational-only option checks the polynomial inequalities,
work-log structure and source hashes. It does not run the interval
integration. The reported cover combines completed batches of the four
hash-checked solvers. A trial of W on \((5,5)\) was interrupted
after the negative radial guard caused a slowdown. X checks the
whole tile independently. The X variant exceeded its node limit
on four roots of \((8,6)\). Z checks all sixteen subdivisions
of that tile independently. No interrupted or unsuccessful root
is included. The [upper warp calculation](scale_upper.md) completes the
interior. The proof is computer-assisted outside Lean.
