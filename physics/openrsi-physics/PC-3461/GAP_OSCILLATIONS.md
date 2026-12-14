# Counting the oscillations of the angular gap

Use the ordered, unit-length normalization and all notation
of [the slope sum theorem](SLOPE_SUM.md). Fix **one**
\(0<K<32/729\). For each sign separately put
\[
    u=Nd-|r|,\qquad Y_n=\frac{\delta}{N\varepsilon},\qquad
    d=\pi\gamma/\omega,\quad N=n+1,\quad\varepsilon=e^{-Nd}.
\]
The known attached arc includes \(u\ge H\) for any sufficiently
large fixed \(H\). The two pieces with \(u<H\) are called the
extremes and may include additional components.

**Theorem.** There are two constants \(0<p_-<p_+\) depending
on \(K\), specified in §1, with the following properties.

1. On the attached arc \(u\ge H\), the projection to the gap
   has
   \[
                   \frac{2}{d}\log N+O(1)
   \]
   stationary points per sign. All but \(O(1)\) are ordinary
   folds. Only the one near \(r=0\) can be a global maximum.
2. For a fixed \(p_-<y<p_+\), the equation
   \(\delta=yN\varepsilon\) has
   \((2/d)\log N+O(1)\) solutions of each sign on this arc.
   For fixed \(y>0\) strictly outside the closed interval the
   number there is \(O(1)\). Here \(H\) may be taken sufficiently
   large depending on \(y\).
3. The counts of parts 1 and 2 also hold on the **entire**
   signed fiber. At either extreme the contribution to every
   level count is \(O(1)\), even for varying targets. In fact
   \[
    \boxed{\displaystyle
     \max_{g>0}\#\{\text{profiles of this sign with }\delta=g\}
                        =\frac{2}{d(K)}\log N+O_J(1) .}
   \]
   This last result is uniform on each compact interior band \(J\).
4. With an at most countable exclusion of \(y\)'s, §4 gives an
   eventual integer count away from finitely many phases of
   \(\log N\) modulo \(2d\), using a
   [finite test on stable half-lines](GAP_EXTREMES.md) and one
   model function.

In particular there are prescribed values of the angular gap
with unbounded multiplicity on a **single attached component**.
The result separates this effect from extra components. It
gives no example of detachment. All cutoffs are existential.
The projection in the theorem is taken at fixed \(K\). A fold
here means a nondegenerate stationary point of the gap on the
regular fixed-level curve, not a critical point of \(K\).

## 1. An explicit limiting periodic function

Take \(r\ge0\) first. In the angle variables of
[the slope sum formula](SLOPE_SUM.md#3-the-leading-term-in-the-sum),
define \(\theta\) modulo \(\pi\) by
\[
        \Xi(\theta)=k u\pmod {2\pi},\qquad
        k=\omega/\gamma,\qquad \Xi(\theta)=\psi(\theta)-\psi(-\theta).
\]
This is single valued modulo \(\pi\) since \(\Xi'>0\) and the
increment over \(\pi\) is \(2\pi\). Indeed \(kr=N\pi-ku\)
and \(j_R-j_L=N-2j_L\), so this is precisely the angle
\(\theta_0\) in that proof. Set
\[
 \begin{gathered}
 b=\rho\sin 2t(\theta),\qquad
 A=\exp((\psi(\theta)+\psi(-\theta))/k),\\
 F(u)=-D_s(s_0,1)L(K) A(1-b),\qquad
 a=-4D_z(s_0,1)>0 .
 \end{gathered}
\]
The constants \(D_s<0\) and \(L>0\) are given there. In
particular \(F>0\). The function is the same on the negative
side by reflection, irrespective of the change of sign label.
It is analytic of period \(2d\). Put
\(p_-=\min F,\ p_+=\max F\).

In each period there is exactly one nondegenerate maximum
and one nondegenerate minimum. To see this put
\(D_*=\sqrt{1-\rho^2}/k\) and \(x=2t(\theta)\). Then
\[
 \frac{du}{dx}=\frac{D_*}{1-b^2},\qquad
 \frac{d\log A}{du}=b,\qquad
 \frac{d\log F}{du}
       =\rho\left(\sin x-\frac{(1+\rho\sin x)\cos x}{D_*}\right).
\]
These follow by differentiating the phase equations.
Here \(0<|\rho|=\operatorname{sech}(\pi k)<1\).
There is no stationary point at a zero of \(\sin x\).
Between successive such zeros the equation
\(\cot x+\rho\cos x=D_*\) has exactly one root with nonzero
derivative, since \(-\csc^2 x-\rho\sin x<0\).

## 2. Where the oscillations occur

Throughout the range \(u\to\infty,\ u\le\log N+C\), for any
fixed \(C\), we have
\[
                 Y_n=F(u)+a e^u/N+o(1).                         \tag{1}
\]
The errors tend to zero with any fixed number of \(u\)
derivatives along these sequences. Indeed \(1-z=O(N\varepsilon)\),
\(|r|/(Nd)=1+O((\log N)/N)\) and
\(\delta_0(r)=a e^{-|r|}+O(e^{-2|r|})\).
Apply [formula (6)](SLOPE_SUM.md#4-the-extremes-and-the-maximum).
The factor \(1-b\) in \(F\) comes from differentiating the
angle with \(r\) held fixed. Dropping that term would change
both the oscillation and its size.

Choose \(H,C\) large. On
\[
                     H\le u\le\log N-C                           \tag{2}
\]
the \(C^2\) distance of \(Y_n\) from \(F\) can be made as
small as desired, uniformly for all sufficiently large \(n\),
by increasing \(H,C\). For the remainder in (1) this follows
by contradiction along sequences \(H,n\to\infty\).
Choose the tolerance below the margins for the two simple
extrema in each period, using disjoint neighborhoods with
second derivative bounded away from zero, and first derivative
bounded away from zero on the complement. There are two
ordinary folds per full period cut at regular phases. For
\(p_-<y<p_+\) the same argument for simple roots of \(F-y\)
gives two hits per period after adjusting the cuts. Outside
\([p_-,p_+]\) there are none in (2) for sufficiently small
tolerance. Partial periods cost \(O(1)\). The interval has
length \(\log N+O(1)\), and there are two ends.

In the remaining transition \(|u-\log N|\le C\) both counts
are \(O(1)\). If this failed, take a subsequence on which
\(\log N\) tends modulo \(2d\) to \(\sigma\).
In \(v=u-\log N\) the functions converge with every fixed
number of derivatives on slightly enlarged compact intervals to
\[
                       F(v+\sigma)+a e^v.                        \tag{3}
\]
This is real analytic and nonconstant, since its periodic
summand is bounded on the line and the exponential is not.
Neither the derivative nor the difference from \(y\) vanishes
identically. Near each of its finitely many zeros the function
being tested has a nonvanishing derivative of some finite order,
and so do the approximants. Rolle's theorem bounds the number
of zeros there, and compactness excludes others. This proves
the assertion also when a limiting zero is multiple.

For \(u\ge\log N+C\) take \(C\) sufficiently large. Section 4
of the slope sum proof gives just the single stationary point
near \(r=0\). The value at the two cuts exceeds \(y\) in
normalized units by (1) on choosing \(C\) large, so there are
no hits here. This proves parts 1 and 2.

## 3. The entire fiber and the maximum count

Fix \(H_0,C_0\) once and for all, large enough for the
stationary-point assertion in (2). The counts of part 2 for
any individual \(y\) hold on \(u\ge H_0\). Indeed, increasing
\(H_0\) to a fixed \(H(y)\) only removes a bounded interval
with a bounded number of intervals of monotonicity.
The [uniform extreme bound](GAP_UNIFORM.md) at fixed \(K\)
gives \(O(1)\) stationary points and \(O(1)\) hits at **any**
level in the omitted extremes, proving the full-fiber counts.
The number of hits on the central arc is at most one plus
the number of its stationary points, by Rolle's theorem.
Part 2 gives the matching lower bound on the maximum count.

### Uniformity of the maximum over compact bands

Here the level \(K\) may vary in a closed band
\(J\subset(0,32/729)\). We claim that the **hit bound** on
the two extremes is still \(O_J(1)\), including at varying
critical values of \(K\). In particular this argument does
not presume that these varying fibers are regular circles.

Otherwise take a sequence of orders tending to infinity and
levels \(K_j\to K_\infty\in J\), with unbounded counts at prescribed
normalized gaps \(y_j\) in one extreme. By reflection we may use
the positive extreme. The \(y_j\) are bounded by the one-sided
estimate and we pass to a limit \(y_*\). The initial data lie
in a fixed compact set by [the band construction](TAIL_BANDS.md).
By successively restricting to smaller closed balls and passing
to subsequences, we may take unboundedly many distinct input
points all tending to one limiting input \(A_*\). This input
lies on the regular-axis stable locus at \(K_\infty\), away from
the missing double end.

Use the complex coordinates \((U,h)\) centered at \(A_*\)
of [the complex matching argument](GAP_UNIFORM.md#1-the-complex-matching-family),
writing \(U\) for its variable \(u\) to distinguish it
from \(Nd-|r|\). Use a subscript \(j\) for order-dependent
quantities, including the gap \(F_j=Y_{n_j}\) and the exact
test \(g_j=\Phi(K_j,\cdot)/c_{n_j}(K_j,\cdot)\) at the level
\(-\varepsilon_j\). The holomorphic bounds and convergence in
§§1–2 of that argument apply on a common small polydisk:

* The band estimates for real parameters, including the divided
  vector and the solved length correction, are uniform on
  slightly smaller neighborhoods. Use the real \(K_j\) for the
  weights in each complex data disk. The decay rates are bounded
  below, and real convergence plus the common holomorphic bounds
  gives local uniform complex convergence to the data at \(K_\infty\).
* For the bound keeping \(k_R\) close to \(\gamma(K_\infty)^2\)
  one needs only the real exact profiles tending to \(A_*\)
  along this sequence. The length and slope bounds are uniform
  on a smaller disk. No approximation with \(K\) frozen is
  required.
* The contour estimates there have uniform constants by the same
  positive lower bounds and regular finite pieces. For convergence
  of the rotating squared norm one takes a fixed late cut first.
  Its convergence follows from the mixed boundary estimates and
  normal families. The remaining error goes to zero uniformly as
  the cut goes to infinity by the common decay rate.

Thus on complex matching roots \(F_j\) tends to the corresponding
analytic observable \(F_*\) at the limit parameter, evaluated at
the same inputs. Off the matching equation only holomorphy of
\(F_j\) is needed.

By [the absence of horizontal intervals](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
at \(K_\infty\), the limiting test has finite order in \(h\) at
\(U=0\). Prepare \(g_j+\varepsilon_j\) in \(h\) on a fixed
disk as in [the product proof](GAP_UNIFORM.md#4-bounding-stationary-points-by-a-product-on-a-disk).
The monic polynomials \(P_j\) have common bounded degree and
converge to the polynomial \(P_*\) of the limiting test.
Now take the holomorphic products
\[
         \prod_{P_j(U,h)=0}\big(F_j(U,h)-y_j\big)
\]
with multiplicities. On a small circle about zero in the
\(U\) disk these converge uniformly to the analogous limiting
product, by convergence on the roots and continuity of root
multisets. This limiting product is not identically zero.
Indeed on the punctured disk every distinct limiting graph
has nonzero derivative of the gap observable in \(U\) by
[the complex flux identity](GAP_UNIFORM.md#3-the-derivative-on-every-complex-branch).
That identity needs only a stable shot at the center,
including for branches without real arcs. Choose the circle
to avoid the isolated zeros of the product. Winding bounds
the number of zeros inside, and each gives at most the fixed
polynomial degree many \(h\)'s. This contradicts the
unbounded counts near \(A_*\). This product uses no
normalization by a discriminant of changing multiplicity.

Finally, the central estimates for the number of stationary
points and for the number of hits at \(y=(p_-+p_+)/2\)
are uniform on the band. The nonzero oscillation, period,
extremum curvature and transverse crossing margins are locally
bounded away from zero by §1, hence uniformly by compactness.
In (3) take convergent subsequences of \(K\) and of
\((\log N)/(2d(K))\) modulo one. The argument by finitely
many derivatives works unchanged. This proves the stated
uniform maximum count. We use the full-fiber **stationary**
bound only with \(K\) fixed.

## 4. A more precise count away from transition phases

For the following integer rule exclude a possibly **countable**
set of \(y\)'s. Use cuts \(H_j=H_0+2dj\), \(j\ge1\). Exclude
\(p_-,p_+,F(H_0)\) and the union of the finite exceptional
sets for the two extremes at these cuts. For any remaining
fixed \(y>0\), choose \(H=H_j\) sufficiently large depending
on \(y\). Write \(E_n(y,H)\) for the sum of the counts of
the two extremes from the finite test, changing the sign
label on reflection by \((-1)^N\). It depends on the order
only through parity. Define the finite set of phases, taken
modulo \(2d\),
\[
 \Sigma_y=\left\{ q-\log\!\left(\frac{y-F(q)}a\right):
       0\le q<2d,\quad F(q)<y,\quad F(q)-F'(q)=y\right\}.
\]
It is finite because a nonconstant periodic \(F\) cannot
satisfy \(F-F'=y\) identically. For any fixed positive
distance from \(\Sigma_y\), all sufficiently large orders
with \(\log N\) at least this far from \(\Sigma_y\) have the
following **exact** number of ordered solutions per specified
sign:
\[
 \boxed{\displaystyle
 E_n(y,H)+2\,\#\{u\ge H:\ F(u)+a e^u/N=y\}.}                    \tag{4}
\]
If \(\Sigma_y\) is empty the restriction on orders is vacuous.
Here the cut \(H\) can be chosen independently of that distance.

To prove (4), the model roots in (2) are simple and stable
under the small \(C^1\) errors there. More explicitly choose
fixed disjoint neighborhoods of the roots of \(F-y\) modulo
its period, away from the phase of \(H\). If there are no
roots, use the positive lower bound on \(|F-y|\) instead.
End this part at a cut of the same phase as \(H\) in
\([\log N-C-2d,\log N-C]\). Both actual projections and
the model have exactly the same count on every complete
period up to that cut. For large \(C\) no hit occurs at either
cut. This choice needs only the margins for \(F-y\).

Above this cut and through \(\log N+C\), apply (3) on the
enlarged interval in \(v\), taking subsequences if needed.
Multiple roots at level \(y\) in (3) require exactly a phase
in \(\Sigma_y\), by eliminating \(a e^v\). Hence every limiting
hit is simple, and both the actual and model functions give
the same count by \(C^1\) convergence. At the moving lower
cut the uniform nonzero margin just proved persists, and at
the upper cut the values exceed \(y\). There are no higher
hits in either problem. This proves the rule. It uses the
same model on both sides, with the actual sign labels retained
in the two extreme counts. It does not handle orders approaching
a multiple-root phase arbitrarily closely.

The [algebra checks](verify_slope_sum.py) verify the differential
identities. The analytic conclusions use the written estimates
and are outside Lean.
