# A wider exclusion for the projected stationary set

Take a nonconstant regular stable shot with unit inward slope, as in
[the projected test](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole).
Use
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 D=G_{xx}(0)+2(1-g)(P-g)=K/(2gP),\\
 B=g^2P,\quad U=\log B,\quad h=-\tfrac12\log P,\quad
 X=\sqrt{2m(1-m)/P},\\
 t=B/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V ,
 \end{gathered}
\]
where \(\widehat g\) denotes the affine jet at the same \(K,B\).
Here \(0<t<1\).

**Computer-assisted theorem.** At every \(0<K<32/729\),
\[
 \boxed{\quad V\le6z\quad\text{or}\quad c\ge11/32\quad
 \text{or}\quad c\le-23/64
 \ \Longrightarrow\ \Phi_U+(c+h_{\rm aff}'(U))\Phi_h\ne0.\quad}       \tag{1}
\]
Moreover, for \(K\ge2^{-61}\) the same conclusion holds for
**every** \(|c|\ge11/32\). For \(K<2^{-61}\) the extra interval
\(-23/64<c\le-11/32\) is also covered if \(t\ge81/2^{32}\).

Consequently there is exactly one simple shot for each prescribed
signed direction on either ray in (1), and on both rays
\(|c|\ge11/32\) when \(K\ge2^{-61}\). No choice of component
enters the tests. This is a result about the limiting stable section,
outside Lean. It leaves an open region and gives no new count at a
fixed value of \(t\).

## 1. The cover

It suffices to take \(V\ge5z,\ |c|\le1/2\) by
[the previous interior theorem](COMPACT_FLOW.md) and
\(z>(441/4096)^2\) by [the preceding strip](NEXT_STRIP.md).
In particular \(m>86/256\). We do not need the newer tapered strip
for (1). Use the [jet bound](TRIJET.md) \(P<11/4\) and
[the affine estimate](COMPACT_FLOW.md#1-reduction-to-bounded-charts)
\[
 X^2>16/99,\qquad |\log X+cV|\le V/6,\qquad
 g=mX\sqrt t,\qquad D=2m(1-m)(1-2m)X/\sqrt t .               \tag{2}
\]
All grid intervals are closed. The table gives sufficient domains
for the [five calculations](deep_flow.py) in this note. Each row
also uses the above restrictions.

| Calculation | \(V\) | \(t\) | Additional conditions |
|---|---|---|---|
| Band | \([5z,6z]\) | \([1/16,1]\) | \(m\le15/32\) or \(X\le2\) |
| Axis | \([5z,6z]\) | \([1/64,1/16]\) | \(X\le2\) |
| Positive | \([6z,\infty)\) | \([1/8,1]\) | \(c\ge11/32\) |
| Corner | \([6z,\infty)\) | \([2^{-16},1/8]\) | \(c\ge11/32\) |
| Negative | \([6z,\infty)\) | \([1/8,1]\) | \(c\le-11/32\) |

Two more cases are covered by the [regularized physical flow](NEGATIVE_JETS.md).
Its **band** covers \(5z\le V\le6z,\ m\ge15/32,\ X\ge2\).
Its **exterior**, including the extension in §6, covers
\(V\ge6z,\ t\le1/8,\ c\le-23/64\).
At \(t\ge1/8\) the negative row in the table also excludes the
additional interval \(-23/64<c\le-11/32\).
At \(t\le1/8\), §7 of the regularized proof treats this interval
whenever \(E=(P+D)/g\ge2^{-30}\). Indeed, with \(\ell=P/g\),
\[
 K=2g^3\ell(E-\ell)\le g^3E^2/2,\qquad
 t=g^3\ell/A\le81E/4.
\]
Thus any missed stationary point in this extra interval would require
**both** \(K<2^{-61}\) and \(t<81/2^{32}\). At such small \(K\)
the conditional result for \(t\) alone gives no full count.

To check that nothing is lost, consider the following bounds.

* For \(V\le6z\), \(t\ge e^{-3}>1/64\). If \(m\le15/32\),
  then \(V\le39/16,\ t>1/16\) and \(X\le e^{13/8}<86/16\).
  For \(m\ge15/32\) and \(X\le2\) we can use either the band or
  the axis row according to \(t\).
* For \(t\ge1/8\) one has \(X\le t^{-2/3}\le4\). If also
  \(V\ge6z\), then \(6(3m-1)\le\log 8<6(3\cdot115/256-1)\).
  Negative directions in the table require \(X\ge1\).
* For \(c\ge11/32\), (2) gives \(X\le t^{11/32-1/6}<t^{1/12}\).
  Hence \(t>(16/99)^6>2^{-16}\). In particular \(X<1\).

The band and axis programs also test some positive directions past
\(6z\). We use only the rows in the table.

### Grids in \(X,t,m\)

Take \(X\in[i,i+1]/16\), \(m\in[n,n+1]/256\), except that
\(n=85\) denotes the extra interval \([687.96875,688]/2048\).
For the \(t\) coordinate take \(1-[2,4]2^{j-15}\) at small \(j\)
and \([j-100,j-99]/32\) at \(j\ge100\).

| Calculation | \(n\) | \(j\) | \(i\) |
|---|---|---|---|
| Band | 85–119 | 7–11 and 102–123 | 6–85 |
| Band | 120–127 | 7–11 and 102–123 | 6–31 |
| Positive | 86–114 | 9–11 and 104–123 | 6–15 |
| Negative | 86–114 | 9–11 and 104–123 | 16–63 |

The upper \(t\) endpoints suffice since
\(-\log(1-1/128)<1/127<5(441/4096)^2\) and
\(-\log(1-1/32)<1/31<6(441/4096)^2\).

### Grids in \(P,g,D\)

The new chart uses \([n,n+1]/8,\ [i,i+1]/64,\ [j,j+1]/8\)
in these three coordinates respectively.

| Calculation | \(n\) | \(i\) | \(j\) |
|---|---|---|---|
| Axis | 0–21 | 0–15 | 0–23 |
| Corner | 3–21 | 0–11 | 0–9 |

In the axis row \(P\ge1/9,\ g\le1/4\). Also \(D\le64/27<3\)
by (2), since \(2m(1-m)(1-2m)\le4/27\).
In the corner \(P>4/9,\ g<\sqrt{1/8}/2<12/64\).
The positive sign test below implies \(D<2Pt^{3c}\) at the
actual direction if \(c>0\), by using \(r=t^c\).
Thus \(D<(11/2)t^{3/4}<10/8\) throughout that row.
The volume bounds used for early pruning follow from
\(4/81\le A\le1/8\). They are
\[
 .00077<B\le1/128 \quad\text{and}\quad
 .00000075<B\le1/64
\]
respectively. The angular inversion uses 16 bisections of
\([86/256,1/2]\) for \(8m^3(1-m)^2(1-2m)=2gPD\).
The left side is decreasing. Separate lower and upper bisections
use interval sign tests, keeping the uncertainty between them.
Since \(A\) is increasing, we evaluate it at the bracket endpoints.

## 2. Detecting the fixed-direction tangent

The affine polynomial
\[
 F(v)=4(1-v)B(B-v^3)-Kv^3
\]
is positive below \(H=\widehat g\) and negative above \(H\) in
\((0,1)\). For \(r=t^a,\ a>0\), the
[polynomial sign tests](COMPACT_FLOW.md#2-cover-and-cuts) require
\[
 \begin{array}{ll}
 c\ge a:&g<r,\quad 2(r-g)(Pr^3-g)-Dr\ge0,\\
 c\le-a:&2(1-gr)(P-gr^3)-Dr^3\le0.
 \end{array}                                                     \tag{3}
\]
For \(c\le a\) the first polynomial must be nonpositive if
\(g<r\). For \(c\ge-a\) the second must be nonnegative.
Use dyadic powers by repeated square roots and never discard a box
on an undecided sign. At \(a=11/32\) the factors are
\(t^{1/4},t^{1/16},t^{1/32}\).

Put
\[
 T=H^3/B,\qquad
 \chi=\frac{d\log H}{dU}=\frac{2-T}{3+H(1-T)/(1-H)} .
\]
This follows by differentiating \(F(H)=0\) at fixed \(K\).
In particular \(H\le m\) by comparison with \(t=1\).
We enclose this exact derivative at each box, reducing the error
in the previous Taylor bound for the affine displacement.

In the first chart take \(k=H/m,\ L_0=2-2m,\ J_0=2-4m\).
Use 19 bisections on \([0,1]\) for the sign of
\[
 4(1-mk)(L_0t-k^3)-L_0J_0 k^3/t ,
 \qquad T=(1+L_0J_0/(4t(1-H)))^{-1}.
\]
Since \(c=1/2+\log(k/X)/V\), the tangent for \(\delta t=1\)
at constant \(K,c\) is
\[
 \delta X=X\big(\chi+\log(k/X)/V\big)/t,\qquad \delta m=0 .
\]
This is the desired tangent multiplied by \(1/t\).
Use the [sheared inputs, axis series and propagation](COMPACT_FLOW.md#3-keeping-the-derivative-bound-on-narrow-boxes)
of the compact proof with this derivative, subtracting the shear
coefficient of \(t\) from the first slope.

In the second chart use 20 bisections on \([0,1/2]\) for the sign of
\[
 2(1-H)g(g^2P-H^3)-DH^3=F(H)/(2gP),\quad
 T=(1+D/(2g(1-H)))^{-1}.
\]
For \(\delta U=1,\ \delta c=\delta K=0,\ S=\chi+c\), one gets
\[
 \delta g=gS,\qquad \delta P=P(1-2S),\qquad \delta D=D(S-1).         \tag{4}
\]
Indeed \(\delta\log g=S\) and the other entries follow from
\(B=g^2P,\ K=2gPD\). Then \(\delta h=S-1/2=c+h'_{\rm aff}(U)\).

The [cover code](deep_jets.cpp) inherits three input slots named
G, L, J. They now hold \(y,g,D\), with
\(y=P-\alpha(g-g_*)-\beta(D-D_*)\). At most once per subdivision
path a box may change its coordinates using constant binary64
coefficients. The old \(P\) center is retained for \(y\), and
\(g_*,D_*\) are the other centers. An interval assertion checks
that the new radius covers
\(r_P+|\alpha|r_g+|\beta|r_D\) before the children are tested.
The tangent uses \(\delta y=\delta P-\alpha\delta g-\beta\delta D\).
All three slopes are included in the derivative error.

## 3. Starting the flow in the second chart

The purpose of the [new initial series](deep_axis.cpp) is to retain
cancellation when \(g\) is small. In particular the series recursion
uses neither \(P/g\) nor \(D/P\). Put
\(F_1=G_x,\ Y=G_{xx},\ W=G_{xxx}/G\) and expand at the axis
in \(x/x_*\) with \(x_*=1/8\). Use
\[
 Y_x=GW,\qquad QW_x+3Q_xW=-10Y,\qquad Q_{xx}=6G-2 .
\]
The initial terms are
\(G(0)=g,\ F_1(0)=P-2g(1-g),\ Y(0)=D-2(1-g)(P-g)\),
\(Q(0)=0,\ Q_x(0)=1\).
Apply the [regular recursion and tail inequalities](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
with scale \(r=1\), through degree \(N=18\) for \(Y,W\),
\(N+2\) for \(G\), and \(N+3\) for \(Q/x\). The recurrence follows
directly from those equations with the above initial terms.
In place of the mixed derivative norm there, use the submultiplicative
norm
\[
                   |v|+2^{-12}|\delta v|
\]
at each input with (4). Quadratic Taylor models in the three
coordinates bound the suprema of the value and derivative terms
separately. The tail calculation sums these upper bounds.

In detail, let \(y_*,w_*,g_*,q_*\) bound the sums of the norms in the
four omitted tails. With the known convolution sums \(R_1,R_2\) and
weighted sum \(\bar Q\) defined in the cited recursion, test
\[
 \begin{aligned}
 y_*&\ge x_*(R_1+\bar G w_*+g_*(\bar W+w_*))/(N+1),\\
 g_*&\ge x_*^2 y_*/((N+2)(N+3)),\\
 q_*&\ge 6x_*g_*/((N+4)(N+5)),\\
 w_*&\ge R_2+10y_* /(N+4)+\bar Q w_*+3q_*(\bar W+w_*).
 \end{aligned}
\]
As in that proof these comparisons bound every finite partial tail
by induction. The derivative in \(x\) cancels a denominator in the
recursion for \(G\) and \(Q/x\). The tails for \(F_1,Q_x\) are thus
bounded by \((N+3)g_*/x_*\) and \((N+5)q_*\), respectively, using
the displayed choices with the first omitted indices. Each norm bound
adds its own amount to the state radius and 4096 times that amount
to the variation radius.

At the cut, reusing \(B\) for the running volume, set
\[
 \begin{aligned}
 L&=2-2G+\big[Q_xF_1+Q(Y-F_1^2/G)\big]/G,\qquad B=G^3 L,\\
 B_x&=(4-2G)G^2 F_1+2Q_xG^2Y+G^3QW+Q_xGF_1^2-QF_1^3,\\
 s&=\sqrt{Q/2},\qquad R=Q_x/(4s),\qquad p=sB_x/B,\\
 H_{\rm ph}&=p-3sF_1/G,\qquad J=K/(B L).
 \end{aligned}
\]
The polynomial for \(B_x\) follows by differentiation.
The [three-jet flow](TRIJET.md#2-a-second-chart-for-the-variation)
can now start from \((R,p,L,H_{\rm ph},J)\), including its full
variation. Taking the first cut at fixed \(x_*\) can add a multiple
of the flow vector to a fixed-time variation. This vector is tangent
to the stable set, so the transversality test is unchanged.

For inverse and square root on positive intervals let \(v_0\)
be the stored center, \(\rho\) an upper bound for \(|v-v_0|\),
and \(w\) one for \(|\delta v|\). Use the quadratic Taylor
polynomial with interval coefficients and enlarge its errors by
\[
 \frac{\rho^3}{6}|f'''(v_0-\rho)|,\qquad
 \frac{\rho^2 w}{2}|f'''(v_0-\rho)|.
\]
These follow from the remainders for \(f\) and \(f'\), since
\(|f'''|\) decreases. A failed positivity or convergence check
cannot certify a leaf.

## 4. Verification and scope

Use the [physical constraints and transport](UNIFORM_FLOW.md#2-transport-of-the-variation)
and the earlier end cones. In the second chart use only the
[positive-end tests](MID_CONE.md) from the three-jet solver.
The [rounding assumptions](TRIJET.md#3-arithmetic-and-replay)
apply to the new series too. The largest signed series sums use
at most 22 terms or 18 convolution pairs in a single accumulator.
Even counting two coefficient updates for each quadratic product
and the final scaling gives fewer than 130 rounded operations along
a signed path. The charge \(2^{-44}\) times the absolute majorant
covers these and the rounding of the rational scalings.
For the positive tail comparisons each sum has at most 22 entries,
and the accumulated product paths use fewer than 4096 operations
before widening by \(1+2^{-38}\) with an additive underflow guard.
The guesses for the tails are immaterial until the final inequalities
are checked. All bisections use signed interval evaluations and exact
dyadic trial points.

The [replay summary](deep_flow_replay.txt) includes the source
digests, counts and the digest of the [tile log](deep_flow_tiles.txt).
Use Python 3 with SymPy and Clang C++20. The first four commands
recompute inequalities. The last checks the algebra, the grids and
the recorded counts only.

~~~sh
python3 -B deep_flow.py --jobs 8
python3 -B negative_jets.py --jobs 5
python3 -B narrow_jets.py --jobs 6
python3 -B cutoff_jets.py --jobs 7
python3 -B verify_deep_flow.py
~~~

Earlier exploratory runs at smaller direction thresholds ran into
subdivision or precision limits. In a preliminary version of the
second chart the shear enlargement used the radius of \(g\) in
place of that of \(P\). We discarded those runs, fixed the radius
and reran both grids with the enclosure assertion in §2.
The source of every program used for the five grids matches the
corresponding generated source byte for byte.

Each included tile finished without hitting the work or depth limit.
Every terminal input was excluded by necessary conditions or its
variation was proved transverse. The verified cover proves (1).
At fixed \(K\), [properness and continuation](TUBE.md#6-from-the-derivative-to-connectivity)
then give local constancy of the counts along the stated rays,
including their finite endpoints. The count is one at large
magnitude by the graph at the homogeneous end. For the negative
ray use the extension to \(-11/32\) only when the entire range
of volumes is covered.

The [scaled small-mode proof](SCALED_MODE.md) separately requires
\(|c|V>z^3/3\,000\,000\) for a stationary point. The
[combined restrictions](CONNECTIVITY.md#what-remains-at-intermediate-angles)
apply even to a component invisible to continuation from Kerr.
They do not rule out every stationary point. Even a stationary
point would by itself be insufficient to establish detachment.

The [volume calculation](VOLUME_CUT.md) extends (1) to \(V\le7z\)
and positive directions \(c\ge1/4\), with additional negative ranges.
The [quadratic estimate](QUADRATIC_MODE.md) improves the cubic bound
above. The [six-z strip](SIX_STRIP.md) uses (1) directly.
