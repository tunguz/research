# A compact test for uniqueness and a necessary triple contact

Work on the regular half-lines tending to \(E_+\), with angular
constant free in \(0,32/729\). Prescribe \(g=G(0)\) and
\(S=-G_{xx}(0)\), using \(Q_x(0)=1\). The shooting variable is
\(P=G_x(0)+2g(1-g)\), and
\[
 D=2(1-g)(P-g)-S,\qquad K=2gPD,\qquad
 X=\partial_P+2(1-g)\partial_D
\]
in raw jets. In coordinates \((g,S,P)\) the same \(X\) is simply
\(\partial_P\). Use the analytic residual \(F=V-V_*(K,c)\) from
[the two-point theorem](halfline_order.md). We exclude \(S=0\)
when using these coordinates, since the only stable solutions there
are constant and the strict derivative sign is known.

**Theorem.** The following conditions are equivalent over the entire
positive angular range.

1. Every prescribed pair \((g,S)\) has at most one stable half-line.
2. Every pair has at most **two**.
3. There is a uniform \(\delta>0\) such that no pair has three distinct
   solutions in any interval of \(K\) of length \(\delta\).

In fact a failure produces, for **one sign of the curvature**, at
least two distinct interior shots with
\[
                 F=XF=X^2F=0,\qquad X^3F\ge0.                    \tag{1}
\]
At each of these shots the first nonzero slope derivative is of
**odd order at least three and positive**. In every neighborhood of
each shot, an open set of nearby prescribed pairs has at least three
distinct stable solutions in that neighborhood. All three slopes
and angular constants can be arbitrarily close together.

There is also a stronger test for the strict inequality.
If \(XF\) ever vanishes on the stable surface, (1) holds somewhere
on that surface, even if uniqueness is true. Consequently ruling
out simultaneous first and second derivative zeros with nonnegative
third derivative suffices for strict positivity everywhere. These
derivatives can equally be taken on a local late-cut residual
\(\Phi\), since \(\Phi\) is a smooth positive multiple of \(F\)
locally. The conditions in (1) alone do not imply nonuniqueness.

The [upper angular estimate](contact_upper.md),
[three vertex estimates and large warp proof](contact_interval.md)
and [small-curvature estimate](contact_small.md) rule out (1)
directly by strict positivity. [Section 7](#7-inside-the-polynomial-band)
locates the polynomial band. [Section 10](#10-completing-the-angle-test)
excludes its entire interior by first variations.
The [curvature test](contact_geometry.md) gives a second necessary
system. The [integral formulas](contact_integral.md) evaluate both
systems using only first variations. [Section 8](#8-a-signed-upper-bound-from-first-variations)
combines the new signed curvature thresholds with explicit estimates
for those integrals. These arguments include
computer-assisted estimates outside Lean.

## 1. Compactness and a uniform finite bound

In each sign the stable surface is the single analytic graph
\(V=V_*(K,c)\), \(\pm c>0\), by the
[signed projection](../../../FULL_PROJECTION.md). Put
\[
  Y=\frac{X}{2g[D+2(1-g)P]},\qquad H=(YF)|_{F=0}.
\]
Thus \(YK=1\), and \(H\) has the sign of \(X\Phi\). The set
\(C=\{H\le0\}\) is **compact in the open chart**. Indeed the
[lower angular strip](interior_axis.md) and
[upper angular strip](contact_upper.md)
bound \(K\) away from both ends. The
[small-curvature theorem](interior_curvature.md)
bounds \(|S|\) away from zero. On the resulting angular band
[stable compactness](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
leaves only regular nonconstant limits since the affine limits have
\(S=0\). The coordinates are continuous there and \(H\le0\) is closed.
In particular \(g^2P<7/128\) throughout \(C\) by the
[volume test](halfline_order.md#5-a-region-of-existence-and-uniqueness).
The [cover in §6](#6-a-polynomial-band-in-the-interior) gives a numerical lower bound for \(K\) without a compactness argument.

As a first consequence there is a **uniform finite bound** on the
number of solutions for any prescribed pair. On each fixed line the
allowed slopes form an interval, and \(F\) is positive near the upper
endpoint. Analyticity therefore gives finite order of vanishing at
each zero. Around each point of \(C\) choose a product box in
\((g,S,P)\) on which some derivative \(\partial_P^j F\) never vanishes.
Rolle's theorem bounds the number of zeros on a line in that box
by \(j\). A finite subcover bounds the number of nonpositive-derivative
zeros by an absolute \(N\). All other zeros are upward crossings,
at most one in each of the at most \(N+1\) complementary intervals.
This gives \(2N+1\) without an effective value of \(N\).

## 2. A family of curves on the stable surface

Use \((K,c,f)\), \(f=F\), as analytic coordinates. In them write
\[
 Y=\partial_K+v(K,c,f)\partial_c+w(K,c,f)\partial_f,\qquad
 H(K,c)=w(K,c,0).
\]
The vector field
\[
                 T=\partial_K+v(K,c,0)\partial_c
\]
on the stable surface agrees with the actual fixed-data derivative
\(Y\) exactly where \(H=0\). Its first component is identically one.
This permits a single smooth label for its integral curves near all
of \(C\), including disconnected subsets. Multiply the coefficient
of \(\partial_c\) by a smooth cutoff equal to one on a neighborhood
of \(C\) and supported compactly inside the chart, then extend this
coefficient by zero to the plane. Label the resulting curves by
their \(c\) on a fixed line \(K=K_0\). The label \(\ell(K,c)\)
is smooth with \(\partial_c\ell>0\) by uniqueness and the scalar
variational equation. Only local curve segments near \(C\) will be
used, where they remain analytic solutions of the original equation.

Suppose uniqueness fails. By the [weak sign equivalence](halfline_order.md#2-a-comparison-involving-only-two-graph-values),
\(H<0\) somewhere. Work on a sign with this property, and take
the minimum and maximum of \(\ell\) on \(\overline{\{H<0\}}\).
They exist by compactness and are different since \(H<0\) is open.
At either extremizer \(H=0\), and on the local curve through it
\(H\ge0\). Indeed a negative value anywhere on that segment would
have nearby negative values on both sides of the extreme label.

For the strict-sign assertion, if \(C\) is nonempty, take instead
any maximum of \(\ell\) on \(C\). The same argument gives a zero
with \(H\ge0\) on its local curve, without assuming any negative
value exists.

At a point where \(H=0\), \(Y^2F=TH\). Where also \(TH=0\),
\(Y^3F=T^2H\). This follows by applying
\(Y=\partial_K+v\partial_c+w\partial_f\) successively before
restricting to \(f=0\). The extra terms contain a factor \(w\)
or \(Yw\). Thus the strict-sign test can be run in two coordinates
on the stable graph. It suffices to exclude
\[
                     H=TH=0,\qquad T^2H\ge0 .
\]

## 3. Contact order and the three slopes

Use \(t=K-K_*\) at an extremizer from §2. Let \(c_0(t)\) be the
local curve of \(T\), and \((c(t),f(t))\) the actual fixed-data
curve of \(Y\) through the same shot. The analytic function
\(h(t)=H(K_*+t,c_0(t))\) vanishes at zero and is nonnegative locally.
It cannot vanish identically. Otherwise \((c_0(t),0)\) itself
integrates \(Y\), giving a whole interval of stable slopes for the
same pair, excluded in §1. Hence
\[
 h(t)=a t^{2j}+O(t^{2j+1}),\qquad j\ge1,\qquad a>0.
\]
The difference \(z=(c-c_0,f)\) satisfies
\(z'=(0,h(t))+M(t)z\), \(z(0)=0\), with bounded \(M\) by the
mean value formula. Variation of constants gives
\[
              f(t)=\frac{a}{2j+1}t^{2j+1}+O(t^{2j+2}).
\]
Since \(XK>0\), the same order and leading sign hold in \(P\).
This proves (1) and the stronger assertion about odd order.

Finally, when the point is a limit of negative values, take two
test slopes as close to it as desired on opposite sides. They give
strict signs \(-,+\) at the extremal data, persisting for nearby
pairs. Choose a nearby stable shot with \(H<0\) strictly between the
tests. Two slopes immediately to its left and right give \(+,-\).
The four ordered signs are therefore
\[
                              -,+,-,+ .
\]
They persist on an open set of prescribed pairs and give three
disjoint solution brackets there. By continuity of \(K\) their total
angular width can be made arbitrarily small. This proves the
equivalences and gives a finite witness using only the
[finite event tests](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph).
The four inputs may be chosen rational. A single survey at fixed
spacing cannot exclude such witnesses.

The [comparison for three slopes](slope_comparison.md#6-a-second-sign-reversal-required-by-triple-contact)
gives a further restriction. At each required contact the volume
\(B(x)=G^2 P(x)\) has \(XB>0\) through \(x=2/5\) and \(X^2B>0\)
through \(x=1/4\) for \(x>0\), while both derivatives must have
strictly negative limits. Analogous statements hold for the
first and second divided differences of the three actual solutions.

## 4. A closed search region with explicit bounds

The compactness in §1 involved two unknown widths. For the strict
sign problem one can now give a **fully specified closed domain**
in raw jets, including the relevant parts of the coordinate faces.
This avoids choosing any value for \(K_{\rm low}\).

Let \(K_e=8m_e^3(1-m_e)^2(1-2m_e)\) for
\(m_e=(1+(81/1024)^2)/3\). Take the following closed inequalities,
where \(K=2gPD,\ S=2(1-g)(P-g)-D\).
\[
 \begin{gathered}
 0\le g\le 1/2,\qquad 0\le P\le11/4,\qquad 0\le D\le4,\\
 K\le K_e,\qquad g^2P\le7/128,\qquad |S|\ge10^{-5000},\\
 \min(g+P,g+D)\ge1/128,\qquad P+D\ge1/4,\\
 S\le0\ \text{or}\ g\le1/3,\\
 D\ge2^{-46}\ \text{or}\ g/64\le P\le64g,\\
 P\ge2^{-46}\ \text{or}\ g/32\le D\le64g .
 \end{gathered}                                               \tag{2}
\]
All boundary values here are rational. The
[jet bounds](slope_faces.md#1-four-estimates-for-positive-angular-constant),
[volume bound](halfline_order.md#5-a-region-of-existence-and-uniqueness),
[upper angular bound](contact_upper.md),
[small-curvature proof](contact_small.md),
[middle warp and vertex estimates](contact_interval.md#5-extension-to-the-middle-of-the-warp-range),
[positive sign theorem](slope_upper.md) and
[four end sectors](slope_faces.md#1-four-estimates-for-positive-angular-constant)
show that every nonpositive derivative at positive \(K\) is included.
The last two disjunctions matter even with the new vertex bounds.
They keep all adjoining face problems inside the proved ratio ranges.

**Finite cover characterization.** The simultaneous contact system
\(F=XF=X^2F=0\) has **no** solution at positive \(K\) if and only if
(2) admits a finite open cover certified by the following tests at
finite times. Each box needs just one test.

* The volume \(G^2P(x)\) strictly exceeds \(2m^3(1-m)\), or the
  physical log-volume velocity is negative, or
  \(Q_x/\sqrt Q<-2\), along a regular segment.
* The first row of [the varying-angular positive cone](halfline_interval.md#2-positive-end-test-and-orientation)
  holds strictly at a cut for the variation \(X\), with reference
  \(m\) frozen. For the non-strict lower bound on the forcing
  use \(XK\ge0\) algebraically. Interpret the inequalities only
  on the physical portion of a box. In particular the lower bound
  \(M\ge0\) on the volume deficit holds on stable shots.

Only the positive-\(K\) conclusion requires soundness of both tests.
There the first test excludes stability, the second gives strict
positivity if stable. Thus a cover suffices. Conversely if simultaneous
contact is absent, §2 gives strict positivity on the entire positive
stable surface. We show the strict tests then cover (2) pointwise,
including all its boundary points.

For positive \(K\), the [finite event argument](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph)
shows that absence of the first test forces a stable trajectory.
It applies also if the initial volume equals the reference volume,
since the axis potential is strictly positive there off the constant
shot. At \(K=0\) exactly one jet vanishes by (2). The same argument
works starting at any short positive cut. Indeed on \(D=0\)
the initial pressure is positive. On \(P=0\), \(P(x)=2Dx+O(x^2)\).
On \(g=0\), \(G(x)=Px+O(x^2)\) and \(L=P(x)/G\to D/(2P)>0\),
by [the raw expansion](../../../TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
On all three faces \(J=0\) in the log equations at positive distance.
In the absence of both events the volume has a positive lower bound
from the short cut onwards. Thus the energy bounds keep both \(G,L\)
away from zero, and the translate argument of
[the face test](slope_degree.md#1-the-two-open-faces) forces \(E_+\)
or \(E_-\). The negative end requires the affine double cap, excluded
by \(|S|>0\). On \(g=0\) the
[whole face result](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp)
gives strict positivity. On \(P=0\) or \(D=0\) use
[the transverse sign](curvature_transverse.md#3-coverage) with
the ratio bounds in (2).

Finally **every strictly positive stable shot eventually passes the
second test**. In the frozen canonical chart of that test the normal
grows positively at rate tending to 1. Relative to it the remaining
variation converges to the normalized unstable eigenvector, by the
stable-block argument there. At the equilibrium
\[
 \frac{(\delta U,\delta R,\delta E,\delta Z)}{\delta p}
       \longrightarrow (1,m(1-m)/(2-m),0,0),\qquad
       \frac{XK}{m^3L_0^2(3m-1)^2\delta p}\longrightarrow0 .
\]
Indeed the mixed derivative of the potential is zero, the energy
gives \(\delta U=\delta p\) on the unstable vector, and the radial
equation gives \(3\delta R=3m(1-m)\delta U/(2-m)\) there.
The same limits apply at \(m=1/2\) by the regular state equations
at a positive cut, which have no division by \(K\). The equilibrium
and the displayed ratios are strictly inside the required upper
bounds and radial range of that row.

Each success persists on a relative neighborhood. In particular the
axis germ and its first variation at fixed positive \(x\) are regular
in raw jets even at the single-zero faces. Compute \(L\) by
\(G P(x)/G^2\) at the cut with the analytic
[axis adjoint](../../../AXIS_ADJOINT.md) in the numerator.
Compactness now gives the finite cover. Equivalently one can enumerate
dyadic boxes, finite cut times and increasing precision in parallel.
Analytic germ bounds on sufficiently short segments and convergent
interval integration on regular compact segments suffice for strict
tests. The input domain and containment in a proposed finite union
of rational boxes are semialgebraic, so the latter is decidable by
real quantifier elimination.

This characterization is conditional on allowing arbitrary precision,
time and subdivision. It does not assert termination of any fixed
binary64 driver, nor does it supply the missing cover. In particular
a failure of one interval test is not evidence of a contact.

## 5. A smaller search entirely at positive angular constant

The zero-level faces in (2) can now be removed. Use the same
two tests as in §4. Put \(a=3m-1,\ A=2m^3(1-m)\) and
\(H=D+109g/256\). A **closed** search domain for the same equivalence is
\[
\begin{gathered}
 1/512\le g\le 1/3,\qquad
 1/512\le P\le 3/2,\qquad 1/512\le D\le 13/8,\\
 27/2^{20}\le K=2gPD=8m^3(1-m)^2(1-2m)\le K_e,\qquad
 m_e\le m\le1/2,\qquad |S|\ge 2\cdot10^{-6}a^2,\\
 g^2P\le\min(7/128,A(1-a/10001)),\qquad
 \min(g+P,g+D)\ge1/128,\qquad P+D\ge1/4,\\
 K\ge P^2\big((4-6g)g-P\big),\qquad S=2(1-g)(P-g)-D,\\
 (H\le1/4\ \text{or}\ P\le1),\quad
 (H\le1/2\ \text{or}\ P\le3/4),\quad
 (H\le1\ \text{or}\ P\le1/2).
\end{gathered}                                                   \tag{3}
\]
Each nonpositive derivative belongs to this set. The new bounds
come from six computer-assisted results, all outside Lean.

* [The small-warp cover](interior_axis.md) gives the lower bounds on
  \(g,K\), using the [two transverse faces](interior_faces.md) for
  \(g\ge1/512\). Those faces also give both lower jet bounds and
  a scalar proof of \(D<13/8\) in this warp range.
* [The upper warp cover](interior_warp.md) together with
  [the angular calculation](interior_corner.md) gives the strict
  sign at \(g\ge1/3\) for both signs of \(S\).
* [The pressure cover](interior_geometry.md) gives the bound on
  \(P\) and the three implications involving \(H\).
* [The curvature transfer](interior_curvature.md) gives the bound
  depending on \(a\). Even at the smallest \(a\) in (3) it exceeds
  \(7.83\cdot10^{-11}\).

The two remaining inequalities follow directly. The axis volume
inequality \(6g+P/g+K/(gP^2)\ge4\) gives the lower polynomial bound
on \(K\). By [the short-gap theorem](halfline_comparison.md),
\(g^2P/A<\exp(-a/10000)\le1/(1+a/10000)\le1-a/10001\)
at any failure. The set (3) lies inside (2), since both ratio
disjunctions are automatic. The proof of §4 therefore applies
unchanged, now requiring only positive angular levels. The box
tests do not yet cover all of (3). A simultaneous contact in
this interior remains possible.

For applications with only \(g,S\) prescribed one need not search
the pressure at all unless
\[
  2(1-g)(1/512-g)-13/8 < S < 2(1-g)(3/2-g)-1/512 .
\]
Indeed this is direct substitution of the strict bounds on \(P,D\)
at a failure. Outside this range the
[signed count](slope_degree.md) gives the actual number of regular
stable half-lines, zero or one. The same holds for
\(0<|S|\le7.83\cdot10^{-11}\) or \(g\) outside the indicated warp
interval. The constant case \(S=0\) is separate.

To replay the new interval arguments from the problem directory with
Python, SymPy and a C++20 Clang compiler, run the following commands.
Each note lists the earlier results it uses and the numerical
assumptions. The final two calculations cover complementary regions.

~~~sh
for proof in faces axis geometry curvature warp corner
do
  python3 -B "research/detached/general/interior_$proof.py" || break
done
~~~

## 6. A polynomial band in the interior

Every regular stable half-line with \(X\Phi\le0\), including every
simultaneous zero of \(XF,X^2F\) on \(F=0\), must now satisfy
\[
\begin{gathered}
  1/128<g<10921/32768,\qquad 1/16<P<3/4,\qquad 1/8<D<7/8,\\
  1/640<K<K_e,\qquad -15/16<S<1,\\
  g+D>15/64,\qquad P+D>29/64,\qquad
  g+P+D>183/256+2g^2/3,\\
  |D-f_{ij}(g,P)|<1/32 .                                      \tag{4}
\end{gathered}
\]
Use the [quadratics and tile convention](core_graph.md#1-locating-the-candidate-set)
for the last inequality. It holds on every closed tile containing
the point. Four computer-assisted arguments outside Lean give (4).

* The [pressure cover](core_pressure.md) gives the upper pressure,
  lower \(D\) and upper curvature bounds. With \(H=D+109g/256\)
  one also needs \(H>13/64\), with \(P<5/8\) if \(H\ge1/4\)
  and \(P<1/2\) if \(H\ge1/2\).
* The [radial cover](core_radial.md) gives the upper \(D\) bound.
  With \(J=P+35g/256\) one also needs \(D<3/4\) if \(J\ge1/8\)
  and \(D<11/16\) if \(J\ge1/4\).
* The [upper warp calculation](below_warp.md) gives the new upper
  \(g\) bound. It leaves only the following possibilities at larger
  \(g\), with the rows applied cumulatively.

  | If \(g\) is at least | Necessary angular bound | Additional necessary bounds |
  |---|---|---|
  | \(15/64\) | \(K>1/32\) | \(P>5/32\) |
  | \(1/4\) | \(K>5/128\) | \(P>5/16,\ D<9/32\) |
  | \(9/32\) | \(K>675/16384\) | \(m<3/8\) |
  | \(5/16\) | | \(P>3/8\) |
  | \(21/64\) | | \(P<15/32\) |
  | \(341/1024\) | | \(13/32<P<7/16\) |

* The [polynomial band and small-warp argument](core_graph.md)
  gives the other bounds and shows that \(g\le1/64\) requires
  \(P>3/16\). For fixed \(g,S\), all possible
  nonpositive crossings lie in one computable interval of slopes
  of length less than \(1/24\). No bound on their number within
  that interval follows from its width alone.

In particular the [signed count](slope_degree.md) is the actual
count for \(g\le1/128\), \(g\ge10921/32768\), \(S\le-15/16\) or
\(S\ge1\). On \(0<K\le1/640\) alone there is at most one solution
for every fixed \(g,S\). The new low angular cutoff is \(8192/135\)
times the earlier \(27/2^{20}\).

For a **closed** search domain, intersect (3) with the non-strict
version of (4), taking the union over the closed polynomial tiles.
For each implication of the form \(a\ge b\Rightarrow c>d\), intersect
with \(a\le b\) or \(c\ge d\), and likewise for upper bounds. This
keeps every possible failure and preserves compactness. The equivalence
of §4 applies unchanged. The band alone inside the new raw box
has volume at most
\[
 (10921/32768-1/128)(3/4-1/16)/16.
\]
This is less than \(1.74\%\) of the three-dimensional box in (3).
The stable surface itself has zero three-dimensional volume, so
this comparison measures no fraction of solutions.

From (4) and the table, in the part with \(g\ge1/4\), the
remaining pressures satisfy \(P>g\), by using the \(5/16\) row
for \(g\ge5/16\) and the \(1/4\) row below it. Thus \(S>-D>-9/32\)
in this part. Section 7 below also excludes \(P\le g\) at smaller \(g\).

Replay the new arguments after the earlier results with

~~~sh
for proof in core_pressure core_radial below_warp core_graph
do
  python3 -B "research/detached/general/$proof.py" --jobs 4 || break
done
~~~

## 7. Inside the polynomial band

The following stricter conditions hold for **every** regular stable
half-line with \(X\Phi\le0\). In particular they are necessary at
a simultaneous zero of \(XF,X^2F\) on \(F=0\). Put
\(b=g+S/[2(1-g)]\) as in the [signed count](slope_degree.md).
\[
\begin{gathered}
 1/32<g<10921/32768,\qquad \max(1/4,g+1/32)<P<1/2,\\
 35/256<D<1/2,\qquad D+109g/256>69/256,\qquad
 47/128<g+D<17/32,\\
 15/2048<K<K_e,\qquad g+P+D>3/4+g^2/4,\\
 -13/64<S<17/64,\quad -1/16<S+g<19/40,\qquad S+3g/2>g^2/2,\\
 1/2<b/g<2,\qquad |D-f_{ij}(g,P)|<1/2048.                    \tag{5}
\end{gathered}
\]
As in §6 the last bound applies on **every** tile containing
the point. The proofs use validated interval calculations and
rational polynomial bounds outside Lean.

* The [two successive enclosures](band_width.md) use only §6 for
  their tilewise conclusions. At fixed \(g,S\) all potential
  nonpositive crossings lie in one computable interval of slopes
  of length less than \(1/1600\), including when it crosses a
  tile boundary. Their angular diameter is less than \(1/3000\).
* The [lower pressure proof](band_lower.md) and
  [upper pressure proof](band_pressure.md) need only the first
  narrowing for the pressure and radial cuts. They give the
  following additional necessary conditions, applied cumulatively.

  | If | Then |
  |---|---|
  | \(g\ge5/32\) | \(P>9/32\) |
  | \(g\ge7/32\) | \(P>5/16\) |
  | \(g\le7/32\) | \(P<7/16,\ D>3/16,\ D+109g/256>303/1024,\ S+3g/2<1/2\) |
  | \(9/32\le g\le19/64\) or \(g\ge5/16\) | \(P<15/32\) |
  | \(P\ge7/16\) | \(K>81/2048\) |
  | \(P\ge7/16,\ g\ge1/4\) | \(K>675/16384\) |
  | \(P\ge7/16,\ g\ge9/32\) or \(g\ge5/16\) | \(K>173/4096\) |

* The [small warp calculation](band_axis.md) gives the lower
  warp, angular and jet sum bounds. It also makes \(S+g<19/40\)
  unconditional on the candidate set and permits the last
  refinements in the lower pressure proof.
* The [ratio tests](band_ratio.md) work on lines of fixed \(g,S\).
  When \(g\le1/16\), \(1/8\le g\le1/4\) or \(g\ge5/16\) one also needs
  \(b/g>3/4\). For \(S\le-1/8\) one needs \(1/4<g<5/16\)
  and \(5/16<P<3/8\). The upper ratio estimate places every candidate
  on a line of signed count one. Thus [the signed table](slope_degree.md)
  decides existence on the entire input plane.

The signed count therefore gives the exact count over all angular
levels whenever the prescribed pair alone violates a necessary
condition, for example \(g\le1/32\), \(g\ge10921/32768\),
\(S\le-13/64\), \(S\ge17/64\) or \(b/g\notin(1/2,2)\).
Use the separate constant rule at \(S=0\). On the restricted interval
\(0<K\le15/2048\) every pair has at most one solution. This follows
from strict upward orientation and \(XK>0\). The angular cutoff
increases by a factor of \(75/16\) from §6.

For the **closed** search in §4, intersect the previous closed
domain with the non-strict version of (5), again taking the union
over closed tiles. The table can be included by the same closed
relaxation of implications as in §6. The slope diameter limits the
distance between possible nonpositive crossings. It does not
separate nearby solutions or preclude a triple contact.

An [independent necessary condition](band_contact.md) concerns the
bending of the stable surface measured in \((2\log g,P,D)\).
Every zero of \(XF\) forces absolute normal curvature greater than
120 somewhere on a short geodesic initially directed along \(-X\).
At a simultaneous zero one additionally obtains a point with
absolute curvature greater than 64 and absolute derivative along
that geodesic greater than 64000 together. A uniform upper bound
on this bending in the stated tangent directions would suffice for
exclusion. The signed test in §8 reduces the required estimate. The [full angle test](#10-completing-the-angle-test)
now excludes (5) for nonpositive shots.

The six calculations below report 420 completed tile or strip
runs with 13,608,830 subdivision nodes and 732,547,224 trial steps.
These counts include overlapping regions and separate tests on
the same tiles. They measure computational work only.
Replay from the problem directory with

~~~sh
for proof in band_width band_lower band_pressure band_axis band_ratio band_contact
do
  python3 -B "research/detached/general/$proof.py" --jobs 4 || break
done
~~~

## 8. A signed upper bound from first variations

Use \(y=(2\log g,P,D)\), \(e=X/|X|\), and oriented unit normal
\(\nu=\mathfrak n/|\mathfrak n|\). Put
\[
 \mu=e\cdot\nu,\qquad \xi=\frac{-e+\mu\nu}{\sqrt{1-\mu^2}},\qquad
 k=\mathrm{II}(\xi,\xi).
\]
This is the signed normal curvature of the stable surface in initial
data. By the [projected direction argument](bend_normal.md), any
nonpositive \(XF\) implies **all** the following necessary conditions,
at possibly different points in region (1) of that argument.

| Range of \(\mu\) at some stable shot | Necessary \(k\) there |
|---|---:|
| \((0,.74)\) | \(>425\) |
| \((1/16,11/16)\) | \(>360\) |
| \((0,1/4)\) | \(>165\) |
| \((1/16,.245)\) | \(>120\) |

An upper bound at the indicated threshold in **any one row** would
therefore suffice on that row's domain. Only one tangent direction
per shot matters. The sign of the curvature matters too.

There are three ways to use the [first-variation integral](contact_integral.md).

* [Forward transport](bend_tail.md#6-a-signed-bound-without-a-denominator-estimate)
  gives a signed lower bound for \(|\mathfrak n|(m_*-k)\) at a finite
  cut. It includes errors for the infinite tail. Nonnegativity suffices
  at the selected threshold \(m_*\). One can optimize over four
  variations with zero terminal pairing. Alternatively (14) there
  gives a numerical upper bound directly from three linear pairs,
  the transported quadratic forcing and the tail budget.
* [Scalar reduction](bend_energy.md#3-one-scalar-moment) cancels
  the explicit axis Hessian. The remaining elementary term has
  [absolute value below 3.91](bend_normal.md#5-bounds-for-the-scalar-moment-formula).
  For example a signed upper bound of \(356.09\) on the normalized
  integral term in (8) of the scalar reduction would suffice in the second row.
  The [residual test](bend_energy.md#signed-test-for-the-projected-direction)
  bounds this combination by two scalar forward solutions.
* [Radial transport](bend_radial.md) bounds the contribution through
  \(x=2/5\) by \(12+8|v(2/5)|\) in the third row, or
  \(43+26|v(2/5)|\) in the first. Here \(v\) is one normalized
  adjoint component. [Formula (8)](bend_radial.md#4-a-test-involving-only-forward-transport-on-a-finite-interval)
  combines that component with the rest of the integral using finite
  data. The [homogeneous check](bend_radial.md#5-a-uniform-check-on-the-homogeneous-family)
  yields \(-11/4<k<9/10\) for all unit tangents on the constant family,
  which is outside the witness region.

**Uniform accuracy of the signed test.** For any of the displayed
rows take the closed relaxation of the jet bounds (1) in
[the projected direction argument](bend_normal.md), taking the union
over closed tiles, and close the interval of \(\mu\). The subset of
regular stable shots satisfying these constraints is compact in the
nonconstant chart. Indeed \(1/140\le K\le K_e\) excludes the angular
ends. The [stable compactification](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
leaves only the constant shots and affine double ends to check.
The [limiting normal estimates](bend_normal.md#2-a-bound-on-cumulative-drift)
give \(|\mu|>.84\) there. This argument does not require an explicit
bound on \(|S|\) for these positively oriented witnesses.

In the [forward bound](bend_tail.md#5-forward-computation-of-both-finite-terms)
let \(l_T\) be the row of three \(Z'\) values at the cut for the
initial coordinate vectors. Put \(\zeta_T=l_T^t/|l_T|\) whenever
\(l_T\ne0\), and define \(L_T\) to be the right side of (13) with
this choice and no added zero-pairing directions. For fixed \(m_*>0\)
on the compact set just described,
\[
  0\ \le\ |\mathfrak n|(m_*-k)-L_T
                     \ \le\ C T^{-1/2}                         \tag{6}
\]
for all sufficiently large \(T\), using **exact** finite data and
the stated tail budgets. The constant and starting time in (6)
are not explicit.

To see this, take a finite cover by regular stable charts with
the locally uniform [stable expansions](contact_integral.md#3-eliminating-the-second-shooting-variation)
through two parameter derivatives. The alternative entry test
in §1 of the tail estimate then holds strictly for all sufficiently
large cuts. In the notation there
\(A=O(T^{-1/2})\), \(J,W=O(T^{-1/2}(1+\log^2 T))\) and the
equilibrium derivatives are bounded. Thus \(E_I=O(T^{-2})\)
and \(E_B=O(T^{-3/2})\).

For linear variations over unit initial directions the growth
estimates after (12) are uniform. Indeed the [log-time linear system](bend_energy.md#5-sharpness-along-a-sequence-of-cuts)
has uniformly bounded forcing and coefficients differing from their
limits by \(O(t^{-1/2})\). Its limiting propagator over log-time
\(s\ge0\) has norm at most \(C_1 e^s\) uniformly by the block
triangular equations and the compact oscillator frequency range.
Variation of constants gives the same growth for the true system
by the integrable coefficient error. The stable projected second
variations used after (12) are uniform as well by the finite chart
cover. This uses only smoothness and compactness, with no specified
numerical curvature cap. Hence the errors \(\mathcal E\) of (12)
are \(O(T^{-1/2})\) for both terms. In particular
\[
 |l_T-\mathfrak n|=O(T^{-1/2}),\qquad
 0\le|\mathfrak n|-\mathfrak n(\zeta_T)\le2|l_T-\mathfrak n|.
\]
The continuous positive \(|\mathfrak n|\) has a positive minimum if
the set is nonempty, so \(l_T\ne0\) eventually. These inequalities
and the exact identity following (13) prove (6), which also holds
after optimization since zero coefficients are admissible.
By the same estimates both endpoints of the signed interval in
(14) converge uniformly to \(k\) with error \(O(T^{-1/2})\)
for exact finite data, using the positive minimum of
\(|\mathfrak n|\) in the division.

Consequently a **strict** signed cap throughout the closed set is
equivalent to \(L_T>0\) throughout it at some common admissible cut.
The forward test has no unavoidable loss from using first variations.
For validated computations one may enclose each component of
\(\mathfrak n\) about the corresponding entry of \(l_T\), with
radius \(\mathcal E(V_i)+E_I|K_i|\) from the three linear solves.
Normalize only when the box misses zero. This either excludes a
proposed range of \(\mu\) or encloses the projected tangent. A later
cut for the normal can be used independently of the cut for (13).

**Scope of the direct estimate.** We have no validated cover giving \(L_T\ge0\)
over a complete row. Equation (6) controls the approximation error.
Section 9 gives direct control of \(k\) on part of the domain.

Replay the new algebra and rational comparisons from the problem
directory with Python 3.9+ and SymPy.

~~~sh
for proof in bend_normal bend_tail bend_energy bend_radial
do
  python3 -B "research/detached/general/$proof.py" || break
done
~~~

These checkers do not perform a global integration. They rely on
the earlier strip bounds in §7. The new results are outside Lean.

## 9. Finite-time validation on nonconstant shots

Consider the row \(1/16<\mu<.245,\ k>120\) of
[the one-sided test](bend_normal.md). There are two ways to
remove regions from the search.

* [Four first variations](finite_angle.md) give \(\mu>1/4\)
  throughout the jet bounds (1) of that test if \(g\le1/16\)
  or \(K\le7/512\). This rules out the required angle there.
* [Finite transport](finite_transport.md) gives
  \(|\mathrm{II}(\xi,\xi)|\le86.968\) for **every** unit tangent
  and \(\mu>.9\) on four closed strips and
  [36 smaller rectangles](finite_transport.md#5-additional-rectangles-in-34-tiles)
  within the jet bounds.
  At a fixed cut, Taylor models of the finite flow give derivative
  enclosures by Cauchy's estimate. An [early stable graph](finite_tail.md)
  bounds the contribution from the entire remaining half-line.
  The calculation includes existence and uniqueness in the band
  at each \(g,P\) in these sets, with examples of both signs of \(S\).

Hence to prove the universal strict inequality it suffices to
exclude this row within the jet bounds with \(g>1/16,\ K>7/512\)
outside the four strips and 36 rectangles.
The [numerical survey](finite_probe.md)
does not certify the remaining region.

On the excluded domains strict orientation also follows directly
from the angle estimates and the localization in §7. In particular
there is at most one shot for each prescribed \(g\le1/16,S\)
with \(K\) free, or for any prescribed \(g,S\) with \(K\) restricted
to \(0<K\le7/512\). For \(g\in(19/128)[1-2^{-16},1+2^{-16}]\)
and \(S\in[-.116,-.080]\cup[.104,.237]\), there is
[exactly one over all levels](finite_transport.md#4-consequences-for-the-shooting-counts).
These are results for the limiting half-line problem.

## 10. Completing the angle test

On the entire band (1) of [the one-sided test](bend_normal.md)
the [continuous four-direction calculation](scale_upper.md)
gives \(\mu>1/4\). It combines the low region in §9,
[the middle warp interval](scale_angle.md), and the last two warp
tiles with [a varying-width cone](scale_reduce.md). In particular
the requisite angle for the row \(1/16<\mu<.245,\ k>120\)
is impossible. More directly, (5) and the volume cut of §1 place
every hypothetical nonpositive shot in this band. Thus \(X\Phi>0\)
everywhere and the [signed table](slope_degree.md) gives the actual
count. This conclusion does not require a bound on the curvature
integral in §8. For direct curvature estimates see the larger
[negative](scale_blocks.md) and [positive](scale_shear.md) blocks.
