# Fixed-slope Jacobi fields near the entire affine resonance curve

Use the ordered interval \([0,1]\) with \(\Lambda=-1,\ c=1\).
Write \(W=G'''/G,\ R=Q',\ F=Q(\log G)',\ T=Q(\log GP)'\),
\(L=P/G,\ J=K/(GP^2)\).
A fixed-slope field is a smooth regular first variation satisfying
the linearized equations with the length and both inward slopes
of \(Q\) fixed. Allow \(K\) to vary to first order.

**Theorem.** At every regular affine resonance the space of
fixed-slope fields has dimension one. For such a field the function
\(y\) defined below is exactly
\[
 y=\frac{\delta W}{4C},\qquad
 C=4G^3-11G^2+6G+(3-2G)G'R+2(G')^2Q>0,                        \tag{1}
\]
where \(C\) is constant on the affine solution. At a nonresonant
affine profile the space is zero.

Near every regular affine profile **no non-affine profile admits
a nonzero field fixing the slopes and \(K\)**. This exclusion is
uniform at fixed order on \(K\ge\kappa>0\). More precisely, there
exists \(\eta_{n,\kappa}>0\) such that any non-affine profile of
order \(n\) there with a nonzero such field has
\(|W(0)|\ge\eta_{n,\kappa}\). In particular a compact detached
component contained in this strip must reach at least this
amplitude by [the support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).

The result applies to tilted resonances too. It concerns the
linearized equations even at singular matching points. It gives
no explicit size for the neighborhood and leaves open whether
fixed-slope, fixed-\(K\) fields occur farther into the interior.

## 1. A moment for fields with variable angular constant

Use \(v=\int_0^x L,\ f=6G/L,\ q=J/L\). Let \(A,B\) be the
second primitives in \(v\) of \(\delta f,\delta q\) at fixed \(v\),
with zero initial values and initial derivatives. Both vanish
quadratically at both ends by the
[cubic pencil integrals](ADS_ANGULAR.md#1-the-six-fixed-integrals).
Indeed length and slopes fix the endpoint polynomial data and
\(v_*\) through first order, irrespective of \(\delta K\). The
identities use just the differential equations through first
order. Define
\[
 \beta=\frac{G^2P B}{KQ^2},\qquad y=\frac{\beta'}{6G}.
\]
For \(a=\delta Q\) at fixed \(x\), the
[cumulative equations](SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities)
in \(x\) give
\[
 \begin{aligned}
 A&=-Qa''+(R+F)a'+(4-6G)a,\\
 6GB&=-Q A''+(R+T-F)A'-(L+6G)A+4L a,\\
 0&=QB''-(R-F-T)B'+(L+J)B+JA.
 \end{aligned}                                                 \tag{2}
\]
The derivation remains valid for variable \(K\), since a constant
term \(\delta\log K\) in \(\delta\log J\) is differentiated away,
and all four total integrals in that derivation are stationary
by the log flux equations and fixed slopes.

For clarity the needed moment follows directly. Put \(Z=qA+fB\)
and use the [weight calculation](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes)
with \(S'= -GP W/(12K)\). Varying the length integral
\(\int(f^3q/(216K))^{1/6}dv=1\) and integrating twice by parts
gives \(\delta\log K=6\int S Z\,dv\). By (2),
\[
 H=(2R-F-T)B-QB'=-\frac{6KQ^3y}{GP},
 \qquad H'=JA+6GB=L Z .
\]
Both endpoint values of \(H\) are zero. Thus
\[
             \delta\log K=-3\int_0^1 Q^3 W y\,dx .              \tag{3}
\]

## 2. An explicit affine lift

At an affine profile put \(h=G'\) and \(w=\delta W\). Differentiating
the two [mode equations](BIFURCATION.md#2-exact-integral-formulation)
at \(W=0\) yields
\[
 Qw''+4Rw'+(28G-6)w=0,\qquad
 b:=\delta G''=-\frac{Qw'+3Rw}{10},\qquad b'=Gw .
\]
Here \(b\) is a field, unrelated to the spectral tilt parameters.
The regular mode space has dimension at most one, with nonzero
modes precisely at resonances. If \(w=0\), then \(\delta G\) is
affine and \(a''=6\delta G\) with \(a=a'=0\) at both ends.
This forces \(a=\delta G=0\), and the two log flux equations
then force \(\delta P=\delta K=0\). Conversely at resonance take
the transverse derivative of the
[additional sheet](BIFURCATION.md#1-the-statement) and add a
variation within the affine family to cancel its two slope
derivatives. The affine slope map is invertible by the same
clamped cubic argument, and this correction leaves \(w\)
unchanged. Thus the bound on dimension is attained.

Since \(h\) is constant and \(R'=6G-2\), differentiation gives
\(C'=0\) in (1). At an interior maximum of \(Q\) we have
\(R=0,\ 0<G\le 1/3\), so
\(C=G(4G-3)(G-2)+2h^2Q>0\).
Set
\[
 D=Q^2\left(Gb+\tfrac12 Qh w\right).
\]
It has zero value and derivative at both ends. The two mode
identities give
\[
 D'=Q(2GbR-4bhQ+G^2Qw),\qquad D^{(4)}=4C b .
\]
As \(a^{(4)}=6b\), uniqueness for the clamped fourth derivative
gives \(a=3D/(2C)\). Now
\[
 P=hR-h^2Q/G+2G-2G^2,\quad T=2Qh/P,\quad
 K=(T'+2-4G)GP^2.
\]
These follow successively from the two log fluxes and
\((GP)'=2Gh\). Substituting for \(a\) in the first two rows of
(2) gives
\[
 A=\frac{3}{2C}Q^2P(4b+Tw),\qquad
 B=\frac{3}{2C}\frac{KQ^2}{G^2P} b .
\]
Thus \(\beta=3b/(2C)\) and \(b'=Gw\) proves (1). The
[symbolic replay](interior_affine.py) checks these identities
using only the displayed derivatives.

## 3. Passing to nearby non-affine profiles

Consider a sequence of non-affine profiles converging smoothly
to a regular affine one. The limit must be resonant by
[local completeness](BIFURCATION.md), and the modes
\(W/W(0)\) converge smoothly to the regular mode \(w_*\)
normalized by \(w_*(0)=1\). This follows also from the
integral equation for the mode at the two endpoints and
ordinary continuous dependence in the interior.

The fields of §1 also have compact normalized limits. Here
are details to justify that assertion independently of any
constant rank assumption. Write \(g=\delta\log G,\ p=\delta\log P\),
\(k=\delta\log K,\ u=\delta F,\ s=\delta T\). Normalize the
sum of squares of \(k\) and of the two endpoint pairs
\((g,p)\) to one. On either end the equations are
\[
 \begin{aligned}
 a''&=6Gg,&
 u'&=(2G-L)g+Lp,&
 s'&=4Gg+J(k-g-2p),\\
 Qg'&=u-a(\log G)',&&
 Q(g+p)'&=s-a(\log GP)' .
 \end{aligned}
\]
The values of \(a,a',u,s\) vanish at each end. Integrating
the first row from the nearest end and dividing by \(Q\)
in the second bounds \(|g'|+|p'|\) by a uniform constant times
\(|k|+\sup(|g|+|p|)\) on that portion. Gronwall gives uniform
bounds and uniqueness for zero data. The same integral
expressions bootstrap to uniform bounds on all derivatives,
since division by distance to the axis after integrating is
averaging over the segment. Ordinary interior estimates then
give smooth subsequential convergence to a nonzero regular
field. Equation (2) and division by the two simple endpoint
factors twice show smooth convergence of \(y\) as well.

By §2 every such limit has \(\delta W(0)\ne0\). Consequently
near the affine point any nonzero fixed-slope field can instead
be normalized by \(\delta W(0)=1\) with uniformly bounded data.
Its unique possible limit then has \(y=w_* /(4C)\).
By (3), for any such sequence of fields,
\[
 \frac{\delta\log K}{W(0)}
     \longrightarrow -\frac{3}{4C}\int_0^1 Q_*^3 w_*^2\,dx <0 ,
\]
where \(Q_*\) denotes the affine limit. This rules out
\(\delta K=0\) locally on the non-affine locus. Finally, if
the asserted uniform amplitude bound failed, the
[fixed-order compactness theorem](COMPACTNESS.md) would give
a smoothly convergent subsequence with \(W(0)\to0\). Endpoint
uniqueness makes its limit affine, contradicting the local
result.

Run `python3 -B interior_affine.py` with SymPy for the algebra.
The proof uses analytic arguments outside Lean.
