# An explicit neighborhood of the entire Kerr family at every order

Use ordered axes on \([-1,1]\) with \(\Lambda=-1, c=1\). Brackets
denote averages in \(dx/2\). Write \(N=n+1\) for an order-\(n\)
profile, and set
\[
 m=\langle G\rangle,\quad a=3\langle xG\rangle,\quad
 G_0=m+a x,\quad d=\langle |G-G_0|\rangle,\quad
 K_0=8m(m^2-a^2)(1-2m)((1-m)^2-a^2).
\]
These are the affine comparison data at the same two slopes
as in [the sharp angular bound](ADS_ANGULAR.md).

**Theorem.** Every regular non-affine profile of order \(n\) with
\[
                    d\le \exp(-80\,000\,000 N)                  \tag{1}
\]
has a path to a regular affine resonance of that order. The path
keeps \(K>0\) and preserves the order and sign before the affine
endpoint. Below the homogeneous resonance it can even keep
\(K\) fixed, by §5. Consequently at **every point**
of a detached component,
\[
 \begin{aligned}
    \inf_{l\ \mathrm{affine}}\langle|G-l|\rangle
       &>\exp(-81\,000\,000 N),\\
    1-K/K_0&>\exp(-160\,000\,000N).
 \end{aligned}                                                    \tag{2}
\]
In particular the second test uses only order, angular constant
and the two slopes. No lower bound on either slope or \(K\)
is required. These are very conservative, order-dependent numbers.
The earlier [uniform separation theorem](FULL_PROJECTION.md#uniform-separation-at-all-orders)
gives an order-independent positive bound with no numerical value.
The [variance criterion](ALL_ATTACHMENT.md) is much larger near
zero tilt but bounds the whole centered warp, including its linear
part. Here the linear part is free. This argument does not exclude
detachment beyond the stated neighborhood.

To deduce (2), projection onto \(1,x\) has \(L^1\) norm at most
\(1+3/2\), so \(d\le(7/2)\langle|G-l|\rangle\). Also
\(K/K_0\le(1+2d^2)^{-3}\) by [the quantitative angular
inequality](INTERIOR_ENDS.md#1-quantitative-stability-of-the-angular-inequality).
At the threshold \(d_*=\exp(-80\,000\,000 N)\) we have
\((1+2d_*^2)^{-3}<1-d_*^2\).

## 1. A small residual prevents degenerate slopes

Put \(M=\exp(10^6N)\) and suppose \(d\le M^{-80}\).
Reflect to make \(a\ge0\) and restore the original ordering at
the end. Write
\[
 b=1-3m,\quad t=a/b,\quad \chi=1-t,\quad
 F=G-G_0,\quad B_t=(1-x^2)(1-tx),\quad Q=bB_t+U .
\]
The [slope inequalities](ADS_PENCIL.md) give
\(0\le a<\min(b,m)\le1/4,\ 0<b<1,\ 0<\chi\le1\).
We have \(U''=6F\) and both \(U,U'\) vanish at both axes by
the two projections. Thus
\[
 |U'|\le12d,\qquad |U|\le12d(1-|x|),\qquad |F|\le1
\]
using \(0<G<1\). We prove
\[
 b>1/(100N^2),\qquad
              \log(1/\chi)\le\log(10000)+5N\sqrt b .             \tag{3}
\]

The [mode equation](ORDER_ZERO.md) for \(Y=Q^2G'''/G\) is
\[
 Y''+VY=0,\qquad V=(16G-2)/Q-2(Q'/Q)^2 .
\]
On any compact interior interval where a continuous, piecewise
smooth Dirichlet test \(v\) has negative energy
\(\int(v'^2-Vv^2)\), the mode has an interior zero by the
ground-state identity. Zeros at test endpoints cause no boundary
term since they are simple and \(v\) vanishes at least linearly.
Hence \(N\) intervals with disjoint interiors cannot all have such
tests.

Take first \(v=\sqrt Q\,p\), yielding the energy
\[
  \int \left[Qp'^2+
       \left(3-19G+\frac{9Q'^2}{4Q}\right)p^2\right] dx .
\]
Let \(A_F\) be the larger one-sided maximal average of \(|F|\).
The [maximal average estimate](ONE_ATTACHMENT.md#2-uniform-estimate-when-the-radial-function-is-small)
gives \(\langle A_F^2\rangle\le8d\). For \(|x|\le1/2\) we have
\[
 Q'^2/Q\le32b+192d+12A_F.
\]
Indeed move in the direction of initial decrease. At distance
\(s\le1/2\) the nonnegative function is at most
\(Q-s|Q'|+s^2 C/2\), where \(C=8b+6A_F\), by integrating
\(|Q''|\le8b+6|F|\) twice. If \(|Q'|/C\le1/2\), testing at
that distance gives \(Q'^2/Q\le2C\). Otherwise at \(s=1/2\)
we get \(Q>|Q'|/4\), hence \(Q'^2/Q<16Q\le32b+192d\).

Divide \([-1/2,1/2]\) into \(N\) equal intervals and use the
first Dirichlet sine of maximum one on each. Dividing by
\(\int p^2=1/(2N)\) gives an upper bound
\[
 (2b+12d)\pi^2N^2-10/3+(76/3+72)b+432d+76Nd+108N\sqrt{8d}.
\]
This is negative if \(b\le1/(100N^2)\), proving the first claim.

For the second put \(y=1-x\) and use
\[
         y_*:=\max(100\chi,M^{-1/2})\le y\le .01 .
\]
If nonempty, \(\chi\le10^{-4}\) and \(b<.251\) because
\(a<1/4\). Substitution in \(B_t=y(2-y)(\chi+ty)\) gives
\[
 1.98by^2<Q<2.03by^2,\quad |Q'|<4.03by,\quad
 16G_0-2>10/3+10.4b .
\]
Here \(12d/(b y_*)<.001\). Consequently
\[
             y^2V\ge (.8-9|F|)/b .
\]
On any interval of length \(L=5\sqrt b\) in \(\log y\), take
\(v=\sqrt y\,p(\log y)\) with the first Dirichlet sine as before.
Its energy divided by \(L/(2b)\) is at most
\[
           \pi^2/25+b/4-.8+36d/(y_*L)<0 .
\]
Thus \(\log(.01/y_*)<5N\sqrt b\), also true if the range is empty.
Since \(M^{-1/2}<.01e^{-5N}\), this proves (3).

**Separate slope tests.** The same argument gives useful bounds
even without (1). For any regular non-affine profile,
\[
 b\le1/(100N^2)\ \Longrightarrow\ d>10^{-5}/N^2,\qquad
 \chi\le10^{-4} e^{-5N\sqrt b}\ \Longrightarrow\
           d>5\cdot10^{-7} b e^{-5N\sqrt b}.
\]
For the first, the central sine estimate still gives negative
energy at \(d\le10^{-5}/N^2\). For the second, take
\(y_*= .01e^{-5N\sqrt b}\) in the logarithmic test. The contrary
inequality on \(d\) gives \(12d/(by_*)\le .0006\) and
\(36d/(y_*L)\le.00036\), so we would have exactly enough length
for \(N\) disjoint negative tests. These bounds can be combined
with the quantitative angular inequality above.

## 2. Quantitative regular shooting from both axes

A star now denotes the supplied profile, including the parameters
in (3). For any continuous \(f\) orthogonal to \(1,x\) define
\[
 D=B_t+D_f,\qquad D_f''=6f,\quad D_f(\pm1)=0,\qquad
 E=10/(3b),\quad G=(1-b)/3+b(tx+f),\quad Q=bD .
\]
In particular \(f_*=F/b_*\). Consider the mode equation
\[
 (D^4 w')'+D^3(E+14D''/3)w=0 .                                \tag{4}
\]
We work on the complex parameter domain
\[
 |E-E_*|<1,\qquad |t-t_*|+\|f-f_*\|_\infty<M^{-1}.             \tag{5}
\]
No smallness of the sup norm of \(f_*\) has yet been assumed.

Use separate halves with inward distance \(y\in[0,1]\) from their
respective axes. Set \(c=1\) on the left and \(c=\chi_*\) on the
right, \(l=y(c+y)\). On either half,
\[
 l/3\le |D|\le5l,\quad |D_y|\le7(c+y),\qquad
 |E+14D''/3|\le100/b_*.
\]
Indeed \(l/2\le B_{t_*}\le4l\) and
\(|(B_{t_*})_y|\le6(c+y)\).
The first derivative perturbation is at most
\(12d/b_*+18/M\), less than \(c/10\) by (3). Multiply this
bound by \(y\) for the function itself. The last estimate follows
from \(D_*''=(6G_*-2)/b_*\).

Let \(w_i\) be the regular solution with value one at the
respective axis, for \(i=L,R\). Then on each half it depends
holomorphically on (5) and
\[
 \|w_i\|_\infty+\|w_i'\|_\infty<M,\qquad
           |(w_i(0),w_i'(0))|_1>M^{-1}.                       \tag{6}
\]
The zero in (6) is the center in the original \(x\) coordinate.
Indeed for \(0\le y\le h=10^{-12}b_*c\), the integral of (4)
from the axis gives
\[
             |w_{i,y}|\le\frac{10^6}{b_*c}
                             \sup_{[0,y]}|w_i|.
\]
Use \(|D(s)|\le5(s/y)l(y)\) for \(s\le y\). Integrating once
more is a contraction, with \(|w_i-1|<.01\). Holomorphic dependence
follows by iteration, and holds for the first derivative by factoring
the endpoint zero as in [the regular integral
construction](BIFURCATION.md#2-exact-integral-formulation).
From \(h\) through 1 propagate the vector
\((w_i,\sqrt{b_*l}\, w_{i,y})\). Its matrix in the 1-norm has
bound
\[
           400/\sqrt{b_* l}+100/y .
\]
The initial vector norm is between .99 and 4. By (3),
\(\log(1/h)<50N\) and
\((2+\log(1/c))/\sqrt{b_*}<130N\). The latter bounds
\(\int_h^1 dy/\sqrt{b_* l}\) by splitting at \(c\).
Gronwall in both directions costs at most \(e^{57000N}\).
Conversion to the unscaled derivative costs at most
\(10^6/(b_* c)\), proving (6).

At the supplied profile write \(W=G_*'''/G_*=\alpha_*w\)
where \(w=w_L\) on the left and \(w=\beta_*w_R\) on the right.
Matching at zero gives \(M^{-2}<|\beta_*|<M^2\) by (6).
Crucially, small mean absolute error controls the amplitude
at the **larger-slope** axis. In fact
\[
       |\alpha_*|< Md,\qquad \|f_*\|_\infty<M^6 d.              \tag{7}
\]
At the left end
\(G_*''=-3b_*D_*'\alpha_*/10\) with \(D_*'\ge2\).
On \(0\le y\le h=10^{-12}b_*\) the third derivative has modulus
at most \(2|\alpha_*|\). Thus \(F''\) has one sign and modulus
at least \(b_*|\alpha_*|/2\). Test it against
\((y/h)^2(1-y/h)^2\), of integral \(h/30\), with second derivative
bounded by \(2/h^2\). Integration by parts gives
\(|\alpha_*|\le240d/(b_*h^3)<Md\). Finally the undifferentiated
jet equation says
\[
          f_*''=-\alpha_*(D_*w'+3D_*'w)/10 .
\]
This and (6) give (7) by integrating twice and projecting off
the affine part. On \([-1,1]\) that inverse has sup norm at most
7, by integrating from the left and using the projection bound.

## 3. A single chart reaching zero amplitude

Let \(v_i=(w_i(0),w_i'(0))\), both derivatives now taken in \(x\).
Set \(H=\det(v_L,v_R)\). The usual differentiated Wronskian gives
\[
  H_*=0,\qquad
  |H_{E,*}|=\frac{\int_{-1}^1 D_*^3 w^2\,dx}
                  {D_*(0)^4|\beta_*|}>M^{-4}.
\]
Indeed \((D^4(w_i w_{i,E}'-w_i'w_{i,E}))'=-D^3 w_i^2\).
Use \(v_L=\beta_* v_R\) at the center. For the lower bound restrict
to \(h/2\le y\le h\) on the left, where the integral exceeds
\((h/2)(h/6)^3/4>M^{-1}\).

On the half-sized domain (5), the first derivatives of \(v_i,H\)
and the first derivative of \(H_E\) have norms at most \(M^6\).
This follows by Cauchy on disks of radius \(1/(8M)\) in unit
directions, since \(|H|<M^2\). Use the sum of the absolute
scalar changes and the sup norm change for parameter distances.
Therefore on
\[
 |E-E_*|\le M^{-14},\qquad |t-t_*|+\|f-f_*\|_\infty<M^{-26}
\]
the iteration \(E\mapsto E-H/H_{E,*}\) is a contraction of the
closed scalar disk into itself. Its derivative is bounded by
\(2M^{-4}\) and its shift at the center by \(M^{-16}\).
This gives a holomorphic root \(E(t,f)\). At this root the two
solutions join with some \(\beta\) of modulus below \(M^2\) by (6).
The multiplier is holomorphic, since one can divide by a
nonvanishing component of \(v_R\) locally and these quotients agree.

Use this joined \(w\) in the following map. Let \(\mathcal R(t,f)\)
denote the twice integrated function with zero affine projection and
second derivative \(-(D w'+3D'w)/10\). The map is holomorphic on
the indicated domain of \((t,f)\), with norm below \(M^5\) by (6)
and the integration bound. Its derivative has norm below \(M^{33}\)
on the half-sized domain. On
\[
             |t-t_*|<M^{-30},\qquad |\alpha|<M^{-40},            \tag{8}
\]
solve
\[
                     f=\alpha\mathcal R(t,f).
\]
The right side contracts the closed ball \(\|f\|_\infty\le M^{-30}\)
strictly inside itself, since (7) keeps it in the half-sized domain.
The unique solution is holomorphic, real on real data, and coincides
with the supplied profile at \((t_*,\alpha_*)\) by uniqueness in
both equations. At \(\alpha=0\) it is affine.

The reconstructed \(b=10/(3E), Q=bD, G=(1-b)/3+b(tx+f)\)
satisfy
\[
 Q''=6G-2,\qquad 10G''=-\alpha(Qw'+3Q'w),\qquad G'''=\alpha G w.
\]
The last identity follows by differentiation and (4). Regularity
up to the axes and continuity in every smooth norm follow by
the same factored integral formulas as in §2. In detail, \(f\)
is first \(C^2\) by construction, and the last equation gains
derivatives once \(w\) is regular. Factoring \(D/y\) in the
endpoint representation for \(w'\) preserves \(C^k\) estimates when
\(f\) and \(w\) are \(C^k\), yielding the induction. Real data give
positive \(D\) in the interior and two simple axes throughout (8).
Each real mode has exactly \(n\) interior zeros by continuity,
nonvanishing at the ends and uniqueness of the interior equation.

## 4. Staying on the positive side at extreme tilt

At \(\alpha=0\) the root is \(E_n(t)\) of
[the affine spectral family](BIFURCATION.md#4-the-admissible-part-of-each-curve),
by its nodal count. The spectral comparison does not require affine
admissibility. Thus \(b_n(t)=10/(3E_n(t))\le4/7\) for all
\(|t|<1\), and \(b_n'(t)\ge0\) for \(t\ge0\). Also
\(b_n(t)>b_*/2\) on the real part of (8) by the bound on \(E-E_*\).

On the complex domain (8), \(|b|<2\) and
\(\|G\|_\infty<5\). On the half-sized domain Cauchy gives
\[
     \|G_\alpha\|_\infty<M^{42},\qquad
                   \|G_{t\alpha}\|_\infty<M^{73}.
\]
If \(t_*\le1/10\), reduce \(\alpha\) linearly to zero at fixed
\(t_*\). At zero amplitude the minimum exceeds .08, since
\((1-4/7)/3-(4/7)/10>.08\); the variation is at most \(M^{-37}\).

For \(t_*>1/10\) vary both parameters, for \(0\le u\le1\),
\[
     t=t_*-M^{-31}u,\qquad \alpha=(1-u)\alpha_*.
\]
At zero amplitude throughout this range of tilts,
\[
 G_t(-1)=-b_n(t)-(1/3+t)b_n'(t)\le-b_*/2.
\]
The change in this partial derivative at nonzero amplitude
is at most \(M^{-6}\), using (7). Hence along the path
\[
      \frac{d}{du}G(-1)\ge M^{-31}(b_*/2-M^{-6})-M^{-37}>0 .
\]
Moreover \(G\) is increasing in \(x\) throughout. Indeed
\(G'=b(t+f')\), and the second-derivative formula for the fixed
point gives \(\|f''\|_\infty\le M^5|\alpha|\). The mean value theorem
and the sup bound give
\(\|f'\|_\infty\le\|f\|_\infty+2\|f''\|_\infty<.01\).
Thus \(G>0\) even if the initial minimum was arbitrarily small.

In either case the [zero-angular-constant obstruction](ZERO_ATTACHMENT.md#3-positivity-by-excluding-a-zero-angular-constant)
keeps \(K>0\) and \(P>0\) on the whole path, by continuity from
the given regular solution. The nonzero amplitudes have the original
sign since \(w_L(-1)=1\); after undoing reflection, the other
endpoint has the corresponding fixed sign too. This proves (1).

## 5. Keeping the angular constant fixed below resonance

In fact, for (1) with \(K<K_n\), where \(K_n\) is the homogeneous
order-\(n\) value, the path can always be chosen at the **same**
\(K\). To prove this write the angular constant on (8) as the
left-axis polynomial
\[
 g=G(-1),\quad k=Q'(-1),\quad p=kG'(-1)+2g(1-g),\qquad
 \mathcal K=2gp[k^2G''(-1)+2(1-g)(p-g)] .
\]
This [jet formula](INTERIOR_ENDS.md#4-control-of-the-moment-at-the-vanishing-axis)
extends holomorphically across \(g=0\). Indeed all its inputs
are holomorphic on (8) by construction. Its size is below \(M\),
using \(|g|<5, |k|<20, |G'(-1)|<10, |G''(-1)|<1\).
For the derivative of complex \(f\) use integration of \(f''\)
and the difference quotient over the whole interval. Thus Cauchy gives
\[
 |\mathcal K_\alpha|<M^{42},\qquad
            |\mathcal K_{t\alpha}|<M^{73}
\]
on the half-sized domain.

### Nonzero tilt away from the central interval

Suppose \(t_*\ge M^{-1}\). Take the rectangle
\(|t-t_*|\le M^{-31},\ |\alpha|\le|\alpha_*|\) in real parameters.
At \(\alpha=0\), set \(\bar m=(1-b_n(t))/3\),
\(\bar a=t b_n(t)\). We have
\[
 1/7\le\bar m\le1/3,\qquad
     0<\bar a\le\bar m+.001,\quad \bar a<.34 .
\]
Indeed \(|b_n(t)-b_*|< M^{-14}\) by the scalar root bound in
§3 and \(b_*t_*<m_*\), where \(m_*\) is the actual mean.
At this affine profile the polynomial \(\mathcal K\) equals
\(K_0(\bar m,\bar a)\), even beyond the positivity threshold,
by polynomial continuation. There \(\partial_m K_0\ge0\).
On the admissible side this follows from the [slope
comparison](ADS_ANGULAR.md#5-consequences-for-the-slope-projection).
On \(m\le a\le m+.001\) use
\[
 \partial_m K_0/8=(1-4m)(m^2-a^2)((1-m)^2-a^2)
                     +2m(1-2m)^2(m(1-m)+a^2)>0.
\]
Also \(-\partial_a K_0=16m(1-2m)a((1-m)^2+m^2-2a^2)>a/10\).
Since \(b_n'(t)\ge0\), we obtain
\[
 \mathcal K_t(t,0)\le-t b_n(t)^2/10<-M^{-4} .
\]
Here \(t\ge1/(2M)\) and \(b_n(t)>b_*/2>1/M\).
Throughout the rectangle we therefore have
\(\mathcal K_t<-M^{-4}/2\), since \(|\alpha_*|<M^{-79}\).

Vary \(\alpha\) to zero. At \(t_*\) the discrepancy from the target
value is at most \(M^{-37}\). Moving \(t\) by \(M^{-31}\) to
either edge changes the value by at least \(M^{-35}/2\)
in the respective direction. Thus there is a unique smooth choice
of \(t\) in the rectangle at every amplitude preserving the value.
On this path \(G'>0\) since \(t\ge1/(2M)\) and
\(\|f'\|_\infty<M^{-29}\), by the same bounds as in §4.
Its left value cannot reach zero because \(\mathcal K=K>0\).
The reconstruction therefore stays admissible, and at zero
amplitude we reach an affine resonance. This construction works
for these tilts without having to assume \(K<K_n\) separately.

### Central interval

For \(0\le t_*<M^{-1}\), comparison of the affine Rayleigh
quotients in (4) with those at zero gives
\[
       |E_n(t_*)/E_n(0)-1|\le 20t_*.
\]
In detail the derivative quotient is multiplied by factors between
\((1-t_*)^4/(1+t_*)^3\) and \((1+t_*)^4/(1-t_*)^3\).
They differ from one by at most \(10t_*\) for \(t_*\le.01\).
The potential is \(28/3-28t_* x\) and \(E_n(0)\ge28/3\).
Apply min–max on the common form domain. Hence
\(|b_n(t_*)-b_n(0)|< 30/M\). The polynomial \(K_0\) then gives
\[
        |K-K_n|<10^6/M
\]
by the amplitude estimate and bounding both partial derivatives
by 1000 on \(0\le m,a\le1\). Since \(K_n>.001\) and
\(b_n(0)=10/(3(n+3)(n+4)-8)>1/(10N^2)\), this discrepancy
is smaller than \(10^{-10}b_n(0)^2 K_n\).
The [certified upper intervals](FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
at every order contain this entire range below \(K_n\).
Their circle with two marks gives the required fixed-level path
on either sign. This completes the strengthened assertion.

## Reproducibility and scope

Run `python3 -B effective_affine.py` with SymPy and assertions enabled.
The [scalar checks](effective_affine_replay.txt) verify identities,
estimates and power margins. The spectral, analytic and continuity
arguments above are written proofs outside Lean.
