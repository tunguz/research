# Derivative signs through arbitrarily long vertex passages

Use the limiting offsets \(B_i\) of [the zero angular
calculation](tilt_zero.md). On each of the following ends put
\(\eta=t\) or \(1/t\) as indicated. The radial jet \(m\) varies
along the stable cap.

| Index | Curve | \((g,P_0,D_0)/m\) | \(\eta\) | Proven range |
|---|---|---|---|---|
| 0 | B | \((1,0,\eta)\) | \(t\) | \(0<\eta\le2^{-19}\) |
| 1 | C\(_+\) | \((0,1,2\eta)\) | \(t\) | \(0<\eta\le2^{-21}\) |
| 2 | B | \((\eta,0,1)\) | \(1/t\) | \(0<\eta\le2^{-17}\) |
| 3 | C\(_-\) | \((0,\eta/2,1)\) | \(1/t\) | \(0<\eta\le2^{-19}\) |

**Theorem.** On all four ranges,
\[
                \tfrac12<-\frac{dB_i}{d\log\eta}<2 .
\]
Thus \(t B_i'(t)\) is negative on rows 0 and 1 and positive on
rows 2 and 3. Every range overlaps the corresponding
[finite passage calculation](ends_passage.md). This closes the four
vertex ends. The double end \(t=1\) is a separate question.

This is a computer-assisted proof outside Lean. The [replay](ends_vertex.py)
uses SymPy and a C++17 compiler. From the problem directory run

~~~sh
python3 -B research/detached/general/ends_vertex.py
~~~

## 1. Two finite charts

Use the [face equations and eigenbasis](../../../TAIL_FACES.md#vertex).
Write \(\nu=(\sqrt5-1)/2,\ c=3/[2(2+\nu)]\), and
\[
 \begin{pmatrix}R\\p\\L\\H\end{pmatrix}
 = \begin{pmatrix}1\\1\\0\\1\end{pmatrix}
 + M\begin{pmatrix}u\\v\\w\\L\end{pmatrix},\qquad
 M=\begin{pmatrix}
 c&\nu&0&1/4\\
 3/2&2\nu-1&1&7/8\\
 0&0&0&1\\
 -c/(1+\nu)&1&1&-5/8
 \end{pmatrix}.
\]
Use \(Y=(u,v,w),\ y=(v,w),\ L_*=1/1024\). All norms below on
these coordinates and on input pairs are maximum norms. The two
charts are verified in Section 4.

**Entrance.** Integrate from the axis to \(x=1/8\), then for a fixed
physical time in each row, approximately \(6,7.125,8.5,8.5\).
Set \(\Lambda=\log q\) there, where \(q=\sqrt Q\).
Use \(m=m_c+d_m\xi,\ \eta=d_\eta\zeta\) with positive scales.
The verifier checks \(.79d_\eta\) exceeds the listed upper endpoint.
The resulting map on the unit bidisk has
\[
 u=.026\xi+r_u,\quad L=.0012\zeta+r_L.
\]
The following are strict bounds. Derivatives use the input max norm
on the smaller bidisk of radius \(.93\).

| Function | Bound on unit bidisk | Derivative bound |
|---|---|---|
| \(r_u\) | .0009 | .0014 |
| \(r_L\) | .000021 | .000061 |
| \(y\) | .0034 | .00018 |
| \(\Lambda\) | — | .028 |

For \(|u|\le.023,\ |L|\le L_*\), solve for \((\xi,\zeta)\) by
subtracting the remainders and dividing by the two linear
coefficients. This preserves the smaller bidisk strictly, with
Lipschitz constant below \(.06\). Consequently \(y=F(u,L)\)
and \(\Lambda=\Lambda(u,L)\) are analytic. For
\(d=\max(|\delta u|/.026,|\delta L|/.0012)\) one has
\[
 \|(\delta\xi,\delta\zeta)\|\le1.065d,\qquad
 \|\delta F\|\le.0002d,\qquad |\delta\Lambda|\le.03d .           \tag{1}
\]
The flux formula at the first cut has an exact factor \(\eta\) in
\(L\), and \(L'=LH\) preserves that vanishing. Thus on the unit bidisk
\[
                 L=.0012\zeta(1+b),\qquad |b|\le.0175 .
\]
Indeed \(r_L\) vanishes at \(\zeta=0\), so divide by \(\zeta\)
using Schwarz's lemma. On the smaller bidisk \(\|Db\|\le.25\) by
Cauchy on lines. In particular real \(L>0\) gives \(\eta>0\).

**Exit.** On \(L=L_*\), there is a stable shot to \(E_+\) given by
\(u=U(y)\). Its remaining offset for \(q=1\) at this section is
\(A(y)\). On \(\|y\|\le.0035\),
\[
        |U|<.020,\qquad \|DU\|<.21,\qquad \|DA\|<22.             \tag{2}
\]
For arbitrary positive \(q\) the offset is \(\log q+A(y)\) up to
a choice of phase lift. This follows from the
[scale and phase formula](tilt_tail.md#2-from-the-two-complex-coordinates-to-the-offset).

## 2. Joining the charts

Prescribe any duration \(T\ge0\) in log-\(L\) time \(s=\log(L/L_*)\).
Thus \(-T\le s\le0,\ L=L_* e^s\). Write the face field in physical
time as \(f(R,p,L,H)\). The first three components of \(M^{-1}f/H\)
give
\[
 Y'=D Y+N(Y,L),\qquad D=\operatorname{diag}(\nu,-1-\nu,-1),
 \qquad (\log q)'=R/H .
\]
Here primes mean \(s\)-derivatives. On the box
\[
                 |u|\le.023,\quad \|y\|\le.0035,\quad 0\le L\le L_*
\]
the following bounds hold, with derivatives at fixed \(L\).
\[
 \begin{gathered}
 H>.98,\quad |R/H-1|<.04,\quad \|D_Y(R/H)\|<2.5,\\
 \|N\|<.0003,\quad \|D_YN\|<.06,\qquad
 |u'|<.015,\quad \|y'\|<.006 .
 \end{gathered}                                                \tag{3}
\]
The replay expands the polynomials \(H-1,\ R-H\) and the first
three components of \(M^{-1}f-H\,\operatorname{diag}(D,1)(Y,L)\).
It sums absolute monomials and absolute derivative monomials at
the box radii and applies the quotient rule.

Take boundary conditions
\[
        y(-T)=F(u(-T),L_*e^{-T}),\qquad u(0)=U(y(0)).
\]
Integrate \(u\) backwards and \(y\) forwards with the diagonal
exponentials, evaluating all nonlinearities and boundary maps at
the old path. Each updated component is bounded by the maximum
of its boundary bound and \(.0003\) divided by its absolute
linear rate. This preserves the box. The Lipschitz constants in
the path sup norm are at most
\[
          .21+.06/\nu<.31,\qquad .0002/.026+.06<.068 .
\]
This constructs a unique path in the box for every duration,
depending smoothly on \(T\) by rescaling to a fixed interval
and using the contraction. At \(T=0\) use the same integral
equations with zero integral terms. The real charts give a regular
positive cap through to \(E_+\), since \(L>0\) and the positive
initial \(G\) is preserved by \(G'=G(p-H)/3\) in physical time.
[Uniqueness on each face ray](../../../TAIL_FACES.md#6-uniqueness-and-topology)
identifies the offset with the required \(B_i\).

## 3. Differentiation with the exit section fixed

Write \(Z=(Z_u,Z_y)=\partial_T Y\) at **fixed \(s\)**, and
\(C=\sup\|Z\|\). The field depends on \(s\) through \(L_*e^s\),
independent of \(T\). Thus \(Z'=DZ+(D_Y N)Z\), and
\[
 Z_u(0)=DU\,Z_y(0),\qquad
 Z_y(-T)=y'(-T)+DF\big(Z_u(-T)-u'(-T),-L_*e^{-T}\big).
\]
The last formula includes the motion of the entrance section.
From (1) and (3),
\[
 \|Z_y(-T)\|
 \le .006+.0002\max((C+.015)/.026,L_*/.0012)
 \le .0062+.008C.
\]
Variation of constants gives \(C\le\max(.31C,.0062+.068C)\).
Hence \(C<.007,\ \|Z_y(-T)\|<.0064\), and the actual variation
of the entrance data has \(d<1\). There is also a length-independent
integral bound. For \(W=\int_{-T}^0\|Z\|\,ds\), integrate the
exponential kernels, using rate at least one for the pair \(Z_y\).
Then
\[
 W\le .21C/\nu+.0064+.06(1+1/\nu)W,\qquad W<.02 .
\]

Along this family,
\[
 B_i=\Lambda(u(-T),L_*e^{-T})+\int_{-T}^0 R/H\,ds+A(y(0))
       +\mathrm{constant}.
\]
Only local phase lifts are needed. By (1)–(3) and the moving lower
limit,
\[
 \left|\frac{dB_i}{dT}-1\right|
 \le .03+.04+2.5W+22C<.30 .
\]
Meanwhile \(\eta=d_\eta L_*e^{-T}/(.0012(1+b))\), so
\[
 \left|\frac{d\log\eta}{dT}+1\right|
 \le .25\cdot1.065/(1-.0175)<.28.
\]
Therefore \(\eta\) decreases strictly to zero, starting above
\(.79d_\eta\). Dividing the two derivative bounds proves the theorem
on the stated ranges.

## 4. Validating the finite charts

The [C++ checker](ends_vertex.cpp) uses the [offset solver](tilt_offset.cpp)
with a [two-variable polynomial enclosure](ends_vertex.hpp).
It uses the same [binary64 arithmetic assumptions](tilt_offset.md#5-arithmetic-and-replay).
Polynomials retain total degrees through six. On the unit bidisk
use the sum of absolute coefficients plus a uniform analytic
remainder. Multiplication charges omitted products, old errors and
\(2^{-45}\) times the product of the norms. Each retained coefficient
uses at most 28 products and additions. This allowance exceeds
the usual relative accumulation bound with 56 operations. Addition
uses \(2^{-51}\) times the absolute coefficient sum of the result.
All positive bounds have the same outward guards as the original
solver. Inverses and square roots use polynomial guesses followed
by residual division with a checked positive denominator. For a
square root both the argument and the approximate root are in
the right half-plane.

**Entrance verification.** The checker uses the
[flux and cap series](ends_passage.md#1-computing-the-small-variable-at-the-first-cut)
on the bidisk. It checks the real ranges for the cap positivity
proof. Positive \(\eta\) suffices for that proof, and the series
provide analytic continuation across zero for the estimates.
Each subsequent step uses the original degree-21 time expansion
in equilibrium coordinates, transforming to and from the vertex
coordinates above. The step sizes are fixed across the bidisk.
To reduce accumulated error, advance the retained input polynomial
alone. Bound the effect of the old remainder by the step Jacobian
on a box containing all joining segments, in vertex coordinates.
Apply the same procedure to the integral of \(R-1/2\). For the
derivative of \(\Lambda\), add the derivative bound for
\(\tfrac12\log Q\) at the cut. Each polynomial derivative norm is
bounded by summing degree times absolute coefficient. Add the
uniform remainder divided by \(.069\) by Cauchy on lines. The
named decimal linear coefficients are enclosed with an extra
\(10^{-16}\) absolute allowance.

**Exit verification.** Use the [multiple shooting inverse](tilt_offset.md#2-a-posteriori-inverse-estimate)
on \(\|y\|\le31/8192\), now solving for \(u\) at fixed \(L=L_*\).
The starting state is the affine transform given by \(M\), so its
radial derivative is independent of \(y\). The starting \(q\) is one.
Every step, projection and terminal error test works on the bidisk
by the same sup norm inequalities as on the disk. The solver checks
\(|U|<.020\) and deviations from constants below \(.000057\) for
\(U\) and \(.0062\) for \(A\). For the latter it adds to the verified
offset error the sum of absolute nonconstant scale coefficients
and \(.517\) times the combined nonconstant oscillator sums divided
by the verified oscillator lower bound. This controls the logarithms
along straight segments to the constant terms. Cauchy on lines with
margin \(31/8192-.0035\) gives (2).
