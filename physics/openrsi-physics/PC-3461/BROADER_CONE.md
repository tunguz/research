# Incoming cones for \(.48\le d\le .62\)

Use [the canonical coordinates](HALF_CONE.md) with \(z=3m-1=d^2\),
\(M=-U\), \(\Omega^2=6-8m\) and
\[
 \begin{gathered}
 h=m(1-m)/(2-m),\qquad f=\sqrt{1-hM},\qquad L=(1-1.5hM)/f,\\
 H^2=\Omega^2-zR^2/4,\qquad B=Z+dRE/2,\qquad
 X=U+.75zE^2,\qquad Y=p+1.5dEB,\qquad D_1=\delta Y+L\delta X.
 \end{gathered}
\]
The coordinate \(X\) here differs from the initial jet variable.

**Computer-assisted theorem.** At a cut of a nonconstant regular
stable shot suppose \(R\le1.10\), and choose a row of the following
table such that \(d_-\le d\le d_+\), \(M\le M_*\), \(p\le p_*\) and
\(|E|\le E_*\). In particular, negative \(R\) is allowed.

| \(d_-\) | \(d_+\) | \(M_*\) | \(p_*\) | \(E_*\) | \(l\) | \(g\) |
|---:|---:|---:|---:|---:|---:|---:|
| .48 | .54 | .40 | .84 | 52/64 | .29 | .94 |
| .53 | .58 | .32 | .62 | 47/64 | .24 | .92 |
| .57 | .60 | .23 | .51 | 42/64 | .22 | .90 |
| .57 | .62 | .21 | .43 | 40/64 | .22 | .90 |

Then the cut satisfies
\[
          -l\le w=\frac{Y-Mf+.75zLE^2}{zM}\le g.                \tag{1}
\]
For a variation at fixed \(m\), the following inequalities are
sufficient for transversality to the stable manifold. Use the row
with the same \(d_+\).
\[
 \begin{gathered}
 D_1\ne0,\qquad |\delta X|\le K|D_1|,\qquad
 |Y\delta R|\le (A_0-b_r\sqrt M-\alpha(1+R))|D_1|,\\
 M\big(H^2(\delta E)^2+(\delta B)^2\big)\le C^2D_1^2 .
 \end{gathered}                                                   \tag{2}
\]

| \(d_+\) | \(K\) | \(C\) | \(A_0\) | \(b_r\) | \(\alpha\) |
|---:|---:|---:|---:|---:|---:|
| .54 | .91 | .85 | 1.87 | .95 | .28 |
| .58 | .90 | .78 | 1.68 | .86 | .34 |
| .60 | .88 | .73 | 1.58 | .77 | .37 |
| .62 | .88 | .76 | 1.54 | .83 | .40 |

These are conditional tests. Reaching the cut and enclosing a
specific variation require separate arguments. The verification
here is outside Lean.

## 1. Stable states

Use the [exact potential expansion](ALL_CONE.md#1-stable-states)
\[
 D=-2M+M^2(b_0+b_1E)+b_2E^2,\quad F=D_U/2 .
\]
The [interval check](verify_broader_cone.py) gives
\[
 F<1.20,\quad D_{UU}/2>.20,\quad b_0>.28,\quad |b_1|<\beta,\quad
 b_2>b\Omega^2,\quad \Omega^2>O,\quad .75d/\Omega<v
\]
on \(0\le d\le d_+\), \(0\le M\le M_*\), \(|E|\le E_*\).
It uses 160 equal bins in \(d\), 16 bins in \(M\) with consecutive
endpoints \(j/n\) through \(16/n>M_*\), and bins of width \(1/64\)
in \(E\). Adjacent bins share endpoints.

| \(d_+\) | \(n\) | \(\beta\) | \(b\) | \(O\) | \(v\) |
|---:|---:|---:|---:|---:|---:|
| .54 | 38 | .44 | 2.16 | 2.55 | .26 |
| .58 | 47 | .48 | 2.14 | 2.43 | .29 |
| .60 | 64 | .53 | 2.11 | 2.37 | .30 |
| .62 | 64 | .56 | 2.11 | 2.30 | .31 |

Allow a loss \(\lambda=\beta E_*-.28>0\) in the coefficient of
\(M^2\). Then
\[
             D\ge-2M-\lambda M^2+b\Omega^2 E^2 .               \tag{3}
\]
Up to an angular exit, \(R'=F-R^2\), \(M'=-p<0\) and \(p'\le Rp\)
give \(R\le 1.10\), \(M\le M_*\), \(p\le p_*+1.10 M_*\).
At \(|E|=E_*\) the energy identity would imply
\[
  2Rp=D+3Z^2\ge-2M_*-\lambda M_*^2+bOE_*^2
                  >2.2(p_*+1.10 M_*)\ge 2Rp .
\]
The driver checks the strict inequality by rational arithmetic.
Thus all these bounds persist. The lower bound \(R>-1\) follows
from the [global comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).

## 2. Contact and variation

The [late-time barrier argument](ALL_CONE.md#1-stable-states)
applies since \(-l<0\) and \(g>1/O\). At either contact or between
the barriers set \(t^2=(\Omega^2 E^2+Z^2)/M\). For \(R\ge0\), the
definition of \(w\), positivity of \(L\) and the elementary bound
\(2\Omega|EZ|\le\Omega^2E^2+Z^2\) give
\[
               p/M\le 1+d_+^2g+vt^2 .
\]
For \(R<0\) use \(2Rp<0\). In either case (3) and \(b<3\) yield
\[
    t^2\le\frac{2+\lambda M_*+2.2(1+d_+^2g)}{b-2.2v}<1.875^2 .
\]
The denominator and last inequality are checked exactly.

On each closed band \([d_-,d_+]\) the replay uses the energy identity
to tighten the enclosure of \(t\). It verifies the two contact
signs in [the original argument](ALL_CONE.md#1-stable-states),
which propagate (1) backward from late times to the cut. It then
checks all [inward face inequalities](ALL_CONE.md#2-the-cone) for
(2), including the [radial correction](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance)
\(-\alpha R'\). These hold over the whole allowed range of \(M\).

We only require \(D_1'/D_1>.005\) on \(M<.04\).
As in [the preceding late growth argument](HALF_CONE.md#2-barriers-and-variation),
the normalized coefficients are bounded on the full cone. In
particular the checker verifies \(Y/M>.25\), and the normalized
Taylor remainders extend to \(M=0\). Thus \(D_1\) cannot reach
zero in finite time while the ratios remain in the cone. The
inward face inequalities preserve (2). Since \(M\to0\), the
growth bound eventually holds forever, contradicting decay of a
stable tangent.

## 3. Replay

Use Python 3 and Clang C++20 with the [same arithmetic assumptions](UNIFORM_MODE.md#6-replay).
Run all four rows or select one by its upper endpoint in hundredths.

~~~sh
python3 -B verify_broader_cone.py
python3 -B verify_broader_cone.py --row 58
~~~

The driver checks the digest of the incoming source and compiles
in a temporary directory. For the state direction in the energy
substitution, the rational parametrization
\(((1-u^2)/(1+u^2),2u/(1+u^2))\), \(-1\le u\le1\), covers the
right semicircle. Its negative covers the left semicircle. Each
starts from 16 bins in \(u\). The angular variation test retains
the full circle independently.

| \(d_+\) | Cone cells | Leaves |
|---:|---:|---:|
| .54 | 2,789,712 | 1,394,872 |
| .58 | 3,731,012 | 1,865,522 |
| .60 | 768,564 | 384,298 |
| .62 | 796,090 | 398,061 |
