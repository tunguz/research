# Incoming cones through \(d=.68\)

Use [the preceding incoming theorem](BROADER_CONE.md), including
the canonical notation \(z=d^2=3m-1\), \(M=-U\),
\(B=Z+dRE/2\), \(X=U+.75zE^2\), \(Y=p+1.5dEB\),
\(D_1=\delta Y+L\delta X\).

**Computer-assisted theorem.** For a nonconstant regular stable
shot, at a cut with \(R\le1.10\) choose a row such that
\(d_-\le d\le d_+\), \(M\le M_*\), \(p\le p_*\), \(|E|\le E_*\).

| \(d_-\) | \(d_+\) | \(M_*\) | \(p_*\) | \(E_*\) | \(l\) | \(g\) |
|---:|---:|---:|---:|---:|---:|---:|
| .61 | .65 | .16 | .33 | 36/64 | .19 | .85 |
| .64 | .68 | .12 | .22 | 31/64 | .16 | .80 |

Then
\[
                 -l\le (Y-Mf+.75zLE^2)/(zM)\le g .
\]
For a variation at fixed \(m\), sufficient conditions for
transversality at this cut are
\[
 \begin{gathered}
 D_1\ne0,\quad |\delta X|\le K|D_1|,\quad
 |Y\delta R|\le(A_0-b_r\sqrt M-\alpha(1+R))|D_1|,\\
 M\big(H^2(\delta E)^2+(\delta B)^2\big)\le C^2 D_1^2 ,
 \end{gathered}
\]
using the same row throughout.

| \(d_+\) | \(K\) | \(C\) | \(A_0\) | \(b_r\) | \(\alpha\) |
|---:|---:|---:|---:|---:|---:|
| .65 | .87 | .72 | 1.43 | .77 | .42 |
| .68 | .84 | .68 | 1.32 | .68 | .43 |

The cut may have negative \(R\). The theorem does not imply that
any particular initial data reach it. This verification is outside Lean.

## 1. State and growth estimates

The [replay](verify_higher_cone.py) uses the [same expansion and
state tests](BROADER_CONE.md#1-stable-states) with 160 equal bins
in \(d\) through \(d_+\) starting at zero, 16 bins of width \(1/n\)
in \(M\) through \(16/n>M_*\), and bins of width \(1/64\) in \(E\).
The results are \(F<1.20\), \(D_{UU}/2>.20\), \(b_0>.28\),
\(|b_1|<\beta\), \(b_2>b\Omega^2\), \(\Omega^2>O\),
\(.75d/\Omega<v\) with the following parameters. The column
\(M_g\) gives the threshold for the growth test below.

| \(d_+\) | \(n\) | \(\beta\) | \(b\) | \(O\) | \(v\) | \(M_g\) |
|---:|---:|---:|---:|---:|---:|---:|
| .65 | 99 | .65 | 2.08 | 2.20 | .33 | .04 |
| .68 | 128 | .75 | 2.07 | 2.10 | .36 | .0025 |

With \(\lambda=\beta E_*-.28>0\), these bounds give
\[
 D=-2M+M^2(b_0+b_1E)+b_2 E^2
    \ge-2M-\lambda M^2+b\Omega^2 E^2.
\]
The driver checks exactly that
\[
         -2M_*-\lambda M_*^2+bOE_*^2>2.2(p_*+1.10M_*).
\]
Thus \(R'=F-R^2,\ M'=-p<0,\ p'\le Rp\) and \(2Rp=D+3Z^2\)
prevent angular exit just as before. In particular the state
bounds used in the barrier proof persist, with
\(p\le p_*+1.10M_*\).

For the [contact and variation calculation](BROADER_CONE.md#2-contact-and-variation)
enlarge the initial interval for the normalized angular radius to
\([0,2]\). Indeed at or between the barriers one has
\[
 \frac{\Omega^2 E^2+Z^2}{M}\le
 \frac{2+\lambda M_*+2.2(1+d_+^2g)}{b-2.2v}<4 .
\]
The upper bounds on the right are less than 3.696 and 3.931,
respectively. Also \(g>1/O\) and \(-l<0\), so the late barrier
signs hold. On the indicated closed angular bands the calculation
checks contact signs and every inward cone face for all
\(0\le M\le M_*\), with the full radial derivative correction.
As in the preceding proof, \(Y/M>.25\) and the normalized
coefficients are bounded, preventing \(D_1\) from vanishing at
finite time. The growth check \(D_1'/D_1>.005\) is imposed for
\(M<M_g\). Since \(M\to0\), that suffices to rule out decay
of a stable tangent.

## 2. Replay

Run both rows or select one by its upper endpoint in hundredths.
The Python 3 driver checks the upstream digest, verifies rational
margins and compiles with Clang C++20 in a temporary directory.
The [binary64 and subdivision assumptions](BROADER_CONE.md#3-replay)
are unchanged.

~~~sh
python3 -B verify_higher_cone.py
python3 -B verify_higher_cone.py --row 65
~~~

| \(d_+\) | Cone cells | Leaves |
|---:|---:|---:|
| .65 | 1,093,838 | 546,935 |
| .68 | 717,350 | 358,691 |
