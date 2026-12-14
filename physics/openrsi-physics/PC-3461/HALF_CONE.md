# A larger incoming cone through \(d=1/2\)

Use [the canonical notation](UNIFORM_MODE.md#1-three-incoming-cones)
of the absolute displacement proof, with \(z=d^2=3m-1\). In particular
\[
 \begin{gathered}
 M=-U,\quad h=m(1-m)/(2-m),\quad f=\sqrt{1-hM},\quad
 L=(1-1.5hM)/f,\quad H^2=\Omega^2-zR^2/4,\quad
 \Omega^2=6-8m,\\
 B=Z+dRE/2,\qquad X=U+.75zE^2,\qquad Y=p+1.5dEB,\qquad
 D_1=\delta Y+L\delta X.
 \end{gathered}
\]
Here \(X\) is a canonical coordinate, distinct from the initial
jet coordinate used for grid indexing.

**Computer-assisted theorem.** At a cut of a regular nonconstant
stable shot suppose that
\[
 0<d\le.50,\qquad M\le.36,\qquad p\le.78,\qquad
 |E|\le.75,\qquad R\le1.10 .
\]
The shot must satisfy
\[
        -.31\le \frac{Y-Mf+.75 zLE^2}{zM}\le 1 .               \tag{1}
\]
For a variation at fixed \(m\), sufficient conditions for
transversality to the stable manifold at this cut are
\[
 \begin{gathered}
  D_1\ne0,\quad |\delta X|\le.94|D_1|,\qquad
  |Y\delta R|\le(2.08-1.11\sqrt M-.21(1+R))|D_1|,\\
  M\big(H^2(\delta E)^2+(\delta B)^2\big)\le.96^2 D_1^2 .
 \end{gathered}                                                  \tag{2}
\]
This test includes negative \(R\). It does not assert that every
stable shot reaches such a cut. Its verification is outside Lean.

## 1. State bounds

We give a separate verification through \(d=.48\), where the
growth test also works immediately. Both use the full range
\(0<d\le d_*\). Use the expansion
\[
 D=-2M+M^2(b_0+b_1E)+b_2E^2
\]
and conventions from [the original incoming proof](ALL_CONE.md#1-stable-states).
The [replay](verify_half_cone.py) verifies
\[
 F<1.20,\quad D_{UU}/2>.20,\quad b_0>.28,\quad |b_1|<.37,
 \quad b_2>b\Omega^2,\quad \Omega^2>O,\quad .75d/\Omega<v
\]
using the following constants.

| \(d_*\) | \(b\) | \(O\) | \(v\) |
|---|---:|---:|---:|
| .48 | 2.20 | 2.71 | .22 |
| .50 | 2.22 | 2.66 | .24 |

The state check uses 80 equal bins in \(d\), 16 bins in \(M\)
with consecutive endpoints \(j/44\) through \(16/44>.36\),
and 96 bins in \(E\) of width \(1/64\). The grid includes the
full box with shared endpoints. Since \(.37(.75)<.28\),
we have \(D\ge-2M+b\Omega^2E^2\).

As in [the preceding proof](UNIFORM_MODE.md#1-three-incoming-cones),
\(R'=F-R^2\), \(M'=-p\) and \(p'\le Rp\). Thus
\(R\le1.10, M\le.36, p\le.78+1.10(.36)\) persist up to an
angular exit. Such an exit is impossible since at \(|E|=.75\),
\[
    D\ge-.72+bO(.75)^2>2.2(.78+1.10(.36))\ge 2Rp .
\]
This contradicts the energy identity \(2Rp=D+3Z^2\).
The [global comparison](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates)
gives \(R>-1\).

## 2. Barriers and variation

The late-time argument for (1) uses \(-.31<0\) and \(1>1/\Omega^2\).
At contact or between the barriers the earlier energy substitution
gives
\[
 \frac{\Omega^2E^2+Z^2}{M}\le
     \frac{2+2.2(1+d_*^2)}{b-2.2v}<1.875^2.
\]
Indeed for \(R\ge0\) we have \(p/M\le1+d_*^2+v(\Omega^2E^2+Z^2)/M\)
by expanding \(Y\), and for \(R<0\) use \(D+3Z^2<0\).

The replay checks the two strict contact signs and all
[variational faces](ALL_CONE.md#2-the-cone) with the
[radial derivative correction](ALL_MODE.md#1-a-transverse-cone-with-decreasing-radial-allowance)
of \(-.21R'\). The contact signs propagate (1) backward to
the cut, and the face tests give forward invariance of (2) as
long as \(D_1\ne0\).

For \(d\le.48\), the first run verifies \(D_1'/D_1>.005\)
in the full cone. For the second run only impose that test for
\(M<.16\). No face test is weakened. The same
[late growth argument](TAPERED_STRIP.md#1-a-cone-with-varying-widths)
suffices. While the ratios lie in (2), the normalized expression
for \(D_1'/D_1\) is bounded on the full region. In particular the
replay checks \(Y/M>.25\), and the coefficients of the normalized
expression have continuous extensions at \(M=0\) by the moment
identities in the original proof. Thus \(D_1\) cannot vanish in
finite time. Since \(M\to0\), the verified positive growth bound
holds eventually, contradicting decay of a stable tangent.

## 3. Replay

Run with Python 3 and Clang C++20, with the same arithmetic and
interval widening as in [the preceding replay](UNIFORM_MODE.md#6-replay).

~~~sh
python3 -B verify_half_cone.py
~~~

The two checks can also be run separately with `--row 48` or
`--row 50`. The driver verifies the digest of the upstream source,
checks the rational state margins, and generates both C++ checks
in a temporary directory. Each starts with 16 direction bins per
quarter rotation. The full replay gave the following counts.

| \(d_*\) | Cone cells | Leaves |
|---|---:|---:|
| .48 | 1,025,070 | 512,567 |
| .50 | 1,957,876 | 978,970 |
