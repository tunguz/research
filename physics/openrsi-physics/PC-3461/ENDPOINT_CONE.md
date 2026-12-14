# Constrained tangents at the small angular endpoint

Use [the radial energy test](ENERGY_CONE.md) and its canonical
coordinates for a regular nonconstant stable shot. Here
\(.67\le d=\sqrt{3m-1}\le.71\) and \(1/3<m<1/2\), allowing the
angular constant \(k(m)\) to tend to zero.

**Computer-assisted theorem.** Choose one row and suppose that at
the cut \(M\le M_*\), \(R\le R_*\).

| Row | \(M_*\) | \(R_*\) | \(H_*\) | \(l\) | \(g\) | \(K\) | \(C\) | \(A_0\) | \(b_r\) | \(\alpha\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | .19 | .024 | .20 | .15 | .77 | .94 | .86 | 1.40 | .79 | .46 |
| B | .21 | .14 | .28 | .16 | .77 | .95 | .90 | 1.45 | .87 | .46 |

For row A the radial condition can more generally be
\[
           R\le.9,\qquad M+1.1\max(R,0)p\le H_*,
\]
with the same bound on \(M\). Then
\[
              -l\le (Y-Mf+.75zLE^2)/(zM)\le g .
\]
For a fixed-\(m\) variation satisfying the linearized energy
constraint, the following conditions imply transversality.
\[
 \begin{gathered}
 D_1=\delta Y+L\delta X\ne0,\qquad |\delta X|\le K|D_1|,\\
 |Y\delta R|\le (A_0-b_r\sqrt M-\alpha(1+R))|D_1|,\qquad
 M(H^2(\delta E)^2+(\delta B)^2)\le C^2 D_1^2 .
 \end{gathered}                                                  \tag{1}
\]
The physical fixed-direction variation satisfies the constraint
since the axis family solves the energy identity at fixed \(m\).
This is an incoming test, conditional on reaching the indicated cut.
The proof is outside Lean.

## 1. Future states

Retain the [weighted variables and time](ENERGY_CONE.md#1-bounding-the-future-by-the-energy-at-the-cut)
\[
 T_0=e^{-hM},\qquad S=(1-T_0)/h,\qquad
 \rho=R/T_0,\qquad \mathcal H=S+\rho p .
\]
We distinguish the cap \(H_*\) on \(\mathcal H\) from the bound
\(M_*\) on \(M\). At the cut, \(1/T_0<1.05\), so \(\rho<1\)
and this persists. The same argument gives \(p<2M\) independent of
the bound on \(\mathcal H\). Thus at the cut
\[
        \mathcal H\le(1+2.1R_*)M_*\le H_*.
\]
The alternative condition in row A also gives this bound directly.
Since \(\dot{\mathcal H}\le0\) for \(\rho\ge0\), and
\(\mathcal H\le M\) for \(\rho\le0\), it persists.

The zero-deficit potential check of the previous proof still
applies since \(2H_*<(7/4)(1.98)/4\). Hence in the state tests,
with \(s=\sqrt M,\ x=E/s,\ y=Z/s,\ q=p/M,\ j=Y/M\),
\[
 \begin{gathered}
 |R|(1+hM)\le1,\quad 0<q<2,\quad t^2=\Omega^2x^2+y^2<4,\\
 7Mt^2\le8H_*,\qquad M(1-.09M+Rq)\le H_*\quad(R\ge0).
 \end{gathered}
\]
These are the only changes to the contact tests, so the same
backward argument gives both barriers.

### Additional decay at positive radius

For row B, put \(I_*=.25\), \(\eta=.68,\ \zeta=.32\) and
\[
     W=M-\eta zE^2+\zeta zdEZ,\qquad
     v=W/M=1-\eta z x^2+\zeta zdxy .
\]
For \(R>0\) the interval calculation verifies \(0<v<1.101\) and
\(-W'/M>v/2\) before applying the following extra restriction.
Here the prime is in canonical time. The [canonical equations](ADS_CANONICAL.md#1-coordinates-and-criterion)
give
\[
 -W'/M=q+2\eta dxy+\zeta z
      \left[dRxy+x(\Omega^2 x+zs V_x/6)-y^2\right].
\]
The coefficient \(V_x\) is the normalized remainder for \(D_E\)
in [the contact calculation](ALL_CONE.md#1-stable-states).

Since \(\dot W=W'/T_0\), while \(R>0\) we have
\[
 \frac{d}{d\theta}\log\left(W^4\frac{1+\rho}{1-\rho}\right)
  =4\dot W/W+2\dot\rho/(1-\rho^2)\le0 .
\]
At the beginning of each positive interval \(\rho\le1.05R_*\)
by the cut bound or by continuity at a zero. There \(W\le1.101M_*\).
The rational checks give
\[
   (1.101M_*)^4(1+1.05R_*)<I_*^4(1-1.05R_*).
\]
Consequently \(W^4(1+r)\le I_*^4(1-r)\) with \(r=R(1+hM)\le\rho\)
on every positive interval. This is the extra state restriction
for the tangent checks. On boxes crossing \(R=0\) the same test
cannot remove any nonpositive point, since the interval bound
\(0<v<1.101\) has already been checked and \(1.101M_*<I_*\).
In particular the extra restriction is never used to establish
its own decay or either contact sign.

## 2. The tangent constraint

Follow [the cone face calculation](ALL_CONE.md#2-the-cone),
normalizing the variation by a constant so \(D_1=1\) at the
instant under test. Write
\[
  k=\delta X,\quad T=Y\delta R,\quad \xi=sH\delta E,\quad
  \nu=s\delta B,\quad \widetilde y=y+dRx/2 .
\]
The differential of the energy is exactly
\[
 \begin{aligned}
 0=\mathcal C&=R\delta p+p\delta R-F\delta U-D_E\delta E/2-3Z\delta Z\\
  &=R+a_k k+a_T T+a_\xi\xi+a_\nu\nu,\\
 a_k&=-F-RL,\qquad a_T=1-.75zR x^2/j,\qquad a_\nu=-3\widetilde y,\\
 a_\xi&=\big(1.5zx(F-R^2/2)-D_E/(2s)\big)/H .
 \end{aligned}                                                   \tag{2}
\]
Indeed \(F=D_U/2\), and substitution gives
\[
 \begin{aligned}
 \delta p&=1-Lk-1.5d(x\nu+\widetilde y\xi/H),\\
 \delta U&=k-1.5zx\xi/H,\qquad
 s\delta Z=\nu-.5d(R\xi/H+xT/j).
 \end{aligned}
\]
Use \(D_E/(2s)=3\Omega^2 x+.5zs V_x\) from the original
Taylor expansion. The linearized identity is preserved under
the flow. No inequality on the stable states was differentiated.

### The two modified face tests

Write \(A_*=A_0-b_rs-\alpha(1+R)\). At \(k=iK\), \(i=\pm1\),
the old expression for \(KD_1'-ik'\) has the form
\(c_0+a_0T+b_0\xi\). Adding \(\lambda\mathcal C\) leaves its
value unchanged. A positive lower bound is certified whenever
\[
  c_0+\lambda(R+iKa_k)-A_*|a_0+\lambda a_T|
         -C\sqrt{(b_0+\lambda a_\xi)^2+(\lambda a_\nu)^2}>0 .
\]
One successful \(\lambda\) suffices separately on each face.

At the angular face put \((\xi,\nu)=C(n_1,n_2)\) on the unit circle.
Add to the original inward quadratic the term
\[
  \mu(a_\xi n_1+a_\nu n_2)
      \big[R+a_k k+a_TT+C(a_\xi n_1+a_\nu n_2)\big] .
\]
This vanishes on (2) and retains affine dependence on \(k,T\).
The **same** \(\mu\) must give a positive quadratic on the whole
circle at all four corners of \([-K,K]\times[-A_*,A_*]\).
Convex interpolation therefore gives positivity on the entire
rectangle, including its constrained subset.

The radial test is unchanged. The [same late decay argument](ENERGY_CONE.md#2-barrier-and-tangent-tests)
excludes a stable tangent since the replay verifies
\(D_1'/D_1>-.41\) for \(M<.0025\) and boundedness throughout.

## 3. Replay

The [driver](verify_endpoint_cone.py) checks the upstream digest,
the rational margins and the interval tests under the same
[arithmetic assumptions](ENERGY_CONE.md#3-two-interval-refinements-and-replay).
Run with Python 3 and Clang C++20.

~~~sh
python3 -B verify_endpoint_cone.py
~~~

| Row | Cone cells | Leaves |
|---|---:|---:|
| A | 3,758,128 | 1,879,080 |
| B | 11,357,806 | 5,678,919 |
