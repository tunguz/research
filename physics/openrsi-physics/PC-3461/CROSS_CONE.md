# A transverse variation before the radial turn

Consider the regular nonconstant stable half-lines of
[the intermediate-band test](INTERMEDIATE.md), with
\(447/1024\le m\le449/1024\). This result gives an early exit for
the computation when the orbit is still approaching a minimum
of the canonical radial factor. It is conditional on reaching a
finite cut and is outside Lean.

## 1. The tests

Use the [canonical variables](MID_CONE.md#1-statement) and time,
including
\[
 M=-U,\quad d=\sqrt{3m-1},\quad z=d^2,\quad
 \Omega^2=6-8m,\quad F=D_U/2.
\]
Set
\[
 B=Z+dRE/2,\qquad V=\Omega^2-zR^2/4,\qquad
 Y=p+1.5dEB,\qquad J=Y+U+.75z E^2 .
\]
Here \(J\) denotes a scalar used to test variations.

**Computer-assisted theorem.** For any one row suppose at a cut
\[
         0<M\le M_*,\quad p\le.24,\quad |E|\le.5,\qquad
                  r\le R\le1.10 .                              \tag{1}
\]
Then, independently of any variation, at the cut and in the whole future,
\[
                        j_0 M\le Y\le1.27 M .                  \tag{2}
\]
Consider a variation at fixed \(m\) satisfying the linearized energy
constraint. It is transverse to the stable manifold if at the cut
\[
 \begin{gathered}
  \delta J\ne0,\quad
       -a_-\le M\delta R/\delta J\le a_+-a_1R,\qquad
  M\left(V(\delta E)^2+(\delta B)^2\right)\le C^2(\delta J)^2 .
 \end{gathered}                                                \tag{3}
\]

| \(r\) | \(M_*\) | \(a_-\) | \(a_+\) | \(a_1\) | \(C\) | \(j_0\) |
|---:|---:|---:|---:|---:|---:|---:|
| −.77 | .04 | .53 | .73 | .15 | .42 | .82 |
| −.70 | .08 | .53 | .73 | .15 | .42 | .81 |
| −.62 | .12 | .45 | .66 | .18 | .42 | .80 |
| −.60 | .10 | .43 | .65 | .27 | .42 | .80 |
| −.59 | .15 | .46 | .66 | .17 | .40 | .79 |
| −.48 | .18 | .34 | .47 | .21 | .35 | .75 |

In particular,
\[
 \delta B=\delta Z+d(R\delta E+E\delta R)/2,\qquad
 \delta J=\delta p+\delta U+1.5d[(B+dE)\delta E+E\delta B].
\]
A variation along the regular axis plane automatically respects the
constraint. As in [the positive test](MID_CONE.md), a varying cut
changes the differential by a multiple of the tangent flow vector.

## 2. Bounds on stable shots

The exact equations are
\[
 \begin{aligned}
 &R'=F-R^2,\qquad U'=p,\quad p'=Rp-3Z^2=(D-3Z^2)/2,\quad
                 2Rp=D+3Z^2,\\
 &d E'=Z,\qquad Z'=-RZ-D_E/(6d).
 \end{aligned}
\]
In particular \(p,M>0\), and \(M\) is decreasing by the stable
half-line boundary condition. The following identity removes the
oscillatory velocity from the derivative of \(Y\).
\[
                  Y'=D/2-E D_E/4+.75zR'E^2 .                 \tag{4}
\]

Write the potential exactly as
\[
 D=-2M+b_0 M^2+b_1 M^2 E+b_2 E^2 .
\]
With the notation of [the earlier interval calculations](MID_CONE.md#4-verification-details),
\(T\) in the next formula means their weighted sum over four exponentials.
\[
 \begin{aligned}
 b_0&=T(c^2\phi_2(-zcM)),\quad b_1=zT(fc^2\phi_2(-zcM)),\\
 b_2&=T(f^2 e^{-zcM}\phi_2(zfE)).
 \end{aligned}
\]
For \(0\le M\le.20,\ |E|\le.5\) the checker verifies
\[
 .8<F<1.2,\quad b_0>.30,\quad |b_1|<.5,\quad b_2>2.2\Omega^2,
 \qquad \Omega^2>2.49,\quad .75d/\Omega<.27 .
\]
In particular \(D\ge-2M+2.2\Omega^2 E^2\).

While \(|E|\le.5\), the two \(R\) faces in (1) point inwards,
and \(p'\le1.1p\) implies \(p\le.24+1.1M_*<.44\) by integration.
At \(|E|=.5\) the potential lower bound exceeds \(2(1.1)(.44)\),
contradicting the energy. Thus \(M\le M_*,\ |E|\le.5,\ r\le R\le1.10\)
persist, with the relaxed bound on \(p\).

At late times \(R\to1\). The energy first gives
\(E^2+Z^2=O(M+p)\), then
\(M+p=1.5(\Omega^2 E^2+Z^2)+o(M+p)\). For \(W_k=Y-kM\),
(4) implies
\[
 W_k'-W_k=(k-1)(M+p)-1.5d E Z-.75z E^2+o(M+p).
\]
The quotient of \(1.5d E Z+.75z E^2\) by
\(1.5(\Omega^2 E^2+Z^2)\) lies in \([-.16,.23]\), by the
eigenvalues of the symmetric matrix with diagonal \(z/(2\Omega^2),0\)
and off-diagonal \(d/(2\Omega)\). Hence \(W_k'-W_k\) is eventually
negative for \(k=j_0\), positive for \(k=1.27\). Since \(W_k\to0\),
integration with the factor \(e^{-t}\) proves (2) strictly at late
times. To extend (2) backwards, it suffices to check these same
derivative signs at every zero of the corresponding \(W_k\).

### Normalized state for the interval calculation

Write \(s=\sqrt M,\ j=Y/M,\ q=p/M\). Use a unit vector
\((v,w)\) and angular radius \(t\), local to this calculation, with
\[
 X=v/\Omega,\quad x=tX,\quad y=tw,\quad E=sx,\quad Z=sy,
 \quad \widetilde y=y+dRx/2,\quad \theta=1.5dX(w+dRX/2).
\]
Then \(q=j-t^2\theta\). To verify the boundary signs use \(j=k\).
For the subsequent cone calculation use \(j\in[j_0,1.27]\).
The energy gives
\[
 t^2=\frac{2+2Rj-Mb_0-s^3 b_1 tX}
           {3+2R\theta+(b_2-3\Omega^2)X^2}.                 \tag{5}
\]
The numerator is at most \(2+2(1.1)(1.27)\).
Since \(R\theta\ge-.27|R|\), the denominator exceeds
\(2.2-2(.27)(1.1)\). This gives \(0\le t\le1.8\).
For \(t=0\) the unit vector can be chosen arbitrarily.
The checker reapplies (5) three times, each time intersecting
with the previous interval. The numerator uses \(b_0+b_1 E>0\)
only for the initial estimate.

For \(j=k\) substitute the moment identities for
\(\lambda_i=f_i x-c_i s\) with \(\phi_j\) evaluated at
\(zs\lambda_i\). Then (4) gives exactly
\[
 \frac{W_k'}{M}=-1+\frac{\eta M}{4}+.75zR'x^2+kq+
 zs T\left(\lambda^2(\lambda\phi_3/2-x f\phi_2/4)\right),
 \qquad \eta=6m(1-m)/(2-m).
\]
The two signs checked by [the program](cross_cone.cpp) therefore
prove (2).

## 3. The variational cone

Evaluate at the instant \(\delta J=1\), scaling the field by a
constant. Use normalized variables
\[
 T=M\delta R,\quad \xi=s\sqrt V\,\delta E,\quad
 \nu=s\,\delta B,\qquad N=\sqrt{\xi^2+\nu^2},\qquad K=\delta U.
\]
Below \(T\) always denotes the normalized radial variation. Define
\[
 A=D_{UU}/2,\qquad B_1=D_{UE}/(6d),\qquad
 B_2=(D_{EE}-6\Omega^2)/(6d),\qquad F_E=3dB_1,\qquad H=\sqrt V .
\]
First eliminate \(\delta p\) by \(\delta J=1\). The linearized
energy constraint then gives
\[
 K=K_0+K_x\xi+K_y\nu,\quad
 \begin{cases}
 K_0=(R+(q+1.5dxy)T)/(F+R),\\
 K_x=(-1.5zR(1+R/2)x-D_E/(2s))/(H(F+R)),\\
 K_y=-3\widetilde y/(F+R).
 \end{cases}
\]
The key scalar identity and its differential are
\[
 \begin{aligned}
 J'-J&=D/2-E D_E/4-U+.75z(R'-R-1)E^2,\\
 P=(\delta J)'&=1-.75z(2R+1)x^2 T+G_U K+G_x\xi,\\
 G_U&=F-1-1.5d E B_1+.75zE^2 A,\\
 G_x&=\frac{(D_E/s-xD_{EE})/4+1.5z x(R'-R-1)+.75z s x^2 F_E}{H}.
 \end{aligned}
\]
Use the continuous expressions for all divided quantities at
\(s=0\) as in [the earlier test](MID_CONE.md#4-verification-details).
The normalized radial derivative is also affine in \(T,\xi,\nu\).
\[
 D_1=T'=-(q+2R)T+M A K+s F_E\xi/H .
\]
At the two boundaries \(T=i a\), with \(i=-1,\ a=a_-\) or
\(i=1,\ a=a_+-a_1R\), check \(P>.05\) and
\(aP-iD_1+a'>0\), with \(a'=0\) or \(-a_1R'\), respectively.
The minimum of each affine function of \(\xi,\nu\) on \(N\le C\)
is its constant term minus \(C\) times the Euclidean norm of its
linear coefficients. Affinity in \(T\) gives the first inequality
on the whole cone.

For the angular boundary use
\[
 E'=B/d-RE/2,\qquad
 B'=-RB/2-VE/d-(D_E-6\Omega^2 E)/(6d)+dR'E/2.
\]
Differentiating yields
\[
 \begin{aligned}
 NN'={}&-(R+q)N^2/2 + D_{11}\xi^2+D_{12}\xi\nu+
           \kappa K\nu-\tfrac12(Hx\xi+(\widetilde y+dRx)\nu)T,\\
 D_{11}&=-z RR'/(4V),\qquad
 D_{12}=(.5dR'-B_2+.5d E F_E)/H,\qquad
 \kappa=s(.5d E A-B_1).
 \end{aligned}
\]
At \(N=C\), \(CP-N'\) is affine in \(T\). For either radial
endpoint it is a quadratic on the unit circle \((\xi/C,\nu/C)\).
The checker verifies strict positivity by the eigenvalue or
sector test of [the positive-end cone](MID_CONE.md#3-the-cone-calculation).
This proves strict inward signs for (3) and exponential growth of
\(|\delta J|\) at rate at least .05. A tangent to the stable
manifold in these coordinates decays, a contradiction.

## 4. Replay

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math cross_cone.cpp -o /tmp/pc3461-cross-cone
/tmp/pc3461-cross-cone
~~~

The [checker](cross_cone.cpp) includes the interval primitives of
[the finite cut verification](MID_CONE.md#4-verification-details)
with the same arithmetic assumptions. It uses
\(d\in[.556,.562]\), containing the stated angular band.
The state bounds use 16 bins in \(M\) and 32 in \(E\). Each
row starts with 16 bins in the rational circle parameter per
quarter rotation and the full intervals for \(R,s,j\). An empty
intersection in (5) or \(q<0\) discards an impossible box.
Every other box must pass all applicable tests or both children
must be proved. The angular quadratic fallback uses 48 bins per
rotation. The six rows passed with 79,423, 79,234, 71,318, 56,795,
118,058 and 61,614 accepted leaves, respectively. This is a
sufficient test only. It gives no count for shots that fail to
reach any of the cuts.
