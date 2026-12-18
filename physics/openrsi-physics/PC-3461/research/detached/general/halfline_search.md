# Searching for a sign reversal on regular stable half-lines

Use the raw jets \((g,P,D)\) and the direction
\(X=\partial_P+2(1-g)\partial_D\) from the
[limiting inequality](curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity).
There is an exact alternative sign test using a cumulative integral
of the warp variation. The numerical search below found no sign
reversal. It does not prove the inequality.

## 1. An equivalent scalar test

Let \(s\) denote distance from the regular axis with
\(dx/ds=q=\sqrt Q\) and unit inward slope \(Q_x(0)=1\). Use the
[autonomous equations](../../../UNIFORM_SHOT.md) for
\((G,a,r,u,v)=(G,qG_x,Q_x/q,QG_{xx},-q^3G_{xxx}/G)\),
with primes here denoting \(s\)-derivatives,
\[
 G'=a,\quad a'=ra/2+u,\quad r'=6G-2-r^2/2,\quad
 u'=ru-Gv,\qquad v'=10u-3rv/2.
\]
Take \(H=XG\) and \(J=Xr\) at **fixed distance from the axis**.
Then \(Q'=rQ\), so
\[
       J'=6H-rJ,\qquad
       J(s)=\frac6{Q(s)}\int_0^s Q(t)H(t)\,dt .                \tag{1}
\]
Indeed \(x=s^2/4+O(s^4)\), \(H=s^2/4+O(s^4)\) since
\(XG_x(0)=1\), and \(J=3s^3/10+O(s^5)\) by regularity.

For each regular stable half-line at \(0<K<32/729\) there is a
constant \(b>0\) depending on the choice of late cut for \(\Phi\),
such that
\[
        \lim_{s\to\infty} e^{-\gamma s}J(s)= b\, X\Phi,
        \qquad \gamma=\sqrt{3m-1}.
\]
If \(X\Phi=0\), the *unscaled* limit is
\[
       J(\infty)=\frac{3XK}{\gamma K'(m)}<0,\qquad
       XK=2g[D+2(1-g)P],\qquad K(m)=8m^3(1-m)^2(1-2m).
\]
Thus \(X\Phi\ge0\) is equivalent to \(J\) being bounded below on
the half-line. Strict positivity is equivalent to \(J\ge0\) at
arbitrarily late times.

To see this, at \(E_+=(m,0,2\gamma,0,0)\) the linearization in the
displayed five variables has a zero eigenvalue tangent to the curve
of equilibria, the real stable eigenvalue \(-2\gamma\), a pair with
real part \(-\gamma/2\) from the \((u,v)\) block, and the single
unstable eigenvalue \(\gamma\) with eigenvector
\[
                      e_+=(1,\gamma,2/\gamma,0,0).
\]
For the pressure \(p(x)=2G(1-G)+ra+u-a^2/G\), write
\(U=\log(G^2p)\). Direct differentiation gives
\[
 pU'=(4-2G)a+2ru-Gv+(r-a/G)a^2/G,\quad
 U''=rU'/2-3(a/G)^2+3U'a/G-(U')^2.
\]
In particular \(dU'\) is a left eigenvector at the equilibrium,
positive on \(e_+\).

Use a local defining function \(F\) equal to actual minus stable
\(U'\) in the [late graph](../../../TAIL_BANDS.md). Its differential
at the equilibrium is \(dU'\), since the tangent space of the union
of stable leaves over \(K\) is the center-stable eigenspace. By
invariance, \(F'=\lambda F\) locally with smooth
\(\lambda(E_+)=\gamma\). Along the stable trajectory
\(\lambda-\gamma\) decays exponentially. Thus the rescaled linear
variation \(e^{-\gamma s}XF\) tends to a positive multiple of
\(X\Phi\). Moving the initial cut contributes a multiple of the
flow, which annihilates \(F\) on the stable set.

For completeness the rescaled full variation is bounded by
variation of constants and Gronwall. Its coefficient matrix is the
constant limiting matrix shifted by \(-\gamma I\), whose forward
semigroup is bounded, plus an exponentially decaying error.
The projection to the complement of \(e_+\) then decays by
convolution with an exponentially decaying semigroup. Comparing
the \(F\) component gives the claimed limit of \(J\). If instead
\(X\Phi=0\), the unscaled variation is tangent to the union of
stable leaves. It tends to the variation of the equilibrium.
Indeed in local stable graph coordinates \((K,w)\), centered at the
equilibrium of each \(K\), the linearization in \(w\) tends to a
strictly stable matrix and the forcing from \(XK\) is
\(O(|w|)\). Differentiating \(r_+=2\gamma\) now gives the stated
negative limit, using \(K'(m)<0\).

## 2. A sufficient lower bound before the first zero

On the initial interval \(J>0\), put
\((R,L,M,N)=(H,Xa,Xu,Xv)/J\). Then
\[
\begin{aligned}
 R'&=L+(r-6R)R,\qquad &L'&=M+(3r/2-6R)L+a/2,\\
 M'&=(2r-6R)M-GN+u-vR, &N'&=10M-(r/2+6R)N-3v/2.
\end{aligned}
\]
Any lower bound for \(R\) up to a hypothetical first zero of
\(J\) gives a contradiction, since \((\log J)'=6R-r\) and
\(r\) is regular at each finite positive time. In particular the
one-sided estimate
\[
                         XG+Xr/64\ge0
\]
while \(Xr>0\) would suffice for **strict** positivity. The
constant here is suggested by the search, and is unproved.
This method can tolerate negative intervals of \(XG\). Global
positivity of \(J\) is a sufficient condition only. The exact sign
test in §1 allows earlier zeros.

## 3. Reproducible numerical search

From the repository root with Python 3, NumPy and Clang C++17 run

~~~sh
python3 -B research/detached/general/halfline_search.py --jobs 3
~~~

The [driver](halfline_search.py) builds the [search](halfline_search.cpp)
in a temporary directory. Its optional `--save PATH` preserves all
trajectory summaries. The initial mesh uses the
[signed projection](../../../FULL_PROJECTION.md) at 82 values of
\(m\) between \(1/3+2^{-15}\) and \(1/2-2^{-49}\), with both signs of
128 values of \(|c|\) between \(10^{-4}\) and 20. In particular
the known uniqueness on each ray is used only as a guide to choosing
parameters.

1. Bisect in \(V\) at fixed \(m,c\), using
   \(B=A\exp(-V),\ A=2m^3(1-m)\), the affine root \(\hat g\)
   of \(\hat g^3=B(1-\hat g)/(1-\hat g+K/(4B))\), and
   \(g=\hat g\exp(-cV),\ P=B/g^2,\ D=K/(2gP)\).
   Escape tests include \(G^2p>A\), and return tests include
   \(U'<0\). Retain the trial surviving the longest. These are
   finite precision heuristics.
2. Start at \(r=12\) with the regular Taylor jet in
   [the census integrator](../../census.cpp). Differentiate all
   three raw jets independently by forward automatic differentiation,
   including the variation of \(K\). Correct for the moving start by
   subtracting the flow times the derivative of the time to the cut,
   evaluated by eight-point Gauss quadrature of
   \(2/[1-2(6G-2)z^2]\) over \(0\le z=1/r\le1/12\).
   Record \(J\) and \(R\) at step nodes beginning at the cut.
3. Approximate the outward unit normal
   \(\nu=d\Phi/\|d\Phi\|_2\) in raw jet coordinates by the
   normalized differential of \(U'\). Section 1 gives convergence
   along an exact stable shot. Use Taylor degrees 19 and 23 with
   steps bounded by \(0.195/(1+0.52|r|)\) and
   \(0.162/(1+0.52|r|)\), at fractions 0.55, 0.8, 1 of the
   retained travel time \(T\) from the cut.
4. Require \(\gamma T>10\), final max-norm distances to \(E_+\)
   below 0.01, and absolute first integral errors below \(10^{-8}\)
   at the three recording times on both runs. The first integral used is
   \(Gp^2[4-6G-p/G+rU'-3(a/G)^2+3U'a/G-(U')^2]=K\).
   Require the normals from the last two times on both runs to differ
   componentwise from the finer final normal by less than \(10^{-5}\).
   There is no sign filter.

Of 20,992 attempts, 20,991 completed both integrations and 20,635
passed all checks, including examples at each angular level in the
mesh. The maximum normal discrepancy among those retained was
\(8.05\cdot 10^{-9}\) rounded up. The smallest values were

| Quantity | Observed minimum | Nonpositive trajectories |
|---|---:|---:|
| \(\nu(X)\) | 0.7075813506 | 0 |
| \(\nu_g\) | 0.001855438 | 0 |
| \(\nu_P\) | 0.002464304 | 0 |
| \(\nu_D\) | 0.000425782 | 0 |
| \(\nu(\partial_V)\) at fixed \(K,c\) | 0.000017786 | 0 |
| \(J\) at sampled nodes from the cut | 0.001352611 | 0 |
| \(R\) at the same nodes | −0.012648554 | 795 |

The smallest \(\nu(X)\) was near the \(g=1\) vertex, at
\(m=1/2-2^{-49},\ c\simeq-0.38\) and
\((g,P,D)\simeq(0.999966475,4.43209\cdot10^{-8},1.00202\cdot10^{-8})\).
The smallest \(R\) was at the same \(m\) with \(c=-10^{-4}\).
Neither minimum bounds the unsampled set. The checks share the
same approximate jet and Taylor implementation, and the absolute
first integral check is weak near \(K=0\). The 357 inconclusive
attempts, the intervals between sample nodes, the infinite tails
and the continuum between rays have no certification here.
