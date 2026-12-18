# An effective long passage at every angular constant

The [uniform phase estimate](research/detached/general/phase.md)
uses the passage bounds below to give a phase error bounded
independently of both order and angular constant on \(I\).

Work at \(0<K<32/729\), with ordered axes and a regular mode of
order \(n\), including affine resonances. Use the upper homogeneous
root \(m\in(1/3,1/2)\), \(\gamma=\sqrt{3m-1}\),
\(\omega=\sqrt{25-35m}/2\), and the variables of
[the long-profile argument](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
All lengths below use \(ds=dx/\sqrt Q\).

**Effective passage theorem.** For every \(T\ge1,\ 0<\epsilon\le1\),
\[
                   n\ge6\cdot10^{11}T\epsilon^{-5}
\]
forces an interval of length \(T\) on which
\[
 |\log(G/m)|,\quad |U-U_0|,\quad |p|,\quad |v|,\quad
 \big||r|-2\gamma\big| <\epsilon,
 \qquad U_0=\log(2m^3(1-m)).
\]
Here \(U=\log(G^2P),\ p=U_s,\ v=(\log G)_s,\ r=Q_x/\sqrt Q\).
If \(2\gamma\ge\epsilon\), the sign of \(r\) is fixed on this
interval. Reversing orientation if needed therefore gives a
passage near the positive equilibrium.

This is uniform even on the two open endpoint strips. It quantifies
one part of the compactness argument behind [all-angle connectivity](FULL_PROJECTION.md).
It locates a long passage. It does not give the uniform matching
neighborhoods, the derivatives of the exit maps or uniqueness of
the passage, and so gives no numerical order for connectivity.

## 1. One interval containing almost all zeros

Write \(F=\log G,\ L=P/G,\ J=K/(G^3L^2)\) and
\[
 D=6G+L+J-4,\quad H=2G+L-2,\quad
 Z=(p-3v/2)^2+3v^2/4,\quad a=3m-1.
\]
Primes below mean \(s\) derivatives. The equations give
\[
 r'=6G-2-r^2/2,\quad v'=H-rv/2,\quad
 p'=rp/2-Z,\quad rp=Z+D.
\]
Since \(U_{xx}\le0\), \(p\) can change sign only from positive to
negative. Also \(U\le U_0\) by convexity of \(D\) in \(F,U\).
Indeed \(D\le0\) at a maximum of \(U\), including the axes by
\((QU_x)_x=D\), and its tangent at the reference state is
\(2a(U-U_0)\).

At distance at least 2 from the axes, \(|r|\le3\). Compare
\(r'\le4-r^2/2\) in either orientation with
\(2\sqrt2\coth(\sqrt2 s)\) from the corresponding pole
(or from a point just inside it). Completing the square gives
\[
 (p-2r)^2/4+3(v-p/2)^2+6G+L+J=r^2+4 .
\]
Thus \(|p|<14,\ L+J\le13,\ |v|<8\), the last by minimizing in
\(p\) at fixed \(v\). At distance at least 5, \(F>-26\).
Otherwise on the interval of radius 3 one has \(F\le-2\), so
\(G<1/6\) and \(r'<-1\), impossible.

Take \(I\) to be the part at distance at least 5 with \(U\ge-100\).
It is an interval, possibly empty. On the remaining at most two
pieces at distance at least 5, \(L<e^{-22}<10^{-8}\). On such a
piece \([A,B]\), taking limits at the edges, \(y=-F\) satisfies
\[
 0\le y\le26,\quad y''+(r/2)y'\ge y/14-10^{-8}.
\]
Use concavity of \(1-e^{-y}\) for the latter estimate. By the
maximum principle,
\[
 y\le14\cdot10^{-8}
    +26\left(e^{-.04(s-A)}+e^{-.04(B-s)}\right)
\]
since \(.04^2+1.5\cdot.04<1/14\).
Beyond distance 400 from both edges, \(y<10^{-5}\).
Beyond 401, \(|v|<.05\) follows by integrating for .001 since
\(|v'|\le25\). Now
\[
 (r+3v)p=p^2+3v^2+D\ge p^2+6G-4 ,
\]
so \(|r|\ge2\sqrt{6G-4}-.15>2.67\).

The [mode potential](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\(V=35G/2-5/2-35r^2/16\) is then negative, allowing at most one
zero per such inner piece. Elsewhere \(V\le15\), so successive
zeros are separated by at least \(\pi/\sqrt{15}>3/4\).
The short pieces outside \(I\) have total length at most
\(10+4\cdot401=1614\) and number at most six. Thus **at most
2200 zeros lie outside \(I\)**. The bound covers short profiles too.

## 2. A uniform integral estimate on I

All integrals now use \(ds\) on \(I\), assumed nonempty. Set
\(X=F-\log m,\ h=U_0-U\ge0,\ w=r^2-4a\).
By monotonicity on each side of the maximum,
\[
 \int|p|\le200,\quad \int Z\le328,\quad \int|D|\le928,\quad
 \int v^2\le438,\quad \int p^2\le1312.
\]
Use \(p'=rp/2-Z\) and \(Z\ge p^2/4\).
Since \(H'=(2G-3L)v+Lp\), we have
\(-H'v\le L(3v^2/2+|p-3v/2|\,|v|)\le34 Z\). Hence
\[
 \int H^2=[Hv]-\int H'v+\int rHv/2
 \le208+34\cdot328+\tfrac12\int H^2+\tfrac98\int v^2 ,
 \qquad \int H^2<24000.
\]

The key is to take the tangent of \(D\) at the **actual** state and
evaluate it at the reference state. Write
\[
 B=-D+D_F X-D_U h,\qquad t=\log(L/[2(1-m)])=-h-3X.
\]
This remainder is nonnegative and \(B\ge3(G-m)^2\), since the
\(6G\) term contributes \(6(G\log(G/m)-G+m)\) and the second
derivative of \(x\log x\) is at least one on \((0,1]\).
Also \(D_F=3D-6H,\ D_U=6G-2+3H-2D\).
Put \(b=\min(h,2)\), and let \(P_0=B/2\) for \(h\le2\), \(P_0=1/2\)
otherwise. We claim
\[
                 (6G-2)b+P_0\le50|D|+250H^2.                 \tag{1}
\]
For \(h\le2\), \(|X|\le2,\ |t|\le6\). Indeed \(t\le\log13<3\),
\(X\le\log3<1.2\), and \(t=-h-3X\).
Each exponential contributes its reference value times
\(e^z(z-1)+1\ge z^2/(2+2|z|+z^2)\), by the series for \(z\ge0\)
and \(e^{|z|}\ge1+|z|+z^2/2\) for \(z<0\).
Thus \(B\ge X^2/5+t^2/50\) and \((6X+3h)^2=9(X+t)^2\le495B\).
Use
\[
 (6G-2)h=-B+(3X+2h-1)D-(6X+3h)H
\]
and the elementary product bound. For \(h>2\) the left side of
(1) is negative for \(G\le.29\). For \(G\ge.7\), \(D\ge.2\).
On \([.29,.7]\), use \(e^{U_0}\le1/8\) and convexity in \(G\)
to get \(H\le2G-2+1/(56G^3)<-.5\) by its two endpoint values.
This proves (1).

Since \(6G-2=r'+r^2/2,\ b\ge0,\ |b'|\le|p|\) almost everywhere,
integration by parts gives
\[
 \int P_0\le50\cdot928+250\cdot24000+12+600<6.1\cdot10^6 .
\]
Now \((G-m)^2\le(8/9)P_0\) and
\(\min(X^2+h^2,1)\le200P_0\) by \(X^2+h^2\le19X^2+2t^2\)
in the first case. Finally \(r'+w/2=6(G-m)\), so
\[
 \int(r'^2+w^2/4)=36\int(G-m)^2-[r^3/3-4ar].
\]
In particular
\[
 \int(G-m)^2<5.5\cdot10^6,\quad \int w^2<8\cdot10^8,\quad
 \int\big(\min(X^2+h^2,1)+p^2+v^2+w^2\big)<2.1\cdot10^9.    \tag{2}
\]

## 3. Explicit order and length estimates

Divide \(I\) into consecutive cells of length \(T\), with one
possible shorter remainder. On a full cell failing the assertion,
one of the five absolute errors is at least \(\epsilon\) somewhere.
All five are 40-Lipschitz by the equations, using \(p'=D-rp/2\)
and \(-4\le D\le9\). Take the longer side of the cell from the
failure point. At distance \(0\le t\le\epsilon/40\) on this side
the same error is at least \(\epsilon-40t\). Since
\(w^2\ge\big||r|-2\gamma\big|^4\) and \(0<\epsilon\le1\), each
failed cell consumes at least
\(\int_0^{\epsilon/40}(\epsilon-40t)^4\,dt=\epsilon^5/200\)
in (2). If all fail, separation gives
\[
 n\le2201+\tfrac43 T(1+200\cdot2.1\cdot10^9\epsilon^{-5})
           <6\cdot10^{11}T\epsilon^{-5}.
\]
This proves the passage theorem.

There is also a uniform estimate for \(S=|I|\), setting \(S=0\)
if the interval is empty,
\[
               |n\pi-\omega S|\le7000+80000\sqrt S .
\]
The angle of \((Y',\omega Y)\) for the transformed regular mode
has derivative within \(|V-\omega^2|/\omega\) of \(\omega\)
and crosses multiples of \(\pi\) positively. Allow two endpoint
turns and 2200 omitted zeros. Apply Cauchy–Schwarz in (2) to
\(V-\omega^2=35(G-m)/2-35w/16\) and use \(\omega>1.3\).

[The rational checker](effective_band.py) verifies the numerical
inequalities. Run `python3 -B effective_band.py` with assertions enabled.
[Lean](LEAN_PROJECTION.md#4-a-long-passage-from-the-equations)
verifies the rate estimates and passage deduction given the ODE,
positivity, radial bound, integral bound and zero estimates. The
derivations of those inputs and the phase bound remain outside Lean.
