# Where high-order detachment is still possible

Work at \(\Lambda=-1,\ c=1\) with ordered axes. Let
\(K_*=32/729,\ 0<K<K_*\), and define
\[
\begin{gathered}
 K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,\qquad
 \gamma=\sqrt{3m-1},\quad \omega=\tfrac12\sqrt{25-35m},\\
 N=n\gamma,\quad M=10^{220}\gamma^{-10},\quad
 A_n=\pi N/\omega,\qquad \mathfrak r=\log(a_R/a_L).
\end{gathered}
\]
The \(a_i\) are the positive inward slopes of \(Q\). Put
\[
 W_n=A_n-2\cdot10^{14}-4000\log M,\qquad
 B_n=A_n+5\cdot10^{13}+\tfrac12\log(1/K).
\]

**Theorem.** For
\[
                  N\ge\max(10^{15},50000\log M),                 \tag{1}
\]
every point of any detached component satisfies
\[
                   1.44N<W_n<|\mathfrak r|<B_n .                \tag{2}
\]
The upper bound applies to *all* profiles, even affine resonances.
For \(|\mathfrak r|\le W_n\), every signed profile is on a path
at fixed \(K\) joining the two Kerr resonances. The profile of each
sign at each such ratio is unique. At equal slopes, reflection fixes
both profiles for odd \(n\) and interchanges them for even \(n\).
Thus for odd orders the two symmetric profiles are all the
reflection-fixed profiles in the entire fiber.

For instance, at every order \(n\ge 16\cdot10^{15}\) and all
\(0<K\le(1-10^{-4})K_*\), these conclusions about uniqueness and
attachment apply throughout \(|\mathfrak r|\le .09n\). The large
order in this example is a sufficient bound for the indicated
subset. It does not establish global signed connectivity.

## 1. From the slope count to attachment

The [effective slope count](EFFECTIVE_STRIP.md) proves the
existence and uniqueness assertion and excludes affine points
on the indicated closed interval. The elementary polynomial bound
\[
 2v^2\le 1-(1+v)^3(1-v/2)^2(1-2v)\le6v^2\qquad (|v|\le1/2)
\]
at \(v=\gamma^2,-b_n\), with \(b_n=10/[3(n+3)(n+4)-8]\), gives
\(K<K_n\) since \(N^2/n^2>2b_n\).
The [path theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
gives, for each sign, a continuous path joining the two resonances,
with its interior in the non-affine signed fiber. The two endpoint
ratios are reciprocal by reflection. Their logarithms therefore lie
strictly on opposite sides of \([-W_n,W_n]\). Continuity and
uniqueness place each corresponding profile on the path itself.
Its path component in that signed fiber has both resonances in its
closure. This applies to every such continuation path, even one
with singular vertices. The reflection statement follows from
the change of sign by \((-1)^{n+1}\).

[StripAttachment.lean](lean/StripAttachment.lean) proves both the
polynomial comparison and the implication from a continuous path,
separated endpoint ratios and uniqueness to attachment in an
abstract space. Construction of the path and the proof of
uniqueness for the profiles use external arguments.

Use \(3.141<\pi,\ \omega<1.826\) to obtain \(A_n>1.72N\).
Under (1) the losses in \(W_n\) total at most \(.28N\).
For the example, \(1-K/K_*\ge10^{-4}\) gives
\(\gamma\ge(10^{-4}/6)^{1/4}>1/16\).
Consequently \(50000\log M<10^{15}\), and the claim follows.
More generally, for \(n\ge1\) set
\[
                  D_n=\max(10^{15},50000\log(10^{220}n^{10})).
\]
If (1) fails then \(N<D_n\), since \(N\ge1\) implies
\(\gamma^{-1}\le n\). Thus **all** angular levels missed by (1)
satisfy
\[
                         1-K/K_*<6(D_n/n)^4 .                  \tag{3}
\]
This leaves a gap between (1) and the [upper disk](FINITE_PROGRESS.md)
even at very large orders.

## 2. An upper bound with the small-\(K\) loss isolated

We improve the outer estimate of [the slope count](EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides).
Use the same scaled interval \(J\), \(q=\sqrt Q\) and inward proper
distance \(s\) from the left. At the left edge of \(J\) we claim
\[
               \log(q/a_L)<4.7\cdot10^{13}+
                       \tfrac12\log(1/K)+\log(1/\gamma).        \tag{4}
\]

First consider the part before the interval \(I\) of the
[passage proof](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros).
Use \(F=\log G,\ v=F_s,\ U=\log(G^2P),\ p=U_s,\ L=P/G,\ r=2q_s/q\).
The initial distance to 5 and the trims of 401 on either side of
the possible \(U<-100\) portion contribute at most 1300 to the
log gain by the slope proof. On the remaining portion, if nonempty,
\[
  -10^{-5}<F<0,\quad |v|<.05,\quad 2.67<r\le3,\quad
  0<p<14,\quad (r+3v)p\ge p^2+6G-4 .
\]
Thus \(p>.8\), since \(p(3.15-p)\le1.88\) up to .8 and
\(6G-4>1.99\). In particular \(\int L\,ds<10^{-3}\) by
\(L=e^{U-3F}\), changing variables to \(U\le-100\).
For \(v_+=\max(v,0)\), the equation
\(v_s=2G-2+L-rv/2\) gives
\[
 (v_+)_s\le L-1.335v_+\quad\text{almost everywhere},\qquad
 \int v_+\,ds<.04,\qquad \int|v|\,ds<.081 .
\]
The last bound uses \(\int v\,ds=\Delta F\).
Instead of bounding the length, integrate the exact identity
\[
 \frac r2=(\log p)_s+p-3v+3v^2/p .
\]
It follows from \(p_s=rp/2-(p^2-3pv+3v^2)\).
Here \(\Delta\log p<3\), and
\(\Delta U\le\tfrac12\log(1/K)\) by \(KG^3e^{-2U}\le13\)
and \(U\le-100\). The total gain on this part is below
\(4+\tfrac12\log(1/K)\).

Next the first \(1.22\cdot10^{13}+1\) units in \(I\) cost at most
1.5 per unit. Use the [corrected radial inequality](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
thereafter in its own time variable
\(d\tau=e^{B_0/2}ds\), starting at zero after this trim. Then
\[
 \frac{d}{d\tau}\log(qe^{B_0/2})=\frac z2
 \le\frac{3\gamma}2\coth(3\gamma\tau/2)
 \le\frac{3\gamma}2+\frac1\tau .
\]
The remaining \(\tau\)-length to \(J\) is below
\(1.845\cdot10^{13}/\gamma\) by \(2/3<e^{B_0/2}<3/2\)
and the total trim in the scaled core proof. Use \(r\le3\) for
the first unit in \(\tau\), then integrate the last display.
The contribution is below
\(4+1.5(1.845\cdot10^{13})+32+\log(1/\gamma)\), including
the two endpoint corrections. This proves (4).

## 3. Cancellation at the far axis

Use the orientation in §1 of the slope proof, with the longer
outward segment on the right. Its initial \(q\) is at most the
left-edge value in (4). At its matched cut,
\[
 \log(q_{\rm cut}/q_{\rm start})\le T+1,\qquad
 T\le A_n+10\gamma/\omega,\qquad
 a_R=q_{\rm cut}\gamma/\sqrt{L_{\rm cut}},\qquad
 \sqrt{L_{\rm cut}}>10^{-30}/2 .
\]
Here \(L_{\rm cut}\) is the rescaled \(Q\) of the end proof,
distinct from \(P/G\). The factor \(\gamma\) exactly cancels the
logarithmic loss in (4), yielding \(\log(a_R/a_L)<B_n\).
The reverse estimate from the slope proof is
\(\log(a_R/a_L)>-6\cdot10^{13}-32+\log\gamma\).
Since \(A_n>1.72N\) and \(-\log\gamma<(\log M)/10\), this is
greater than \(-B_n\) under (1). Thus (2) holds in either orientation.

The [scalar checks](strip_attachment.py) verify the margins in this
argument. The upper estimate is a written proof. The results here
do not decide the two extreme intervals or give a numerical cutoff
for all ratios at once.
