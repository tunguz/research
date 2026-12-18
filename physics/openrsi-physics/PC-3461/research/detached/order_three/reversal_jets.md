# A square-root bound on the selected axis

In the [flux orientation](reversal.md#flux-selected-axis), the
initial warp obeys
\[
   g^2<2^{30}K \quad\text{at every non-affine order},\qquad
   g^2<2^{27}K \quad\text{if the selected inward }W>0.           \tag{1}
\]
These estimates use only regularity at the two axes. For example,
at \(K\le 2^{-44}\), a grid in \(128g\) needs only its first row
for either sign. They are useful when \(K\) tends to zero and say
little near resonance. The preceding [warp bound](reversal.md)
covers the latter range. This note is outside Lean.

## Where a mode can start

Use the notation of [the selection proof](reversal.md), and denote
\[
 p=P(0),\quad D=K/(2gp),\quad \lambda=D-2(1-g)(p-g),\quad
 H=GP,\quad I(x)=\int_0^x J,\quad N(x)=\int_0^xG .
\]
The selected axis obeys \(2g^4p^2<K\). We use the old
[interior exclusion](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
that no sample can have all three properties
\[
               QT_x>0,\qquad R>0,\qquad 2(GH)^2>K.              \tag{2}
\]
From [the logarithmic equations](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
we have, writing \(F=\log G\),
\[
\begin{aligned}
 Q(\log H)_x &= 4N-2x+I,  & R &= 1+2N-I,\\
 QT_x &= 6N-4x+\int_0^x L+I,&
 Q(\log J)_x&=2x-6N+\int_0^x L-2I .
\end{aligned}                                                  \tag{3}
\]
Every regular non-affine profile reaches at least \(G=1/7\) somewhere.
Otherwise the mode equation for \(Y=Q^{7/4}W\) in the
[warp bound](reversal.md#proof-of-the-axis-bound) has nonpositive
potential throughout. The initial sign of \(Y\) and \(Y_s\) would
persist strictly, contradicting \(Y=0\) at the other end.

On a prefix with \(G\le1/7\), \(Y,Y_s\) have the initial sign
of \(W\) in the interior. In particular \(G_{xxx}\) has this
sign. We will also use the [first quarter estimates](../../../TAIL_FACES.md#1-the-finite-domain)
\[
 \frac{G_{xx}}{\lambda}\ge1-\frac{10}{3}x-5x^2,\qquad
 \frac{G_{xx}}{\lambda}\le 1,\qquad
 g/2+3p/16+D/48\le1
                     \qquad(0\le x\le1/4).                      \tag{4}
\]
The interval exists since \(Q\ge x-x^2\). The sign of \(\lambda\)
is opposite to the initial \(W\).

## Positive sign

We have \(p>g\) since \(\lambda<0\). In fact \(p>1/32\).
Suppose \(p\le1/32\). Up to \(x=.99\) or a first crossing
\(G=1/32\), whichever comes first, \(W>0\) and \(G_{xx}\ge\lambda\).
The bounds \(x(1-x)\le Q(x)\le x\) give
\[
 W(t)=\frac{-10}{Q(t)^3}\int_0^t Q^2 G_{xx}
       \le\frac{10|\lambda|}{3(1-t)^3}.
\]
Integrate \(G_{xxx}=GW\) three times. Since \(x-t\le x(1-t)\),
\[
 \begin{aligned}
 G(x)&\le g+G_x(0)x+\tfrac12\lambda x^2
       +\frac{5|\lambda|x^2}{96}\log(1/(1-x))\\
     &\le g+(p-31g/16)x .
 \end{aligned}
\]
Here \(\log 100<5\), and \(G_x(0)\le p-31g/16\). The linear
bound stays strictly below \(1/32\) up to \(x=.99\), since its
values at \(0,1\) are both below \(1/32\). Thus this prefix
reaches the cut. Integrating \(Q_{xx}=6G-2\) with the linear
bound gives at \(x=.99\)
\[
 Q_x\le1-2x+6gx+3(p-31g/16)x^2<-.88,\qquad
 Q\le x-x^2+3gx^2+(p-31g/16)x^3<.074 .
\]
Thus \(r<-3\). Since \(r_s\le4-r^2/2\), the same holds from
there to the right endpoint. Consequently \(\Omega^2<0\) there
as well. This contradicts the terminal zero of \(Y\), proving
\(p>1/32\).

Suppose \(K\le2^{-27}g^2\). The axis selection gives
\(gp<2^{-14}\), so \(g<p/16\).
By (4), \(G_{xx}\ge\lambda>-2p\) and \(G_{xx}<0\)
through \(x=1/8\). At that cut
\[
 G\ge7p/64,\qquad G\le g+p/8,\qquad G_x>3p/4-2g,
 \qquad QF_x>1/4 .
\]
The last bound uses \(Q\ge7/64\). Also
\(H\ge gp(1-x)^2\) throughout, by integrating
\(Q(\log H)_x\ge-2x\). Thus \(QT_x>0\) at the cut.
On the whole prefix,
\[
                 J=K G/H^2 \le 2^{-27}(8/7)^4/p^2<1,
\]
so \(R>0\) there. Finally \(GH\ge(343/4096)g p^2\)
at the cut, which gives \(2(GH)^2>K\). This contradicts (2).

## Negative sign and the size of the initial curvature

Suppose \(K\le2^{-30}g^2\). Then \(g<1/8\), since
\(g^6<2^{17}K\) by [the shrinking strip](reversal.md#an-explicit-shrinking-strip-for-small-k).
Also \(gp<2^{-15}\) and \(pD\le 2^{-31}g\).
If \(p\ge1/16\), then \(g<1/2048\) and \(\lambda>0\)
would force \(D>2(1-g)(p-g)>1/16\), impossible.

We claim \(D>1/12\). Otherwise until a first crossing of \(G=1/7\),
we have \(G_{xxx}<0\). Integrating twice and using the axis data
gives
\[
\begin{aligned}
 G(x)&\le g(1-x)^2+g^2(2x-x^2)+p x(1-(1-g)x)+D x^2/2\\
     &\le 1/7-(7/32)x+(7/64+1/24)x^2
                \qquad(0\le x\le 7/5).
\end{aligned}
\]
Indeed the term multiplying \(p\) is bounded above by \(2/7\).
The last polynomial is strictly below \(1/7\) for \(0<x\le7/5\).
Thus if the interval reaches \(7/5\) the same bound holds throughout.
Integrating \(Q_{xx}=6G-2\) against this bound forces \(Q(7/5)<0\).
If the interval ends earlier, it never reaches \(G=1/7\). Both
alternatives are impossible, proving the claim.

Consequently
\[
 j_0=J(0)=2D/p>2\cdot10^8,\qquad p/g<6\cdot2^{-30},\qquad
 \lambda>.99D.
\]
On \(0\le x\le1/4\), integrating (4) gives
\[
 \tfrac3{10}D x^2 \le G(x)\le g+p x+D x^2/2,\qquad
 N(x)\le .64x.                                                 \tag{5}
\]
For the lower bound the contribution from \(g+G_x(0)x\)
is nonnegative, and the factor multiplying \(\lambda x^2\) is
at least \(1/2-5x/9-5x^2/12\). For the last bound use \(D\le48\).

## The initial layer of \(J\)

The potentially large initial \(j_0\) precludes estimating \(I\)
by the maximum of \(J\). We first show that
\[
 B(x)=\frac{j_0x}{1+j_0x},\qquad
 I(x)\ge e^{-6x} B(x)  \qquad (0\le x\le1/4).                  \tag{6}
\]
While \(I\le1\), equations (3), (5) and \(Q\ge x(1-x)\) imply
\(x(\log J)_x\ge-2I-6x\). Integrate
\((xJ)_x\ge J(1-2I-6x)\) to obtain
\(x I_x\ge I(1-I-6x)\).
Thus \((x/I)_x\le1+6x/I\) with \(x/I\to1/j_0\). Multiplication
by \(e^{-6x}\) and integration prove (6). If \(I>1\) the bound is
automatic. In particular
\[
 I\ge B-6x,\qquad I(1/10000)>1-.00065,\qquad
 I\ge B-x/10\quad (x\ge1/100).
\]

We next show
\[
 H\ge gp(1+j_0x)e^{-\phi(x)},\qquad
     \phi(x)=\min(9x,16x/5+.058).                              \tag{7}
\]
Use \(I\ge B-cx\) with \(c=6\) before \(1/100\) and \(c=.1\)
thereafter. Put \(u=N(x)/x\), and let \(C=\phi'(x)\). Since
\(Q\le x-x^2+6xN\), the first equation of (3) yields
\[
 \frac{Q}{x}\left((\log H)_x-\frac{B}{x}+C\right)
          \ge -c-2+B+(4-6B)u + C(1-x) .
\]
The right side is positive in both ranges since
\(B+(4-6B)u\ge-.28\) on \(0\le u\le.64,\ 0\le B\le1\).
Integrating proves (7).

Finally \(e^{\phi}<5/2\) and \(e^{2\phi}\le1+113x\)
by the derivative bound. From \(J=KG/H^2\), (5) and (7),
\[
 J\le \frac{j_0}{(1+j_0x)^2}
       \left(1+114x+\frac{25D x^2}{8g}\right).
\]
Consequently
\[
 I(1/4)\le
     1+\frac{114\log(1+j_0/4)}{j_0}+\frac{D}{g j_0}
        <1+.000011.
\]
Here \(\log(1+y)/y\) decreases,
\(\log(1+5\cdot10^7)<18\) and \(D/(g j_0)=p/(2g)\).

At \(x=1/4\), (5) gives \(N\ge D/640\). Thus
\(I<1+2N\) and \(I>1-6N\), proving \(R>0,\ QT_x>0\).
Also \(G\ge3D/160,\ H>gD/5\), so \(GH>3gD^2/800\).
As \(D>1/12\) this gives \(2(GH)^2>K\), again contradicting (2).
This completes the proof of (1).

The rational and elementary-function inequalities are checked by
[reversal.py](reversal.py). These are necessary restrictions on
the selected axis. They do not require the angular derivative to
vanish.
