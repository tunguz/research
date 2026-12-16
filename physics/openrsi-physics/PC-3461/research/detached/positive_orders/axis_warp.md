# One axis has warp strictly below \(7/8\)

This estimate applies to every regular solution with \(\Lambda=-1\),
\(c=1\) and \(K>0\), independently of the order. The normalization of
the interval is immaterial. Write \(g_L,g_R\) for the two endpoint
values of \(G\).

**Claim.** \(\min(g_L,g_R)<7/8\).

Use the [logarithmic equations](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds),
with \(L=P/G\) and \(J=K/(GP^2)\). Here \(J\) is a field on the
interval. Let \(k_L,k_R\) be the inward slopes of \(Q\). We will use
\[
 \int (J-2G)\,dx=k_L+k_R,\qquad
 \mathcal U=\log(G^2P)\le \log(1/8),\qquad \mathcal U''\le0.
\]
The integral follows by differentiating
\(Q(\log(GP))'-Q'\). The two inequalities are the
[energy and concavity bounds](../../../FIXED_AXIS.md#2-locating-the-high-orders).
In particular \(L=e^{\mathcal U}/G^3\).

Suppose both values are at least \(7/8\). Begin at either axis and
write \(x\) for inward distance in the volume coordinate and \(k\)
for the corresponding slope. Let \(d\) be the first point where
\(G=7/10\), which exists by \(\langle G\rangle<1/3\).

## Before the first drop

On \(0\le x\le d\) we have
\[
 L\le125/343,\quad
 Q'\ge k+(11/5)x,\quad Q\le kx+2x^2 .
\]
For \(\ell=-\log G\),
\[
 (Q\ell')'=2(1-G)-L<2\ell.
\]
The linear function \(y=\ell(0)(1+2x/k)\) has \((Qy')'\ge2y\)
by the lower bound for \(Q'\). Thus \(\ell\le y\). Indeed
\((y-\ell)'(0)>0\), and as long as \(y-\ell\ge0\), its flux
\(Q(y-\ell)'\) is strictly increasing. Hence \(d>4k/5\), since
\((10/7)^5>(8/7)^{13}\).

Further,
\[
 (Q(\log J)')'=2-6G+L-2J\le-9/5-2J .
\]
In particular \(J\) decreases. Integration from the axis bounds the
flux above by \(-x(9/5+2J(x))\). Using the upper bound on \(Q\),
\[
 \left(\log\frac{J}{J+9/10}\right)'
 \le-\frac{9/5}{k+2x}.
\]
Since the fraction at zero is strictly less than one this gives
\[
 J(d)<\frac{9/10}{(13/5)^{9/10}-1}<2(7/10)^3 .
\]
For the last comparison raise \(1+(9/10)/(2(7/10)^3)\) to
the tenth power and compare with \((13/5)^9\).

## Integrated bound on the two end intervals

Put
\[
 Z=Q'-Q(\log(GP^2))',\qquad E=\sqrt{Z^2+4QJ}.
\]
The equations give \(Z'=L-2J,\ (QJ)'=JZ\) and hence
\(E'=LZ/E\le L\) on the open interval. Both \(Z,E\) start at
\(k\) and \(Z\ge-E\). Integrating gives
\[
 \int_0^d J\,dx\le k+\int_0^d L\,dx,\qquad
 \int_0^d(J-2G)\,dx<k ,
\]
because \(125/343<2(7/10)\).

On the remaining central interval \(J/G^3=K e^{-2\mathcal U}\)
is less than 2 at the two cut points by the bound on \(J(d)\).
Concavity of \(\mathcal U\) gives \(J<2G^3\le2G\) throughout
that interval. Adding the three estimates contradicts the integral
identity. This proves the claim.

All numerical comparisons in this argument are rational. The only
global inputs are the cited energy bound, concavity and regularity.

## Selecting the end by a flux at the central maximum

The argument gives a useful fixed choice of end, even though the
value at the other axis is unknown in a shooting calculation. Take
a maximizer \(x_*\) of \(\mathcal U\) on the closed interval and
orient so that
\[
             R=Q'-Q(\log(GP))'\le0\quad\text{at }x_* .
\]
Changing orientation negates \(R\). Its derivative is
\(R'=2G-J\). On the superlevel
\(2e^{2\mathcal U}\ge K\), concavity gives a single interval and
\(J=KG^3e^{-2\mathcal U}\le2G^3<2G\). Thus \(R\) is increasing
there. An empty superlevel is allowed. In either case the selected
end has all three properties below.

1. The initial value satisfies \(2g^4p^2<K\), since otherwise
   \(R\) is positive from the left axis to \(x_*\).
   For \(K=2gpD\) this gives \(D>g^3p\), or
   \(q=D/(p+D)>g^3/(1+g^3)\).
2. The selected initial \(g\) is less than \(7/8\). Indeed if
   \(g\ge7/8\), the first cut \(d\) above is strictly inside the
   superlevel, by \(J(d)<2G(d)^3\). At its first entry \(a\le d\)
   the same integrated estimate up to \(a\) gives
   \(R(a)\ge\int_0^a (2G-L)\,dx>0\) since \(a>0\). Thus \(R(x_*)>0\).
3. At no interior sample can all three inequalities hold
   \[
      2e^{2\mathcal U}>K,\qquad R>0,\qquad \mathcal U'>0 .
   \]
   Such a sample precedes \(x_*\) by concavity, and \(R\) would
   stay positive up to \(x_*\).

Each condition uses only data from one end. They do not require
computing the maximizer or comparing the two axis warps directly.

## High rising profiles at the selected end

There is also a simple interior exclusion independent of the order
or the sign of \(W\). With \(dx/ds=\sqrt Q,\ r=Q'/\sqrt Q\), no point
in the selected orientation can satisfy all three conditions
\[
           G\ge7/8,\qquad 0<r\le3,\qquad G_s\ge0 .
\]
Indeed \(0<r\le3\) persists as long as \(G\ge7/8\), by
\(r_s=6G-2-r^2/2\). Since \(r\to-\infty\) at the opposing axis,
a point with \(G_s=0\) would occur with the first two conditions
still valid. At this point put \(v=(\log P)_s\). The energy gives
\[
  0<6G+L+J-4=rv-v^2\le9/4 .
\]
It follows that \(0<v<r\), hence \(\mathcal U_s>0,\ R>0\). Also
\(J<9/4+4-6(7/8)<2(7/8)^3\), so \(2e^{2\mathcal U}>K\).
This contradicts the third selection property. This exclusion
is available even before a mode zero has been observed.
