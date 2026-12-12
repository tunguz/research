# A comparison theorem at prescribed slopes

This result concerns arbitrary regular solutions, including distant
members of different orders. The angular constants can differ. It
also applies on each limiting face with two simple axes.
Use \(Q=0\) at \(x=a,b\), \(\Lambda=-1,\ c=1\), and
\[
 R=Q_x,\quad A=Q(\log G)_x,\quad d=Q(\log(GP))_x,\qquad
 L=P/G,\quad J=K/(GP^2).
\]
For the limiting cases with \(L=0\), omit \(d\) and use the
scalar equation in [ADS_COMPONENTS, (6)](ADS_COMPONENTS.md).
Throughout, \(0<G<1\) in the open interval.

## 1. The two functions

Use the increasing coordinate \(S=R+2x\), with \(S_x=6G\);
a prime now means an \(S\)-derivative. Put
\[
 X=(S^2-R^2-4Q)/4,\qquad h=6QG,\qquad Z=h-2S^2/3+4X .
\]
Then
\[
    X'=x,\quad X''=1/(6G),\quad
    h X''=SX'-X-(X')^2,\quad
    Z''=L/(6G).                                                \tag{1}
\]
Indeed \(h'=R+A\), hence
\(Z'=2S/3-R+A\), and \(A_x=2G-2+L\).
The functions \(X,Z\) are the second elementary symmetric
functions of two matrices, respectively. The first has diagonal
\(S-x,x\) and link \(\sqrt Q\); the second is
\(\mathcal J_1\) of [the cubic pencil](ADS_PENCIL.md), since
\[
 Z=S^2/3-(R^2+4Q-6QG).
\]
The comparison proof uses only (1) and the energy.

**Theorem.** Fix both axis positions and both inward slopes.
In particular the two profiles have the same \(S\)-interval.

1. On every positive sign interval of \(X_1-X_2\) there is a
   point where \(Z_1>Z_2\), and likewise for negative signs.
   Thus \(Z_1\le Z_2\) implies \(X_1\le X_2\). The number of
   strict sign changes cannot increase in going from \(Z_1-Z_2\)
   to \(X_1-X_2\).
2. The same assertions hold for infinitesimal variations at
   fixed slopes and positions, with a fixed type at each axis.
   The linearized scalar operator for \(X\) with \(Z\) held
   fixed has a strict positive quadratic form with the sign
   chosen in (6) below.
3. The function \(Z(S)\) alone determines the entire profile
   at these slopes. A strict pointwise ordering of \(Z\)
   anywhere in the interior, with weak ordering everywhere,
   gives a strict ordering of \(Q\) throughout \(a<x<b\).
   The direction is reversed. The same order reversal holds
   infinitesimally.

The order comparison in the last assertion uses the original
volume coordinate \(x\). It does not assert pointwise ordering of
\(G\), or that the \(Z\)'s from different solutions are comparable.

## 2. The positive comparison function

On a single profile take \(f=(QG^5)^{1/3}\). With \(B=(R+5A)/3\)
one has \(f'/f=B/h\). Define
\[
 \begin{split}
  C_1&=h f''/f-R f'/f+1-4X'',\\
  C_0&=\tfrac14 h(f'/f)^2-R f'/f+1-4X'' .
 \end{split}
\]
One has \(C_1<0,\ C_0\le0\). In fact
\[
 \begin{split}
  6G C_1 &= 6G-4+B_x+B(B-2R-A)/Q,\\
  6G C_0 &= 6G-4+(B^2/4-RB)/Q.                               \tag{2}
 \end{split}
\]
Use the energy in the form
\[
 Q(6G+L+J-4)=R^2/4+3RA/2-3A^2/4-(d-(R+A)/2)^2 .
\]
It suffices that the left side with \(J\) omitted be at most
the first three terms on the right. This inequality also holds
on the \(L=0\) faces by (6) of the cited limit equations or
passage to a limit. Substituting in (2) gives
\[
 \begin{split}
  6G C_1&\le -4/9-2L/9-
                \frac{3R^2-10RA+11A^2}{36Q},\\
  6G C_0&\le -L-\frac{(R-A)^2}{18Q}.                           \tag{3}
 \end{split}
\]
In the second row strict negativity is immediate for \(L>0\);
weak negativity suffices throughout the proof. The first
quadratic is positive definite. See
[the algebra checks](verify_spectral_comparison.py).

## 3. Nonlinear comparison

Write \(u=X_1-X_2,\ v=Z_1-Z_2\); use the second profile for
all unindexed coefficients. Subtraction of (1) gives
\[
 0=h_1u''-Ru'+(1-4X'')u+(u')^2+v X'',\qquad
                        h_1=h-4u+v .                          \tag{4}
\]
At an axis \(u=0,\ u'=0\), by (1) and the fixed data.
For a regular axis \(f\) is comparable to the cube root of
the distance in \(S\). More generally if \(G_i\) vanishes
to order \(j_i\in\{0,1,2\}\), then writing \(s\) for that
distance, one has
\[
 u=O(s^{1+1/(1+\max(j_1,j_2))}),\quad
 f\asymp s^{(1+5j_2)/(3+3j_2)} .
\]
These powers follow by integrating \(S_x=6G\), then \(u'\).
In particular \(u/f\to0\) at either axis even when the
types differ.

On any positive interval of \(u\), take an interior positive
maximum of \(u/f\). There \(u'=u f'/f,\ u''\le u f''/f\).
If \(v\le0\) at this point, then \(0<\lambda=h_1/h<1\)
and \(u\le(h-h_1)/4\). Equation (4) yields
\[
   0\le u\{\lambda C_1+(1-\lambda) C_0\}+v X''<0 .
\]
Thus \(v>0\) there. Swap the two profiles for a negative
interval. This proves part 1.

If \(v\le0\) everywhere, we have \(u\le0\). If \(u=0\)
at an interior point then \(u\) vanishes identically, by
the strong maximum principle applied locally to (4) with
drift \(u'-R\) and the zeroth-order coefficient replaced
by its negative part. Indeed \(h_1>0\) and the resulting
left side without the \(v X''\) term is nonnegative.
Equation (4) then gives \(v=0\). Finally
\[
           Q(x)=\sup_S\{xS-X(S)\}-x^2                       \tag{5}
\]
by (1), with a unique interior maximizer for each interior \(x\).
This proves the asserted strict ordering. Equal \(Z\)'s force
equal \(X\)'s and hence equal \(Q,G,L\) by (5) and (1).
For \(L>0\), \(P=GL\) and \(J\) is recovered from its flux
equation, so \(K\) is fixed as well.

## 4. Linear comparison

Put \(u=\delta X,\ v=\delta Z\) at fixed \(S\).
The endpoint power bounds still apply by analytic dependence
at fixed vanishing order. The linearized equation and the
ground-state identity are
\[
 \begin{split}
  -(u'/Q)' +(4-6G)u/h^2 &= v/h^2 ,\\
  \int\left(\frac{(u')^2}{Q}+\frac{4-6G}{h^2}u^2\right)dS
     &=\int\left(\frac{f^2}{Q}\big((u/f)'\big)^2
                     -\frac{C_1}{hQ}u^2\right)dS .             \tag{6}
 \end{split}
\]
Indeed \(Q'/Q=R/h\). The boundary term \(u^2 f'/(Qf)\)
vanishes by the same power bounds and \(f'/f=O(1/s)\);
all integrals converge. The right side is positive for any
nonzero variation \(u\). This holds on each sign interval
separately and gives the infinitesimal claim, or one may repeat
the maximum proof with \(C_1\) alone. By (5) one has
\(\delta Q(x)=-u(S(x))\).

For example, on the A-to-C and C-to-C faces with \(J=0\),
the difference \(X-Z\) is the \(z\) of
[the zero-count theorem](SIMPLE_ENDS.md). More generally the
identity \(hZ''=SZ'-Z-(Z')^2\) holds on all three \(J=0\)
faces in the translation used there. Thus in (6) the second
variation variable itself solves
\[
  (v'/(QL))'=\frac{4u-v}{h^2}-\frac{v}{hQL}.
\]
This leaves a single scalar equation coupled to the positive
inverse in (6). Strict positivity of that inverse alone does
not give uniqueness for this coupled boundary problem.
