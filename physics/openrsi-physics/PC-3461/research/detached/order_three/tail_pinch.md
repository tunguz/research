# Excluding a high warp after the second mode zero

Take a regular non-affine match with \(K>0\) and **positive inward**
\(W=G_{xxx}/G\) at the shooting axis. Use unit starting slope of \(Q\),
and put
\[
 \frac{dx}{ds}=\sqrt Q,\quad A=G_s,\quad r=Q_x/\sqrt Q,\quad
 U=QG_{xx},\quad V=Q^{3/2}W,\qquad \epsilon=2^{-11}.
\]

**Computer-assisted theorem.** At or beyond the second interior
zero of \(W\), the following conditions cannot hold together.
\[
                  G\ge1-\epsilon,\qquad r>0,\qquad A<0.       \tag{1}
\]
There is no smallness condition on \(K\). The argument uses only the
starting sign, so it applies at every order at least two. At positive
order three the inward signs agree. Applying (1) **from the other
axis** excludes a sample with
\[
            G\ge 1-\epsilon,\qquad r<0,\qquad A>0
\]
at or before the middle mode zero. In particular this bounds the
warp on a rising approach to the first zero once \(r<0\).
This is an exclusion for the profile itself. It does not assert a
sign for an angular derivative or settle connectivity.

## A low valley forces a bounded drop

Suppose (1) holds at a point called the target. Use the
[logarithmic equations](reversal.md#flux-selected-axis), with
\[
 H=GP,\quad T=\log(GH),\quad t=T_s,\quad
 a=A/G,\quad z=H_s/H,\quad L=P/G,\quad J=K/(GP^2).
\]
We do **not** impose the orientation by flux. The identities are
\[
\begin{aligned}
 H&=G(2G(1-G)+rA+U)-A^2,&
 H_s&=2G(A+rU)+G^2V-AU,\\
 r_s&=6G-2-r^2/2,&
 a_s&=2G-2+L-ra/2,\\
 6G-4+L+J
   &=rt-a^2+az-z^2=(r+3a)t-t^2-3a^2,\qquad t=a+z .
\end{aligned}                                                 \tag{2}
\]
Throughout, \(0<G<1,\ H>0,\ 8GH\le1\). The energy at the target
forces \(t>0\), since \(r>0\) and \(6G-4>0\). Concavity of \(T\)
in \(x\) makes \(t>0\) on the entire preceding interior interval.
Thus \(G\ge2/3\) there implies \(r>0\). Also \(r>-2\) everywhere
before the target. Otherwise, until the next crossing of \(G=2/3\),
the comparison \(r_s\le2-r^2/2\) keeps \(r\le-2\), a contradiction
at the crossing.

At any point before the target with \(G<1-\epsilon\) **or** \(A>0\),
\[
                     GH=G^3 L<2\epsilon.                       \tag{3}
\]
In fact the maximum \(M\) of \(G\) between that point and the target
is strictly interior, as \(A<0\) at the target. We have
\(M\ge1-\epsilon\) and \(A=0,\ U\le0\) at the maximum. Thus
\(G^3 L\le2M^3(1-M)<2\epsilon\) there. Monotonicity of \(T\)
gives (3).

Suppose at a sample before the target that
\[
          .15<G<.94,\qquad r<3,\qquad r<7G+.075 .             \tag{4}
\]
As \(r_s<4-r^2/2\), the bound \(r<3\) persists. From (2) we have
\(a>-1.16\), since otherwise \(r+3a<0\) and \(-3a^2<-4\).
The bound \(r<7G+.075\) also persists. At a first equality,
\[
       r_s-7G_s<(6+7(1.16))G-2-(7G+.075)^2/2<0
\]
by the discriminant.

There can be no subsequent local minimum of \(G\) with value
\(m\le.94\) before the target. Indeed (2) at such a minimum implies
\(G^3L\ge2m^3(1-m)\). By (3) we need \(m^3(1-m)<\epsilon\),
hence \(m<.082\) by the values at \(.082,.94\) and unimodality.

Consider the excursion through this minimum with \(G\le.15\),
between consecutive visits to \(.15\). We have just shown that
\(r<9/8\) there. Also \(r>-9/8\) there by the
[cap test](orient_energy.md) with its parameter zero. Here is
a direct verification of the needed part. If \(b=-r\ge9/8\) at
such a point, then \(D=1+b^2-9G>0\). While \(D>0\), we have
\(b_s=2+b^2/2-6G>(8-b^2)/6>0\) up to the target, using \(r>-2\).
At a first \(D=0\), \(D_s\le0\) forces
\(a\ge c=b(8-b^2)/(3(1+b^2))>0\). Completing the square in (2)
would give \(6G-4<b^2/4-3bc/2-3c^2/4\), impossible since
\[
       6G-4-b^2/4+3bc/2+3c^2/4
            = \frac{(8-b^2)(4b^2-5)}{12(1+b^2)^2}>0 .
\]
Hence \(b\) would remain positive up to the target, a contradiction.

Start at the minimum and go toward the end of this excursion on
the side with initial \(b\ge0\). Use the forward direction if
\(r\le0\), the backward direction otherwise. In this local direction
write \(b=-r\) and \(\alpha=(\log G)_s\), reversing both velocities
when changing direction. The energy identity (2) is unchanged.
Now \(b_s\ge1.1+b^2/2\) and \(0\le b<9/8\). We have
\[
 \alpha_s=2G-2+L+b\alpha/2
   \le 2-4G+b^2/4-b\alpha-3\alpha^2/4
\]
by the same completion of the square. Consequently \(\alpha\le1.3b\)
since at equality
\((\alpha-1.3b)_s\le-.6+3.8G<0\), and initially \(\alpha=0\).
Thus
\[
       \log(.15/m)
           \le 1.3\log\left(1+\frac{(9/8)^2}{2.2}\right)
           < \log(.15/.082).
\]
This proves the claim. No monotonicity of \(G\) on the excursion
was needed.

## A test on the first rise

In particular a sample in (4) with \(A<0\) is impossible. We show
that a sample strictly **before the first zero** in (4) with
\[
                     A>0,\qquad X=r-3a>0                     \tag{5}
\]
is impossible too. After this sample \(G\) rises to .94 and never
falls below .94 again before the target, since otherwise there
would be a minimum excluded above. More explicitly, \(A\ge0\)
until the first visit to .94 since a negative value before then
would force a later lower minimum.

Through the target, \(X_s=4-3L-rX/2\) keeps \(X>0\).
Indeed \(L<2\epsilon/(.15)^3\) while \(.15\le G\le.94\)
by (3), and \(L\le 1/(8G^3)<4/3\) above .94.
At the first mode zero, \(U>0\) by \(V_s=-10U-3rV/2\)
and the initial positive sign. If this happened by the first visit
to .94, then \(a\ge0,\ r>3a\) there, so
\[
                   L=2(1-G)+a(r-a)+U/G>2(1-G),
\]
contradicting (3) since \(G^3(1-G)>\epsilon\) on \([.15,.94]\).
Both the first and second zeros must therefore
lie in the high region \(G\ge.94\).

In this high region, \(a>0\) implies \(L<.0012\) by (3).
Completing the square in (2) gives
\[
        24G-16+4L+4J
           =r^2+6ra-3a^2-(r+a-2z)^2 .                       \tag{6}
\]
Thus if \(a>0\), then \(r>3a\) and \(3r^2>24G-16\), hence \(r>1\).
At the first zero we have \(a<.003\). This is immediate for
\(a\le0\), and otherwise \(U>0\) gives
\(.0012>L>a(r-a)>2a/3\). This bound persists from the
first to the second zero since \(a_s<0\) at \(a=.003\).
By \(0<r<3\), (6) now gives \(r^2>24G-16-.054\) between these
zeros. The [mode equation](middle.md#counting-the-zeros) for
\(Y=Q^{7/4}W\) has potential
\[
              \frac{35}{2}G-\frac52-\frac{35}{16}r^2
          <32.5-35G+\frac{35}{16}(.054)<0 .
\]
Its nontrivial solution cannot have two consecutive zeros there,
by integration against \(Y\). This proves the test.

## Interval proof of reaching an exclusion

Write \(g=G(0),\ p=P(0),\ D=K/(2gp),\ w=p+D,\ q=D/w\).
The initial curvature \(\lambda=D-2(1-g)(p-g)<0\) gives
\(g<p,\ q<2/3\), and \(8g^2p\le1\) gives \(g<1/2\), so
(3) applies at the start. Therefore \(g^3<g^2p<2^{-10}\),
whence \(g<13/128\). The remaining initial inequality is
\(g/2+3p/16+D/48\le1\).

The [solver](tail_pinch.cpp) takes \(13\times86\) closed unit
squares in \(128g,128q\). There are 55 intervals for \(w\)
covering \([0,48]\), with 48 intervals of length \(1/32\), five
of length \(1/2\), then \([4,16]\) and \([16,48]\).
We use the [existing arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic)
and [divided solver](../zero_divided.md), with no tilt or variation.
The initial section \(r=32\) precedes the first node. The integrator
takes only steps shorter than .51, and each sample used for the
tests must have strictly positive \(v=-V/\lambda\). This verifies
the sample is still before the first zero since consecutive zeros
have spacing greater than .81. Geometric exclusions independent
of nodal position may be applied at any sample.

The program checks the initial inequalities, the universal interior
bounds, positivity of \(t=(G H_s+A H)/(GH)\), \(r>-2\), (3), and
the two exclusions (4) with \(A<0\) or with (5). Inconclusive
evaluations trigger bisection with both endpoints retained.
The maximum permitted depth is 40. An open box there aborts the
proof. From PC-3461, with assertions enabled, SymPy and C++20 Clang,
run the [verifier](tail_pinch.py) as follows.

~~~sh
python3 -B research/detached/order_three/tail_pinch.py
~~~

The full run used 65,386 leaves, including 1,441 rise tests and 28,244
growth tests. There were 491,939 sampled states and maximum depth
five. This computer-assisted argument is outside Lean.
