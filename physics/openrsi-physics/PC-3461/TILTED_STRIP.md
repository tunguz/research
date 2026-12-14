# The projected discriminant through \(d=1/4\)

Use the notation of [the projected test](PROJECTED_STRIP.md) and
[the physical flow](VOLUME_CUT.md), with
\[
 z=d^2=3m-1,\quad K=k(m)=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2.
\]
**Computer-assisted theorem.** Put
\[
 K_q=k(17/48)=\frac{33049751}{764411904}=0.043235526326916018\ldots .
\]
Throughout \(K_q\le K<32/729\), both projected counts
\(B^J_+(K),B^J_-(K)\) vanish. Every prescribed signed level
\(c\ne0\) has exactly one regular nonconstant stable shot and this
shot is simple. This covers \(1.5040665\ldots\%\) of the full
angular range, a factor of \(5.34067\ldots\) in width over
[the preceding strip](SIX_STRIP.md). The calculation is outside Lean.

## 1. Reduction to a tilted band

The preceding strip reaches \(d_0=169/1024\). On
\(d_0\le d\le1/4\) the [unconditional reverse comparison](ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
applies to **all** stable shots and gives \(M_i=V/z<12\).
Here \(V=-\log t\), \(t=g^2 P_i/(2m^3(1-m))\), and \(g,P_i\)
denote the initial jets. In particular \(V<3/4\), so
\(t>e^{-3/4}>4/9\). Thus the [seven-z exclusion](VOLUME_CUT.md)
leaves only the following closed domain to test.
\[
          7z\le V\le12z,\qquad -1/4\le c\le1/4 .
\]
Writing \(X=\sqrt{2m(1-m)/P_i}\), the estimate
\(|\log X+cV|\le V/6\) gives
\[
     11/16< e^{-5/16}\le X\le e^{5/16}<22/16.
\]

We use \(S=t+16(m-11/32)\) to follow the change in volume
with \(m\). At each \(z\), this puts \(S\) between
\[
 e^{-12z}+\tfrac{16}3(z-1/32)
 \quad\text{and}\quad
 e^{-7z}+\tfrac{16}3(z-1/32).
\]
The first expression decreases since \(e^{-12z}>4/9\).
The second is convex, so its maximum occurs at an endpoint.
At \(z=d_0^2,1/16\) the [rational bounds](tilted_strip.py)
give \(20/32<S<26/32\) by these comparisons.
The exponential checks use the positive series through degree 11
with at most twice the first omitted term for the tail.

The initial boxes are
\[
 X\in[i,i+1]/16,\qquad S\in[j,j+1]/32,\qquad
 m\in[n,n+1]/1024,
\]
where \(11\le i<22,\ 20\le j<26,\ 350\le n<363\).
These closed boxes cover the stated domain including \(m=17/48\).
Even on the enclosing rectangle \(29/64\le t\le27/32\).

## 2. Transport and cuts

The [replay program](tilted_strip.py) pins the source of the
band calculation of [the volume proof](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions).
In the initial cuts and axis series use
\(t=S-16(m-11/32)\). Require \(7z\le V\le12z\) and apply the
two reverse signs in equation (5) there with \(a=1/4\).
The inherited weaker tests at \(a=1/2\) remain valid.
All these signs are evaluated using the physical \(t\).

For clarity, the [tilted Taylor variables](TUBE.md#2-a-volume-coordinate-following-the-change-in-the-double-end)
here have \(\nabla t=(0,1,-16)\). At fixed \(K,c\) take
\[
  (\delta X,\delta S,\delta m)
    =\left(\frac Xt(h_{\rm aff}'(U)+c),\ 1,\ 0\right),
    \qquad U=\log(g^2P_i).
\]
Indeed \(\delta t=1,\ \delta U=1/t\) and
\(\delta h_i=\delta X/X\). The formula in the checker uses
\(\chi=h_{\rm aff}'+1/2\) and
\(c=1/2+\log(\widehat g/(mX))/V\). If the solver shears
\(X\) by \(\alpha(S-S_*)+\beta(m-m_*)\), subtract
\(\alpha\) in the first slot of the direction. The Taylor model
uses the full row \((1,\alpha,\beta)\) to recover physical \(X\).
The covering check on the enlarged interval is unchanged with
\(S\) as the second variable.

For the initial powers of \(t\), the third Taylor direction
contributes to the state error through the full displacement
bound. The derivative error uses \(\delta t=1\), as in
[the initial power estimate](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation).
The center of \(t\) is dyadic and exact here. Subtracting \(11/32\)
from the center of \(m\) is exact by Sterbenz's lemma and multiplication
by 16 is exact. In the final subtraction, the shifted \(m\) term
is a multiple of \(2^{-50}\), the \(S\) center a multiple of
\(2^{-53}\), and the result lies in \((0,1)\). The original
\(2^{-46}\) center allowance is retained.

The axis series, five-variable propagation, pressure bounds at a cut,
necessary conditions, and tangent tests use the unchanged formulas,
interval arithmetic and compiler assumptions of the volume proof.
In particular the third input is still \(m\), so the corrections
in (3) of that proof for centered \(L,J\) apply. Subdivision
continues until exclusion or certification on each leaf.
A resource limit fails the tile.

## 3. Replay and conclusion

Run from the problem directory with Python 3 and Clang C++20.

~~~sh
python3 -B tilted_strip.py --jobs 3
python3 -B tilted_strip.py --audit tilted_strip_tiles.txt
~~~

The first command recomputes every interval test. The second
checks the rational bounds and [tile log](tilted_strip_tiles.txt)
only. Each \((j,n)\) tile starts with 11 boxes. In the log each
row gives \(j,n\), cells, axis attempts, trial steps, tangent
successes, flow exclusions, input cuts and maximum depth.

All 78 tiles passed. The 164,696 cells included 162,107 axis attempts
with 16,962,085 trial steps. Of the 82,777 leaves, 45,603 passed a
tangent test, 34,585 failed a necessary flow condition and 2,589
were excluded by input cuts. Maximum depth was 21.

Hence there are no stationary points on the added band, including
any on components inaccessible from the known branch. The
[properness and endpoint argument](PROJECTED_STRIP.md) gives
the asserted simple count. The [compact matching argument](EXTENDED_STRIP.md#5-replay-and-conclusion)
also gives one open interval per sign in the regular fibers on
the added band for all sufficiently high orders. The cutoff
is existential. Connectivity at arbitrary finite orders does
not follow.
