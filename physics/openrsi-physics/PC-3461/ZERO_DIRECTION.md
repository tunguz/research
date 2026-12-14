# The projected discriminant near zero angular constant

Use the ordered stable half-lines and the signed direction \(c\) of
[the all-angle volume test](UNIFORM_FLOW.md). The jet coordinates
\((g,P,D_0)\) have \(K=2gPD_0\), with \(P=P_i\).
The jet \(D_0\) is distinct from the affine double end \(D\).

**Computer-assisted theorem.** There exists \(K_s>0\) such that for
every \(0<K\le K_s\) and every real \(c\ne0\) there is exactly
one nonconstant regular stable shot with that signed direction.
The stable test has a simple zero at fixed \(c\), so
\[
                 B^J_+(K)=B^J_-(K)=0 .
\]
Each sign forms a single analytic graph over its open half-line,
joining the homogeneous and double ends in the compactification.

The [radial face proof](TAIL_FACES.md) already established the
absence of detached circles at sufficiently small \(K\) and the
uniform high-order connectivity consequence. What is new here is
global simplicity and uniqueness in the specified projection, a
stronger assertion than connectivity. The threshold is existential.
The following analysis and interval calculations are outside Lean.

## 1. Reduction to one face

Suppose that stationary shots at fixed \(c\) occur along a sequence
\(K\downarrow0\). The [limit and vertex argument](ALL_D.md)
allows \(c\) to vary along the sequence. It excludes convergence
to an affine end, to any of the three vertices or to the open
\(g=0\) face. The [second face test](ALL_D_P.md) excludes
\(P=0\). This leaves the open face \(D_0=0,\ g,P>0\).
At the limiting shot the direction tangent to a level of
\[
        c=\frac{\log(P/g)}{3V},\qquad V=-\log(8g^2P)
\]
must be tangent to the stable test on that face.

By [the all-angle test](UNIFORM_FLOW.md), every stationary shot
has \(V>2(3m-1)\). At the limit \(m=1/2\) this implies
\[
       8g^2P\le e^{-1}<.38,\qquad 6g+P/g\ge4 .                 \tag{1}
\]
The second inequality is the axis monotonicity condition.
We prove transversality everywhere on the open face subject
to (1), independently of whether a shot is reached from \(K>0\).

## 2. Coordinates and the direction to propagate

Use the first two sectors of [the face solver](TAIL_FACES.md#1-the-finite-domain).
Put \(r=\max(g,P)\), \(0<\theta=\min(g,P)/r\le1\).

* For \((g,P)=(r,r\theta)\), (1) gives \(r\ge1/2\),
  so \(8r^3\theta\le.38\) forces \(\theta\le.38\).
  Thus \(r\ge(4-.38)/6>.60\).
* For \((g,P)=(r\theta,r)\), suppose \(\theta\ge1/2\).
  The inequality \(6r\theta+1/\theta\ge4\) gives
  \[
     8r^3\theta^2\ge \frac{(4-1/\theta)^3}{27\theta}
                    \ge16/27 .
  \]
  The last function is increasing on \([1/2,1]\) by differentiation.
  This contradicts (1). For \(\theta<1/2\) the
  [single-cut exclusion](ALL_D.md#3-the-three-open-faces)
  gives \(r=P>5/8\).

We may therefore discard \(r<.60\) and \(\theta>.50\) in both
sectors. The upper bounds \(r\le1,8\), respectively, follow
from the usual jet inequalities. The checker also discards
\(8g^2P>.380001\), leaving a strict margin over (1).

In the variables \(a=\log(2g)\), \(b=\log(2P)\), the level
function is \((b-a)/[-3(2a+b)]\). Its differential has
one-dimensional kernel spanned by \((a,b)\), since \(2a+b=-V\ne0\).
As \(\log(2r)>0\), normalize the corresponding variation by
\[
        \delta r=1,\qquad
        \delta\theta=k=\frac{\theta\log\theta}{r\log(2r)}.        \tag{2}
\]
This is a nonzero multiple of the limiting fixed-\(c\) vector
in [the jet formulas](ALL_D.md#1-the-projection-in-jet-coordinates).

## 3. Face calculation and the logarithm at a vertex

The [driver](zero_direction.py) verifies the digest of the
[original flow](verify_tail_faces.cpp). The [modified initial
columns](zero_direction.cpp) use the regular cut state \(y\)
and its derivatives from [the same series](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis).
The first two columns are now
\(y_r+k y_\theta,\ y_\theta\). For the state enclosure use
the radii \(r_{\rm rad},\theta_{\rm rad}+\sup|k|r_{\rm rad}\)
and charge the interval errors in each column times its new
radius. This is the identity
\[
  y_r\Delta r+y_\theta\Delta\theta
  =(y_r+k y_\theta)\Delta r+y_\theta(\Delta\theta-k\Delta r)
\]
applied to the mean-value enclosure. The same first column with
its interval error encloses the tangent. All subsequent frame
changes and flow steps use the original variational system.

On intervals away from zero the code uses interval logarithms.
For a positive endpoint write it as \(2^n x\), \(1/2\le x<1\).
Use \(2\operatorname{atanh}((x-1)/(x+1))\) through degree 35.
The tail is bounded by
\(2(1/3)^{37}/(37(1-1/9))<2^{-50}\). The same series at \(1/3\)
puts \(\log2\) within \(10^{-15}\) of .6931471805599453.
When the interval touches zero and has upper bound \(b_0\le.01\),
use monotonicity of \(\theta|\log\theta|\) there in (2).

At the vertex \(A_+\) the unweighted variable \(\delta\log L\)
can be unbounded. On boxes touching zero replace it by
\[
                  W=(L/\ell_*)^{1/4}\delta\log L,
                  \qquad\ell_*=1/2048 .
\]
The [removable estimate](TAIL_FACES.md#removable-relative-estimates)
gives \(L(r,0)=L_r(r,0)=0\) at the regular cut. On the
interval enlarged down to zero, write \(l_-,l_+\) for lower
and absolute upper bounds on \(L_\theta\) and \(B\) for an
absolute bound on \(L_{r\theta}\). When \(l_->0\), (2) gives
\[
 |W|\le\frac{(b_0 l_+/\ell_*)^{1/4}}{l_-}
 \left(B+\frac{l_+|\log b_0|}{\inf r\log(2r)}\right).
\]
Indeed \(\theta^{1/4}|\log\theta|\) increases up to \(e^{-4}>.01\).
A missing relative estimate disables the vertex test.

Over a step of length \(h\), \(W'=HW/4+(L/\ell_*)^{1/4}\delta H\).
Use the series plus tail bounds \(H_*,L_*,B_*\) on
\(|H|,L,|\delta H|\) over the step. Integrating and bounding
the supremum gives the propagated absolute bound
\[
     \frac{|W|_{\rm in}+h(L_*/\ell_*)^{1/4}B_*}{1-h H_*/4}
\]
when the denominator is positive. As in the original flow it
is rescaled by the lower bound for the new first coordinate of
the normalized tangent.

In the [vertex block](TAIL_FACES.md#vertex) replace only
\(|\delta\log L|\le2\delta u\) by \(|W|\le2\delta u\) after
orienting \(\delta u>0\). This still implies
\(|\delta L|\le2\ell_*\delta u\), so all the original quadratic
estimates apply. In particular \(|\delta H|\le\delta u/2\)
and \(\delta u\) grows at rate at least \((\sqrt5-1)/2-1/32\).
Since \(|H|<1.1\) by the block coordinates, the outward rate
at the new boundary is at most \(1.1/4+1/4=.525\), strictly
smaller. Thus the cone is invariant. At \(L=\ell_*\) it agrees
with the original cone, so the verified exit sections suffice.
There is no inference about a derivative at \(\theta=0\) itself.

## 4. Verification and conclusion

Run the checks in [the reduction](ALL_D.md#replay-of-the-additional-check),
[the other face proof](ALL_D_P.md) and [the all-angle proof](UNIFORM_FLOW.md).
For this face run

~~~sh
python3 -B zero_direction.py --jobs 6
~~~

The **--source** option with a fresh path writes the full generated
C++ for inspection. Use the [same arithmetic assumptions](TAIL_FACES.md#7-replay-and-rounding).
The 64 equal ratio intervals in each sector are further split at
\(2^{-8},2^{-10},2^{-12}\), giving 134 closed intervals in total.
The replay passed the exit sections and both sectors with 33,104
accepted axis boxes and 15 uses of the vertex test. All terminal
branches exclude stability or prove transversality, including the
branches that approach a vertex arbitrarily closely.

This contradicts the last possibility for a stationary sequence.
Hence there is a positive interval adjacent to \(K=0\) with no
projected stationary point. At each fixed \(K\) there the
[proper projection argument](TUBE.md#6-from-the-derivative-to-connectivity)
gives exactly one shot on each nonzero signed direction and both
projected sums vanish. Neither the finite calculation nor the
compactness argument gives a numerical value of \(K_s\).
