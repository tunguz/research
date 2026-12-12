# The bounded side of the AdS sphere and reflection

Take the compact cap sphere \(\mathcal S\) of
[ADS_SPHERE.md](ADS_SPHERE.md), at any fixed \(0<K<32/729\).
Write \(\mathcal B\) for its bounded side and use the coordinates
\((u,h_0,\tau)\) of that note. Regular left caps are the plane
\(\tau=0\), and \(\mathcal U\) denotes the open section
\(\mathcal B\cap\{\tau=0\}\). Keep \(A,D\) for the two completed
poles and \(m\in(1/3,1/2)\) for the upper homogeneous root.

**Theorem.** The whole open set \(\mathcal B\) consists exactly
of initial caps reaching a second simple cap, either regular or
with one of the admissible singular exponents. Reversal is a
real analytic involution \(\mathscr R\) on \(\mathcal B\). It satisfies
\[
  \mathscr R^*\alpha=-e^{-\mathfrak r}\alpha,\qquad
  \alpha=-\cos\tau\,du+\sin\tau\,d(2\sqrt3\,h_0+4\tau),\qquad
  \mathfrak r=\log(\kappa_R/\kappa_L), \tag{1}
\]
where the \(\kappa_i\) are the inward slopes. Thus the finite
regular profiles at fixed \(K\), with all orders and also the
affine profiles included, are exactly
\[
                   \mathcal U\ \cap\ \mathscr R(\mathcal U).
 \tag{2}
\]
The following descriptions use singular as well as regular caps.

* There is an explicit two-dimensional convex region \(\mathcal E\)
  in \(\mathcal U\) with just one boundary point removed.
  Its image by \(\mathscr R\) meets it only at the lower homogeneous
  shot \(H\). The complement of their union in \(\mathcal B\)
  is homeomorphic to \(S^1\times\mathbb R^2\), by a section at
  the maximum of \(U\).
* The entire fixed set of \(\mathscr R\) is a single properly
  embedded open interval. Both ends tend to \(D\). In particular
  all symmetric solutions are intersections of that one interval
  with the plane at \(\tau=0\).
* At every point of the sphere except \(D\), \(\mathscr R\) extends
  continuously from the bounded side by assigning the value \(D\).

The plane section in (2) need not be transverse. The theorem does
not assert that \(\mathcal U\) is connected. Formula (1) of
[the sphere theorem](ADS_SPHERE.md) expresses exactly what remains
to be proved about its topology to rule out extra circles.

## 1. A trichotomy in the whole cap strip

Use the same autonomous equations and inward orientation as in
[the past-cap construction](ADS_SPHERE.md#1-every-past-end).
Thus \(q=\sqrt Q,\ dx/ds=q,\ p=U_s,\ y=h_s,\ r=Q_x/q\), with
\[
 U=2\log G+\log P,\qquad h=-\log P/2,\qquad
 D_{\rm pot}=6G+L+J-4,\quad L=P/G,\quad J=K/(GP^2).
\]
Use \(D_h\) for the \(h\)-derivative of this potential at fixed \(U\).
Then
\[
 \begin{gathered}
 rp=D_{\rm pot}+p^2/4+3y^2,\qquad
 (p/q)_s=-(p^2/4+3y^2)/q,\qquad
 y_s=-ry/2-D_h/6,\\
 Q_{xx}=6G-2,\qquad r_s=6G-2-r^2/2 .
 \end{gathered} \tag{3}
\]
A nonconstant trajectory here means \(G,P\) are not both constant.
Its \(U_x=p/q\) decreases strictly, since equality on an interval
would give \(p=y=0\) there and hence constant warp factors.

### Ends where the volume derivative of \(U\) points inwards

If \(U_x<0\) anywhere then the future volume endpoint is finite
by concavity of \(e^{U/4}\). Reverse the orientation near that end.
The arguments of [the cap construction](ADS_SPHERE.md#1-every-past-end)
using \(U_x>0\) in that new orientation give \(Q\to0\), finite
nonnegative inward slope, and finite log fluxes. They use the
bounded-state conclusion on the full line only in excluding slope
zero. For the local version with slope zero, \(G\) is still bounded
near the end. Indeed on a component with \(G>1\) the flux
\(Q(\log G)_x\) increases strictly from a nonnegative value,
including when the component starts at the endpoint with zero
flux. Such a component in a fixed short neighborhood can only
continue to its outer edge with \(G\) increasing.
Hence \(|Q_{xx}|\) is bounded and \(Q=O(x^2)\) in distance from
the end. Taylor's inequality as in the cap construction gives
bounded \(r\) there, increasing the upper bound on \(Q_{xx}\)
as necessary and using a slightly smaller neighborhood.
Energy now gives a compact state as \(s\to-\infty\) in the
new orientation.

Every translated limit there is a full-line trajectory as in
[the long-interval classification](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
Thus the inward state tends to \(E_+\) or \(E_-\), by the same
scalar \(r\) crossing argument. Since \(q\to0\) as
\(s\to-\infty\), only \(E_+\) is possible. The decaying-mode
argument at that end in the cited proof forces \(G\) affine.
In particular a double endpoint of this kind forces the entire
trajectory to be affine, with inward volume formulas
\[
      G=m+c x,\qquad Q=x^2(\gamma^2+c x),\qquad
      P=G+\frac{(1-2m)m^2}{G},\qquad \gamma^2=3m-1 .
 \tag{4}
\]
Indeed the first two follow from the upper limit and
\(Q_{xx}=6G-2\), and the third from
\(P/G=2-2G+(Q(\log G)_x)_x\).
It follows that \(U_x\) has the sign of \(c\), since
\(G^2P=G^3+(1-2m)m^2 G\).
The current reversed orientation has \(U_x>0\), so \(c>0\).
Such a trajectory cannot also have a finite simple cap on the other
side since \(Q\) in (4) stays strictly positive for \(x>0\).

Consequently for any trajectory starting at a simple cap, once
\(U_x<0\) it must end at another simple cap. The strict exponent
gaps and parametrization then follow from
[the singular cap formulas](ADS_SPHERE.md#2-singular-cap-coordinates),
which use only the equations and finite simple slope.
The same conclusion holds on either side of an interior maximum
of \(U\) for a nonconstant trajectory, even when no cap was given
in advance, since (4) cannot have such a maximum.

### The alternatives for positive derivative

Call the following strict open condition escape:
at some interior point
\[
                G>1,\qquad G_x>0,\qquad Q_x>0 .
 \tag{5}
\]
Once true it persists. The flux \(Q(\log G)_x\) and \(Q_x\)
then increase strictly by the equations. A trajectory that escapes
can neither reach an opposite cap nor tend to a homogeneous state.

It remains to consider a nonconstant shot with \(U_x>0\) throughout
and no escape. Then \(G\) is bounded away from its initial cap.
In fact on \(G>1\), (3) forces \(r>0\). An increase through any
larger value above one would imply (5).
If the future endpoint in volume is finite, \(Q_x\) has a finite
limit by boundedness of \(G\). The positivity of \(Q\) and
continuation via energy show \(Q\to0\). The inward slope is
nonnegative. A strictly positive slope produces a cap as before.
At a zero slope, bounded \(G\) gives the same double-end analysis
as above, now with \(c<0\) in (4). The unique initial unit-slope
cap is \(D\) by [the affine formula](FIXED_K_TAIL.md#one-long-side-or-two).

If the future volume interval is infinite then \(r\) stays
bounded on the tail. For detail, choose \(M>0\) larger than
an upper bound on \(Q_{xx}\) past a fixed point \(x_0\).
For all large \(x\), \(x-Q_x/M\ge x_0\) by the strict excess in
the choice of \(M\). Taylor's upper bound at that point gives
\(Q_x^2\le 2M Q\). Also \(Q=O(x^2)\) so proper time is infinite.
Energy gives a compact state in the tail, and translated limits
as before imply convergence to \(E_+\) or \(E_-\). The latter
would give exponential decay of \(q\) and finite volume length,
so the state tends to \(E_+\).

The constant \(G,P\) trajectories with a simple initial cap occur
at the two homogeneous roots. The upper is \(A\) and the lower
is \(H\), with \(Q=x+(3G-1)x^2\). Thus \(H\) reaches another
simple cap. This proves that each shot lies on the sphere
\(\mathcal S\), escapes or reaches a finite opposite simple cap.

### Identification of the two open sets

Both the escape set and the set reaching another simple cap are
open. The latter assertion follows by taking transverse cuts near
the two caps and using the local analytic inverses from
[the cap construction](ADS_SPHERE.md#existence-uniqueness-and-local-coordinates).
The set of regular initial data \(g>1\) is unbounded and escapes
by the inward derivative and slope at the axis. The shot \(H\)
belongs to the other nonempty open set. There are exactly two
components of the cap strip minus \(\mathcal S\). Indeed the
sphere is compact inside the strip and separates \(\mathbb R^3\)
into two components by the sphere theorem. The bounded component
lies strictly within the strip, and one can keep paths in the
unbounded component in the strip by clipping their third
coordinate outside any smaller closed strip containing the sphere
and the two path endpoints in its interior.
Thus the bounded side is precisely the set reaching a second cap.

## 2. Analytic reflection and the maximum section

The cap at the opposite endpoint, normalized again to slope one,
defines the map \(\mathscr R\). It is analytic by the same transverse
cuts and analytic flow, and is an involution by uniqueness.
The slope ratio is positive analytic too, since it is obtained
by comparing \(q\) on a common cut with its value in the reversed
unit normalization. Under reversal \(p,y,r\) change sign and
\(q\) is multiplied by \(\kappa_L/\kappa_R\). Applying the
[cap flux formula](ADS_SPHERE.md#the-flux-at-a-singular-cap)
proves (1). Moving the intermediate cut does not affect the form
by conservation and annihilation of the time direction. The
form \(\alpha\) is a contact form, since
\(\alpha\wedge d\alpha=-2\sqrt3\,du\wedge d\tau\wedge dh_0\).
The equality (2) follows directly from regularity being equivalent
to \(\tau=0\) at each cap.

### Two exceptional regions

On the regular plane, let
\[
  \mathcal E=\{(u,h_0,0):D_{\rm pot}(u,h_0)\le0\}
                        \setminus\{A\}.
\]
The potential in these coordinates is
\(6 e^{u/2+h_0}+e^{-u/2-3h_0}+K e^{-u/2+3h_0}-4\).
It is strictly convex and tends to infinity in every unbounded
sequence, since its three exponent vectors span the plane with
the origin interior to their triangle. Its zero level is a
smooth strictly convex oval. Indeed at \(A,H\) the value is zero
and the \(u\) derivatives \(2(3G-1)\) have opposite strict signs.
Thus its minimum is negative and no zero is critical.

At a regular axis \(U_x=D_{\rm pot}\) in unit normalization.
Hence \(\mathcal E\subset\mathcal U\) by section 1, with the constant
case \(H\) included. At a singular cap \(U_x\) is strictly positive
near that axis in inward orientation by the exponent in the cap
formula. On any nonconstant trajectory strict decrease of \(U_x\)
therefore gives
\[
            \mathcal E\cap\mathscr R(\mathcal E)=\{H\}.
\]
Indeed such an intersection would require a nonpositive initial
and a nonnegative final derivative in the same volume coordinate.

### The other caps

On every trajectory from
\(\mathcal B\setminus(\mathcal E\cup\mathscr R(\mathcal E))\),
\(U\) has a unique interior maximum. Conversely at a maximum the
permitted energy data are
\[
  p=0,\qquad (U,h,y)\in\Sigma
    =\{D_{\rm pot}(U,h)+3y^2=0\},\qquad r\in\mathbb R .
\]
Here \(\Sigma\) is a smooth sphere by strict convexity, for instance
by radial projection from the minimum. Exclude its two points
with \(y=D_h=0\), which we also call \(A,H\). To check the list,
\(D_{\rm pot}=D_h=0\) gives \(L=2(1-G),\ J=2(1-2G)\),
hence exactly the two homogeneous roots. At such points the
warp factors are constant for any initial \(r\). Every other
choice gives a nonconstant trajectory with \(U_x\) decreasing
strictly through zero, even if \(y=0\) there. Thus both sides
reach simple caps by section 1. The data give precisely one
oriented trajectory up to translation in \(s\) and positive
scale of \(q\).

This proves a bijection
\[
       (\Sigma\setminus\{A,H\})\times\mathbb R
         \longrightarrow
       \mathcal B\setminus(\mathcal E\cup\mathscr R(\mathcal E)).
\]
It is continuous by cap coordinates at finite cuts. Its inverse
is continuous by bracketing the unique maximum between points
with opposite signs of \(U_x\), so no transversality at that
maximum is required. This proves the claimed homeomorphism.
Reflection on these coordinates is
\((U,h,y,r)\mapsto(U,h,-y,-r)\).

## 3. The fixed interval and the boundary limit

On the maximum section the fixed choices have \(y=r=0\).
Thus the fixed set is parametrized by the oval
\(D_{\rm pot}=0\) with \(A\) removed, including the constant
shot \(H\) at its own point. Indeed at \(H\) the corresponding
choice \(r=0\) gives the midpoint of the constant profile, and
only \(H\) can be fixed in either exceptional region. This
parametrization is continuous at \(H\) as well, since the
flow from \(r=0\) to each cap is finite with regular cap
coordinates there.

We check that both limits along the oval towards \(A\) are
the missing pole \(D\) of the orbit sphere. These center data
have \(r=p=0,\ \Gamma=\delta e_\theta\) with
\(e_\theta=(\cos\theta,-\sin\theta)\), \(\delta\to0\),
and \(\theta=0\) or \(\pi\), since time reversal fixes the
center and negates the second component of the mode.
At nonconstant points \(\delta>0\). Indeed if \(g_2=q^2 G_{xx}/G=0\)
there then \(G_x=0\) and the log equation gives
\(L=2(1-G)\), so \(D_{\rm pot}=0\) gives a homogeneous point.
In either direction from the center use the wing ending at
\(p(T)=-p_0\) with the fixed small terminal number of
[the central passage](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing).
There is no terminal phase restriction for singular caps.
The criterion \(p(0)=0\) for the wing is
\[
          -A_0 e^{-\gamma T}+\delta^2 I(\theta)
                    +o(e^{-\gamma T}+\delta^2)=0 .
\]
Here \(A_0,I(\theta)>0\) by
[the single-wing calculation](FIXED_K_TAIL.md#the-scalar-matching-amplitude).
As in [the missing pole analysis](ADS_SPHERE.md#4-the-missing-pole),
this gives a large solution
\(e^{-\gamma T}\sim\delta^2 I(\theta)/A_0\) by the uniform
inverse argument in a bounded change of \(T\). The obtained
trajectory is the required one by uniqueness in the local
coordinates \(r,p,\Gamma\) at the center. Its terminal state
tends to the affine one, which maps to cap \(D\) by the analytic
cap inverse of that proof. This gives the two limits.
In particular the continuous injection of the open interval
into \(\mathcal B\) is proper and hence an embedding.

Finally, let arbitrary caps in \(\mathcal B\) approach a point
of \(\mathcal S\setminus\{D\}\). The limiting trajectory tends
to \(E_+\), including when it is the constant shot \(A\).
Use a fixed sufficiently late incoming cut on it and on all
nearby shots. The signed stable test \(\Phi\) there is negative
on \(\mathcal B\) by [the orientation proof](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d).
For the boundary passage to the same terminal \(p=-p_0\) use
[the stable difference formula](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
Its only matching condition on the initial cut is
\[
             \Phi+e^{-\gamma T}c(T)=0,\qquad
                             c(T)\to c_\infty>0 ,
\]
where the coefficients also depend on the incoming cut data.
The estimates hold uniformly on a neighborhood, since only
the data there are used in this passage. A large solution
exists by bracketing \(e^{-\gamma T}\) between two fixed
positive multiples of \(-\Phi\). By uniqueness it gives the
actual forward trajectory. Again no terminal phase condition
is needed since a whole neighborhood of the terminal reference
state gives simple caps. The terminal state tends to the
affine reference, so \(\mathscr R\) tends to \(D\), as claimed.
Also \(\mathfrak r\to+\infty\) by the passage scale estimate,
since the initial cut scale in unit normalization stays finite
and strictly positive.
