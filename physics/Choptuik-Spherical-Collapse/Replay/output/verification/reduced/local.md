# One contour for the local spherical theorem

The [independent continuum proof](continuum_proof.md) verifies the
functional-analytic premises below. Its [alternative contour proof](continuum_spectral.md)
uses a periodic weight to dispense with the separate logarithmic-norm
bound. Its [physical section proof](section_proof.md) treats the
gauge quotient, common ray and collar restarts.

This branch uses the same signed half-return and physical time \(T\)
as the [dominant-line certificate](dominant.md). The qualitative mass law
is independent of this count. The [explicit interval](window_core.md)
also uses the inner spectral estimate. See the [checker](local.py), [record](local.json)
and [combined report](report.json).

## Background and local return

Use the [reconstructed RT existence theorem](rt_proof.md) with the error allowance in
[the Stage 1 audit](../audit/stages12.md#1-existence-and-input-boundary).
Keep the analytic continuation through the past cone, positive Jacobian,
two simple axial turns, and the fixed physical half-period. The replay
checks the reference hash, the exact-background estimates in Hypothesis B,
and the \(C^1,C^2\) first-return enclosures. The Track 2 axis expansion
locates the rising turn in the forward calculation. This does not require
establishing uniqueness of all possible echoes.

The [full-ball check](../audit/check_stage3_bounds.py) gives the following
brackets in physical log radius. The radii concern a single return.

| Class | Radius | Return time |
|---|---:|---|
| \(C^1\) | \(2\,10^{-27}\) | \([1.722693123573481,1.722759278654341]\) |
| \(C^2\) | \(3.5\,10^{-11}\) | \([1.722677295167573,1.722775107060249]\) |

The graph statement below is local with an unspecified neighbourhood.

An [independent first-turn calculation](continuum_return.md) now gives
the event on a \(C^1\) ball of radius \(10^{-10}\). At the two radii
above the time errors are below \(1.13\,10^{-21}\) and
\(1.99\,10^{-5}\), respectively. The new proof needs no second
derivative bound on the perturbed data. It covers through \(T+10^{-4}\),
which suffices for the first event.

## Count on the anchored space

Write \(P=P_{80}\) for the anchored polynomial projection and \(Q=1-P\).
In optical time put \(\nu=\mu_{\rm RT},\,L=2\pi,\,
\rho=e^{-\nu L},\,q_0=e^T\rho^2\). The model uses the exact dilation
generator and the finite quadratic-in-time source \(BP\).
The substitution \(BP\to BP+\theta(N-BP)\), \(0\le\theta\le1\),
is the [full-space homotopy](../../../plan/centre_cone/bondi_dilation_annulus.md#6-full-space-contour-transfer).
Use its compactness, trace and regularity arguments. We give the
numerical conditions needed on just the circle of radius .9.

1. The \(81\)-dimensional binary seed has exactly 78 interior roots.
   Compute the integer characteristic polynomial after clearing its
   common dyadic denominator and apply the strict Schur recursion to
   the polynomial scaled to the disk. For the continuous finite endpoint
   \(F\) before the sign and scalar factor, and the seed \(S\), the
   rebuilt check gives
   \[
     \|-q_0F-S\|_F\,\sup_{|z|=.9}\|(z-S)^{-1}\|<10^{-9}.
   \]
   It uses the ordered product of the 128 unweighted propagators and
   a covering by complex arcs with the power remainder bound. Straight
   interpolation between these matrices cannot cross the circle.
   The model leaves \(PH\) invariant and its high quotient is a
   compression of the homogeneous dilation with norm at most \(q_0<.9\).
   Hence the model's exterior algebraic rank is three.
2. Take \(\lambda=9/200\). The verified inequality
   \(q_0e^{\lambda L}<.9\) gives a nonnegative endpoint energy term.
   For an eigenfunction of the homotopy on the circle let \(p,h\)
   be its weighted low and high parts. Set \(g=\theta(N-B)Pp\),
   \(X=\|h\|_{L^2(H)}\), and \(Y=\|\nu h_x(\cdot,1)\|_2\).
   The high-mode energy bound gives
   \[
   \alpha X^2+Y^2/(2\nu)\le X\|Qg\|,\qquad
   \alpha=\lambda+.055920796.
   \]
   This branch retains the [separate high-energy estimate](../../../plan/centre_cone/bondi_dilation_high_energy.md).
   Its upper bound also works for \(\theta QNQ\), since the bound
   on the source logarithmic norm before adding dilation is positive.
3. Let \(b,d\) be the low and boundary Green gains summed against the
   three spatial source errors. The [signed Green calculation](../../../plan/centre_cone/bondi_dilation_signed_green.md)
   covers every angle. With \(\zeta=.150048597\) the low equation gives
   \[
    \|g\|\le b\|Pg\|+\zeta bX+dY .
   \]
   Completing the square on the high-energy ellipse bounds the last
   two terms by \(c\|Qg\|\) where
   \(c=s+\sqrt{s^2+\nu d^2/(2\alpha)}\), \(s=\zeta b/(2\alpha)\).
   The rounded outward gains already imply
   \(\sqrt{b^2+c^2}<.824\). Thus \(g=h=0\), and invertibility of
   the finite twisted problem gives \(p=0\). The full operator is a
   compact perturbation of the dilation, so this excludes spectrum
   on the circle and preserves the exterior rank.

The angle calculation uses the binary start phase. Cutting the same
period at the true turn interchanges the two bounded segment operators,
including the sign in one factor. Their products have isomorphic
generalized eigenspaces away from zero by intertwining. Thus the count
applies at the turn used by [the forward argument](dominant.md).
The [two exact symmetry directions](../../../plan/centre_cone/bondi_dilation_gauge_defect.md#fixed-time-eigenfunctions)
with multipliers \(1,\rho^{-1}\) and the real line with multiplier
\(\mu>100\) exhaust the three dimensions. The three eigenvalues are
distinct and simple. Removing phase and the generator displacement
leaves precisely one expanding physical direction.

## Transfer to the physical graph

Use \(k=2,\ \beta=.925,\ \alpha_{\rm seq}=.95\) in the
[moving-label construction](../../../plan/centre_cone/explicit_algebra_wave_stable.md).
For the physical return on the core, the perturbation of
\(-q_0 f(\rho x)\) gains a derivative. For any of the three eigenvalues
outside .9, solve for an eigenvector with the resolvent of the dilation,
first on \(C^0\) and then at higher orders. Its Neumann series converges
in each fixed \(C^i\) since \(|z|>q_0\). Conversely, chains at higher
regularity inject into the anchored space, and compactness excludes
additional spectrum there outside .9.

On \(C^1\) and \(C^2\), the pure label derivative contracts by \(\rho\)
and the collar kernel has highest derivative bound
\(\max(\rho^i,q_0\rho^i)+O(d_0)\) for collar width \(d_0\).
The checker verifies strict room below \(\beta\) at \(d_0=0\) in both
norms. The collar may therefore be chosen sufficiently short. After
the phase is reinstated in the moving labels, the fixed curve has
two expanding normals and a neutral tangent. The weighted sequence
equation with rate \(\alpha_{\rm seq}\) solves for the local graph
over its stable and phase variables. The two normal equations solve
for launch radius and physical amplitude, leaving one scalar condition
on the physical profiles. This yields the proposed \(C^1\) graph on
\(C^2\) section data and exponential convergence for orbits staying
near the reference.

[The continuum proof](operator_transfer.md) gives the trace argument
and the count, and establishes launch transversality, compatibility
at the two regularities and the converse from physical returns.
It works with the actual corrected trial direction on the core and
controls the zero-core collar error by a separate contraction.
These analytic steps require mathematical review. The local retention
theorem alone makes no assertion about global outcomes.
