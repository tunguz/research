# PC-3461 · Biaxial vacuum horizons with a spherical universal cover

**Proposed solution, updated 15 December 2026**

The [current paper](output/pdf/PC-3461-biaxial-horizons.pdf) gives both theorems. Its order-zero comparison at matched spins has both signs in a neighborhood of the first homogeneous resonance. The [one-end derivative criterion](research/detached/README.md) is now proved [at order zero](ORDER_ZERO_CONNECTIVITY.md) for all positive angular levels by a computer-assisted argument. [Parts of the variation proof](lean/ZERO_CONE.md) are verified in Lean.

**There are additional regular near-horizon geometries for every \(\Lambda<0\).** The example in [BRANCH.md](BRANCH.md) is the first of infinitely many bifurcations. For \(\Lambda>0\) the warp factor is necessarily affine, and the nonstatic solutions are Kerr–de Sitter throats and their compatible quotients.

**Lean verification.** [The formal proof](lean/README.md) establishes the existence of non-affine data at \(\Lambda=-1\), including the smooth fixed point and both regular axes. [The proof in mathematical notation](EXISTENCE.md) follows the estimates used in Lean. Lean also verifies [the positive-Λ orbit classification](POSITIVE.md) and [the negative-Λ boundary problem and parameter uniqueness](NEGATIVE.md). The [quotient verification](LENS_SPACES.md) includes the period lattices, angular isometries and curvature calculation. [Further Lean theorems](ADS_VERIFICATION.md) cover analytic shooting at a general singular axis and the reduction of a spacetime isometry on regular AdS charts to a horizon-pair isometry. The [global negative-Λ proof in Lean](GLOBAL_VERIFICATION.md) derives the orbit interval, constructs smooth Einstein metrics on all compatible lens spaces and gives bijections on isometry classes. For positive Λ, [the intrinsic reduction in Lean](lean/POSITIVE_GLOBAL.md) gives the static alternative or a normalized rotating profile with its lens model and a regular-chart metric comparison. The [branch topology](BRANCH_TOPOLOGY.md), smooth extension of the positive-Λ comparison across axes and the full spacetime isometry argument still use written proofs.

**Shortest route to the counterexample.** The [five-page proof](output/pdf/PC-3461-counterexample.pdf) and [editable TeX source](output/pdf/PC-3461-counterexample.tex) give an explicit contraction. In units \(\Lambda=-1,\ c=1\), prescribe \(G'''(0)/G(0)=10^{-4}\) and \(G'(0)=0\). The iteration in [COUNTEREXAMPLE.md](COUNTEREXAMPLE.md) converges to an exact solution with
\[
 G'''(x)>10^{-5}\quad(-1\le x\le1),\qquad 0.32<P(x)<0.35,\qquad K>0.02 .
\]
This example uses the original note's normalization at the center. The general bifurcation theorem uses the left endpoint so it can also handle modes vanishing at the center.

The results below concern the [question in the local catalog](sources/PC-003461.json). They give an explicit classification for the positive sign, a local classification around *every* affine solution for the negative sign, and a global **implicit** description for the negative sign by a scalar matching equation in three real parameters. The global zero sets have not been enumerated. In particular there is no assertion that every non-affine solution continues to an affine one. No asymptotically AdS exterior is constructed.

**Fixed first-axis data.** Take the normalized negative sign, put the left axis at \(x=0\) with \(Q_x(0)=1\), and prescribe \(G(0)=7/20,\ P(0)=91/200\). There is a non-Kerr geometry of **every** order with these same values. For each order the possible angular constants form a nonempty finite set. Its greatest member increases strictly with order and tends to \(0.04347525\). For sufficiently high orders there is only one member. The [proof](FIXED_AXIS.md) includes a two-dimensional range of data, [interval certificates](SHOT_EXAMPLES.md) and a [Lean proof of the order selection](lean/FixedAxis.lean) conditional on the open alternatives.

**Isometries and extensions.** The [positive-sign audit](POSITIVE_AUDIT.md) converts weights in the original Kerr rotation planes to ordered axis labels and gives the isometry groups including the flat-base case. The [negative-sign audit](SPACETIME_AUDIT.md) proves continuation of local isometries on the simply connected complete spacetime and gives the exact obstruction to descending through each lens lattice. The original classification of compact-section data requires no choice of analytic completion.

See [the negative-Λ status report](NEGATIVE_PROGRESS.md) for the geometric Lean verification, exact counts of components attached to Kerr and the remaining enumeration questions.

## Results at a glance

| Question | Result | Proof |
|---|---|---|
| Must \(\Gamma\) be affine? | Yes for positive \(\Lambda\). No for negative \(\Lambda\), even on \(S^3\). | Below and [explicit construction](COUNTEREXAMPLE.md) |
| Does the example meet the official Lean hypotheses? | Yes. Lean verifies the hypotheses and proves the negation of the universal affine claim. | [Check against the exact definitions](FORMAL_SCOPE.md) |
| Where do the extra solutions first occur? | Countably many curves on the affine AdS family. At each such point there is one additional local sheet, with a prescribed number of zeros of \(\Gamma'''\). | [Spectrum and nonlinear existence](BIFURCATION.md) |
| Could they be Kerr in different coordinates? | No, even allowing local five-dimensional isometries that move the horizon. | [Geometry and isometries](GEOMETRY.md) |
| How are the angular periods fixed? | Two primitive collapsing circles determine the covering lattice. Finite enlargements give the lens spaces, with the identifications described below. | [Lens-space quotients and isometries](LENS_SPACES.md) |
| What about large deformations? | A choice of first axis gives three real invariants. An analytic matching condition in these invariants is necessary and sufficient for a regular second axis. | [Global AdS parameter test](MATCHING.md) |
| What if both first-axis values are fixed? | Finitely many constants per order. On an open region the eventual count is positive and odd. Near the upper homogeneous data it is one. | [Fixed axis values](FIXED_AXIS.md) |
| How many solutions occur at fixed \(K\)? | Infinitely many for each \(0<K<32/729\). Fixing also the zero count gives a finite graph after adjoining the corresponding affine limits. | [Compactness and global paths](COMPACTNESS.md) |
| What happens across all orders? | At fixed admissible \(K\) the component containing Kerr is the unique noncompact component. It has one end and countably infinite cycle rank. | [Fixed-\(K\) graph](BRANCH_TOPOLOGY.md#all-orders-together-at-fixed-k) |
| How far do the branches continue? | At fixed slope constraint, either sign of amplitude reaches every smaller positive \(K\). At fixed zero count the smaller axis value of \(G\) tends to zero as \(K\to0\). | [Continuation and degeneration](CONTINUATION.md) |

## The equations and conventions

Write \(G=\Gamma\), use a volume coordinate \(x\) on the orbit interval, and write \(c=-A_0\) for the signed base constant. In the notation of the original note \(c=C^2\) in the AdS case. The reduction is the one in [Lucietti, equations (4)–(9)](https://arxiv.org/html/1808.02727). The [geometry note](GEOMETRY.md) gives the sign conventions and checks why the reduction applies.

\[
 (Q^3 G'''/G)'=10\Lambda Q^2G'',\qquad Q''=-2c-6\Lambda G. \tag{1}
\]

Here \(G>0\) up to both ends and \(Q>0\) inside, with simple zeros at the ends. Scale \(x\) affinely to \([-1,1]\), rescaling \(Q\) by the square of the coordinate scale. Define
\[
 P=G(QG'/G)'+2G(c+\Lambda G),\quad
 K=GP^2(QP'/P)'+2\Lambda G^2P^2+P^3 .
\]
The equations imply \(K\) is constant. For \(K>0,\ P>0\) take \(\omega'=\sqrt K/(GP^2)\), \(\omega(0)=0\), \(\eta=d\phi^1+\omega\,d\phi^2\). The data and Einstein metric are
\[
\begin{aligned}
 \gamma&=\frac GQ dx^2+P\eta^2+\frac{Q}{GP}(d\phi^2)^2,
 &h&=-d\log G+\frac PG\eta,\\
 g_5&=G(2\,dv\,dr-cr^2dv^2)+\frac GQdx^2+
 P(\eta+r\,dv)^2+\frac{Q}{GP}(d\phi^2)^2 .
\end{aligned} \tag{2}
\]
The horizon is \(r=0\). The coordinates \(\phi^i\) need not generate the period lattice. There is a separate single-rotation case \(K=0\) for positive \(\Lambda\).

### Positive cosmological constant

[The complete positive-sign argument](POSITIVE.md) gives the direct reduction from the original equations, the [Lean proof](lean/PositiveClassification.lean), the match to the Kerr–de Sitter metric and the [quotient rules](POSITIVE_ISOMETRIES.md).

Multiply the first equation of (1) by \(G''\) and integrate. Smoothness kills the endpoint term, giving
\[
 \int_{-1}^1 \frac{Q^3}{G}(G''')^2\,dx
 +10\Lambda\int_{-1}^1 Q^2(G'')^2\,dx=0 .
\]
Both terms are nonnegative for \(\Lambda>0\), hence \(G''=0\). This proof works for **either sign of \(c\)** and for \(c=0\).

For either sign of \(\Lambda\), the affine list is
\[
 G=m+ax,\quad Q=(1-x^2)(c+3\Lambda m+\Lambda a x),\quad m>|a|.
\]
For \(\Lambda>0\) require \(c+\Lambda m\ge\Lambda |a|\), omitting equality when \(a=0\) (static). For \(\Lambda<0\) require \(c>|\Lambda|(3m+|a|)\). Divide out common positive scaling of \((m,a,c)\) and the endpoint reversal \(a\mapsto-a\), with the accompanying action on quotient labels. [The explicit Kerr parameter map](GEOMETRY.md) includes the single-rotation boundary.

### Negative cosmological constant

Use units \(\Lambda=-1\). To return to \(\Lambda=-\lambda<0\), multiply both metrics in (2) by \(1/\lambda\), keeping \(h\) fixed and using the corresponding Gaussian null radius. Integration of \(Q''\) gives \(c>3\,\mathrm{mean}(G)>0\). The scaling freedom of \(G\) lets us take \(c=1\).

For each \(n=0,1,\ldots\), put \(d_n=n(n+7)\). The homogeneous solutions at
\[
 m_n=\frac{d_n+6}{3d_n+28},\qquad
 G=m_n,\quad Q=(1-3m_n)(1-x^2)
\]
admit smooth non-affine perturbations. Normalize the amplitude by \(\epsilon=(G'''/G)(-1)\), set \(G'(0)=0\), and write \(p_n\) for the Jacobi polynomial of parameters \((3,3)\) normalized by \(p_n(-1)=1\). Then
\[
 G'''=\epsilon m_n p_n(x)+O(\epsilon^2)
\]
in every fixed finite derivative norm. The first three values of \(m_n\) are \(3/14,\ 7/26,\ 12/41\). Each nonzero small perturbation has exactly \(n\) simple interior zeros of \(G'''\). This number is invariant under reversal and changes of volume scale.

For the first branch the formulas simplify to
\[
 G=\frac{3}{14}+\frac{\epsilon x^3}{28}+O(\epsilon^2),\qquad
 Q=\frac5{14}(1-x^2)+\frac{3\epsilon}{280}(x^5-x)+O(\epsilon^2).
\]
In particular \(G'''\) has a strict sign throughout the closed interval for sufficiently small nonzero \(\epsilon\). The proof uses an implicit function theorem for exact solutions. The expansion only describes their tangents.

A short intrinsic check uses \(\Psi=|\star_\gamma(h\wedge dh)|^{-1/3}=G/K^{1/6}\). For any invariant \(\psi(x)\),
\[
 d|\nabla\psi|^2-(\Delta_\gamma\psi)d\psi
       =(Q/G)\psi'\psi''\,dx .
\]
This vanishes for \(\Psi\) on a twisting Kerr throat. Vanishing on an open interval here would force \(G'\) constant there, hence \(G\) affine everywhere by uniqueness in the interior. The full spacetime argument in [GEOMETRY.md](GEOMETRY.md) explains why moving the horizon does not evade this comparison.

### Global AdS parameter space

[The verification for negative Λ](NEGATIVE.md) explains the normalization, smooth uniqueness at an axis and the correspondence with the original equations. For any accepted triple the warp is affine exactly when \(K=4gp(1-g)(p-g)\). Lean proves [the criterion and existence of triples violating it](lean/NegativeClassification.lean).

Choose which axis comes first. For each \(0<K<32/729\), take \(0<g<1,\ p>0\) as the values of \(G,P\) at that axis. Apply the guards in [the uniform shooting test](UNIFORM_SHOT.md). With \(d_0=K/(2gp)-2(1-g)(p-g)\), retain exactly the triples satisfying \(d_0\sin(\pi I)=0\). A single pair of sections at \(Q_x/\sqrt Q=\pm32\) works for all orders. The lifted phase \(I=n+1\) selects order \(n\), including its affine resonances. The [earlier scalar test (6)](MATCHING.md) is equivalent for acceptance. This determines the entire normalized profile uniquely. A reversal of the profile exchanges the two axes. For the sphere this is the only remaining identification. For a lens quotient with weights \((1,q)\) modulo \(\ell\), reversal also sends \(q\) to \(q^{-1}\bmod\ell\).

For a non-affine profile put \(n=\#\{G'''=0\}\) in the interior. At fixed \(K,n\) there are only finitely many connected components before taking the reflection quotient. Write
\[
 K_n=8m_n^3(1-m_n)^2(1-2m_n).
\]
For \(K<K_n\), two oriented affine resonances are joined by paths of non-affine solutions, one on each side of the affine locus. Since \(K_n\uparrow32/729\), every allowed \(K\) admits every sufficiently high zero count. For every odd \(n\), at fixed \(K\) just above \(K_n\) there is a cycle containing at least two inequivalent even solutions. The order-\(n\) upper threshold \(M_n\) satisfies
\[
  \lim_{n\to\infty} n^4(1-M_n/(32/729))=125/3.
\]
The [compactness and path argument](COMPACTNESS.md) and [branch topology proof](BRANCH_TOPOLOGY.md) also give finite fibers under any one of four first-axis measurements at fixed \(K,n\). [For variable \(K\)](BRANCH_TOPOLOGY.md#components-when-k-varies), one ordered non-affine component per order and sign has Kerr in its closure. At [order zero](ORDER_ZERO_CONNECTIVITY.md) one open arc of each sign exhausts the non-affine fiber for every \(0<K<K_0\). The [order-zero slope table](research/detached/zero_strip.md) is complete at every \(K\) for \(7/25\le k_R/k_L\le25/7\). At [order one](research/detached/positive_orders/README.md) one open arc of each sign exhausts \(0<K<K_1\), by the [two-ended positive proof](research/detached/positive_orders/sections.md) and the [negative-sign theorem](research/detached/positive_orders/negative.md). At [order two](research/detached/order_two/README.md) the same two-arc count holds on \(0<K<K_2\) and both signed loci are path connected. At [order three](research/detached/order_three/README.md) each signed locus is path connected, with one open arc on each level \(0<K<K_3\) by the [final comparison](research/detached/order_three/next43.md). At odd orders \(1,3,5,7,9\) every [reflection-fixed profile](research/detached/positive_orders/symmetric.md) can reach Kerr. The [all-angle theorem](FULL_PROJECTION.md) excludes other components for sufficiently high orders. Its numerical cutoff, possible detached components at remaining orders starting at four and the remaining transition levels are open. The standalone counterexample is independent of them.

## What was checked

The original package is unchanged. [BIFURCATION.md](BIFURCATION.md) treats the apparent singularities in the uniform norm, supplies the linear inverse argument including higher modes, and restores the integration constant. [GEOMETRY.md](GEOMETRY.md) checks both axes in one lattice and the boost argument, including cases outside the neighborhood of the first homogeneous seed.

Run these commands from this directory with SymPy 1.14.0 installed.

~~~sh
python3 -B replay.py
python3 -B check_bounds.py
python3 -B check_statement.py
python3 -B check_modes.py
python3 -B check_geometry.py
python3 -B check_flow.py
~~~

The fixed-axis, endpoint and isometry checks also use python-flint 0.6 for the interval enclosures in the last command.

~~~sh
python3 -B uniform_shot.py
python3 -B axis_transfer.py
python3 -B check_positive_audit.py
python3 -B spacetime_audit.py
python3 -B shot_examples.py
~~~

For the [conditional shooting theorems](LEAN_PROJECTION.md#12-shooting-and-fixed-axis-values), run `python3 -B lean/verify_projection.py` with the pinned toolchain and Mathlib. This replay is independent of the registered benchmark.

The [geometric classification](GLOBAL_VERIFICATION.md) can be reproduced with `python3 -B lean/verify_global.py` in the authorized environment.

The [additional negative-sign checks](NEGATIVE.md#5-verification-boundary) can be reproduced with `python3 -B verify_negative_symbolic.py` and, with the pinned challenge installed, `python3 -B lean/verify_negative.py`.

The original runner checks 11 hashes and compares the horizon and spacetime tensor computations with both receipts. The additional scripts check exact identities used in these notes. No finite collection of polynomial tests proves the analytic existence theorem.

The [formal comparison](FORMAL_SCOPE.md) checks the [registered task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461) against the original catalog. The [existence theorem](lean/Existence.lean.inc) proves \(\Gamma'''(0)=10^{-4}\Gamma(0)>0\) for the constructed data. Lean and Nanoda both accepted the [exported proof](lean/results/export.txt). The V1 verifier only scores a proof of universal affineness. No official verdict or submission is claimed.
