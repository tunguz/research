# Lean verification of the Kerr growing-mode calculation

**Status on 15 December 2026.** [`PC3461.Evans.kerr_mode_instability`](EvansKerrInstability.lean) proves the existence of a non-gauge growing mode of extremal equal-spin Kerr–AdS₅ at $r_+^2=7/5$ with AdS radius one. The theorem takes no hypotheses. A single perturbation solves the linearized vacuum equations in the exterior, is smooth at both axes and up to the future horizon from outside, and preserves the round conformal boundary metric. The proof uses explicit coordinate charts. The [written argument](../research/exterior/kerr_evans/README.md) and the [original near-horizon counterexample](README.md) are separate.

The [five-page note](../output/pdf/PC-3461-Kerr-instability.pdf) and [literature review](../research/exterior/kerr_evans/literature.md) distinguish this mode from previously known instability results. The [separate angular proof](KerrThroatBF.lean) starts from five scalar equations at the same size. It reduces the nonpositive real spectrum of this block to a cubic and isolates its only negative root strictly above $-1/4$. Run `python3 -B lean/verify_kerr_throat.py` from the project root to reproduce the [kernel transcript](results/kerr-throat.txt). Identification of these equations with the published angular operator is a written step. The exterior theorem does not depend on this comparison.

## What to read first

| Question | Lean entry point | Scope |
|---|---|---|
| Which equation is checked? | [`chartEinstein`](EvansChartEinstein.lean) | Ordinary derivatives of functions of five real coordinates, inverse metric, Christoffel symbols and $\operatorname{Ric}+4g$. |
| Is the reduction equivalent? | [`einstein_iff`](EvansEinsteinEquivalence.lean) and [`chart_einstein_iff`](EvansFiveCoordinates.lean) | For arbitrary $C^2$ radial amplitudes, all 25 equations hold exactly when the ten evolution equations and five constraints hold. |
| Does the certified crossing give a mode? | [`physical_matching` and `verified_field`](EvansGrowingField.lean) | All 20 matching rows, a nonzero amplitude at each end, a smooth joined field and the precise gauge exclusion. |
| Does that mode solve the coordinate equations? | [`verified_einstein` and `GrowingField.grows`](EvansEinsteinVerified.lean) | Existence without hypotheses, with a spatial component whose absolute value tends to infinity at fixed spatial coordinates. |
| Does one gauge work at both ends? | [`cutoff_solves`](EvansGaugeEquation.lean) and [`ExteriorMode`](EvansExteriorVerified.lean) | All 25 equations during the change of gauge, both polar disks, the ingoing horizon and the conformal boundary. |
| Could a general periodic vector generate it? | [`exterior_no_real`](EvansRealLie.lean) | Exclusion of all $C^1$ coordinate generators with the physical periods on any full angular collar of the horizon. |
| What is the final statement? | [`kerr_mode_instability`](EvansKerrInstability.lean) | Existence, the rate interval, the reciprocal bound, both endpoint conditions, biaxial growth and the gauge exclusion for the same field. |

The final theorem gives at least one rate satisfying

$$
0.00282020163615369383 < \sigma < 0.00282020163615369385,
\qquad 354.584 < 1/\sigma < 354.585 .
$$

The time factor is $e^{\sigma T}$ in the nonrotating clock. The proof gives no count of other roots or multiplicities. It concerns linear perturbations of Kerr, with no inference about nonlinear evolution or the stability of non-Kerr exteriors.

## What the kernel checks

### 1. A robust determinant certificate

[EvansData](EvansData.lean) contains integer centers $Z_-,Z_+$ for two $15\times15$ matrices. In box $Z$ each real entry satisfies $|10^{40}H_{ij}-Z_{ij}|\le 2$. The centers, preconditioners and intermediate products can all be treated as untrusted inputs.

[EvansProduct](EvansProduct.lean) checks the common integer preconditioners and exact matrix products by kernel reduction. [EvansSigns](EvansSigns.lean) bounds the effect of all entry perturbations, changes one row sign at the upper rate and connects the resulting strictly diagonally dominant matrices to the identity. The theorem `opposite` proves

$$
H_-\in\mathrm{box}(Z_-),\ H_+\in\mathrm{box}(Z_+)
\quad\Longrightarrow\quad \det H_-\,\det H_+<0 .
$$

This holds for every pair in the boxes, regardless of how the centers were found. The raw determinants' individual signs are unnecessary. The intermediate value theorem and `crossing` give a nonzero kernel vector for a continuous family with those endpoint enclosures.

[EvansJunction](EvansJunction.lean), [EvansConstraints](EvansConstraints.lean) and [EvansGaugeBoxes](EvansGaugeBoxes.lean) verify all **150 retained gauge entries** at the two rates, the gauge, constraint and transverse-traceless pivots, and constraint annihilation of the gauge columns. The other **300 retained entries** come from propagation. The constraint pivot recovers the five omitted derivative rows. [EvansBianchi](EvansBianchi.lean) propagates the constraints under differential conservation laws and end decay. [EvansDecay](EvansDecay.lean) rules out a decaying gauge vector under the triangular transport identities.

### 2. Both singular ends

The normalized coordinate $t$ runs from the singular end to $1$. It means $y/(8\cdot10^{-6})$ at the horizon and $16z$ at infinity. It differs from the compact coordinate $y/x$ used in the gauge argument.

[EvansHorizon](EvansHorizon.lean), [EvansHorizonJet](EvansHorizonJet.lean) and [EvansHorizonSeries](EvansHorizonSeries.lean) prove the projector identities, five free leading coefficients, low-order cancellations and uniqueness of the formal series for every higher tail. [EvansJunctionRational](EvansJunctionRational.lean) gives a local convergent normalizable solution for rational tails at infinity. The horizon formal series is never assumed to converge.

[EvansVolterra](EvansVolterra.lean) constructs a bounded continuous fixed point for the remainder divided by $t^d$. [EvansVolterraODE](EvansVolterraODE.lean) and [EvansInfinityDeriv](EvansInfinityDeriv.lean) differentiate the integral formulas. [EvansCollars](EvansCollars.lean) proves that the actual solution tends to the prescribed leading value, satisfies the ODE for $0<t<1$, and is continuous up to the exact value used at $t=1$. The general collar theorem requires an exact residual identity with a factor $t^{d+1}$. [EvansConstruct](EvansConstruct.lean), [EvansInner](EvansInner.lean) and [EvansArbOuter](EvansArbOuter.lean) now prove it for the actual trial families used in [EvansKerr](EvansKerr.lean).

At the inner end, [EvansArbMoment](EvansArbMoment.lean) identifies the first scaled coefficient with the conjugated subleading horizon operator. This enables the projection identity used in the two-coefficient correction at each order. The final stationary component is chosen to kill the projection of the remaining constant term. At infinity the trial starts with the scaled transverse-traceless lift. The degrees are at most 130 and 116 respectively. The constructions produce continuous coefficients for the residual polynomial at every frequency. They are existence proofs in Lean, so a numerical evaluator must still justify the correspondence to its own arrays.

The horizon bound needs the same diagonal scaling as the interval calculation. The weights on each of the two ten-component blocks are $(1,2,1/2,1/2,4,1,1,1/4,1/4,1/4)$. [EvansScaledFlow](EvansScaledFlow.lean) proves the conjugated flow laws. [EvansScaleBound](EvansScaleBound.lean) proves $K\le37/5$ in these coordinates. The unscaled estimate would not justify degree 130. At infinity [EvansInfinityFlow](EvansInfinityFlow.lean) proves the stronger bound $K\le1$ by writing the top block as a convex combination of $q$ and $-p/2$.

| End | Degree $d$ | Lean flow bound | Proved $\eta$ upper bound | Required $\rho$ upper bound at each rate | Allowed error at $t=1$ |
|---|---:|---:|---:|---:|---:|
| Horizon | 130 | $37/5$ | $68\cdot10^{-6}$ | $7.4\cdot10^{-54}$ | $1.1\cdot10^{-49}$ |
| Infinity | 116 | $1$ | $10.3$ | $5.8\cdot10^{-54}$ | $1.7\cdot10^{-55}$ |

Here $\eta$ sums the norms of the scaled coefficient errors. [EvansArbRows](EvansArbRows.lean) proves integer majorants for 680 rows by kernel reduction. [EvansArb](EvansArb.lean) then bounds $\eta$ for every real frequency in the bracket. [EvansArbFamily](EvansArbFamily.lean) proves positivity of the normalized denominator and continuity. In particular the contraction ratios are at most $1/2$.

For the earlier transfer proof, $\rho$ is a sum of vector norms of residual coefficients for one column. Lean proves the last column from the corresponding $\rho$ bound. The [separate 640-bit calculation](results/evans-trials.txt) evaluates the polynomial updates directly from the Lean tables. The largest of its ten horizon bounds is below $3.855\cdot10^{-54}$ and the largest of its ten infinity bounds is below $2.676\cdot10^{-54}$. All 400 starting entries fit the [448-bit starting boxes](results/evans-boxes.txt) used for propagation, even after adding the full uniform error caps from the table instead of the smaller individual error estimates. A [separate propagation check](../research/exterior/kerr_evans/lean_boxes.py) finds all 450 final entries inside their original integer boxes. These comparisons are outside the kernel.

### 3. Smoothness of the ingoing radial solution

The important point is that the higher-order estimates apply to the **same** corrected solution as the degree-130 handoff. [EvansWeighted](EvansWeighted.lean) cancels the constant singular generator by transporting the error to a fixed target radius $t$. Given an error bound $L r^d$ on $0<r\le t$, the estimate for a residual of order $d+2$ improves $L$ to $(L+20000\rho t)/2$. Iteration gains one power of $r$ for every $d\ge130$.

[EvansRecenter](EvansRecenter.lean) and [EvansAsymptotic](EvansAsymptotic.lean) construct the next two correction coefficients and factor the new polynomial residual. [EvansSmooth](EvansSmooth.lean) allows a cost of two powers for each differentiation. Taking as many correction steps as needed gives every finite order of differentiability on $[0,1)$. [EvansArbRegular](EvansArbRegular.lean) applies the proof to the Volterra solution, retaining the same terminal value. This gives smoothness of the normalized 20-component radial state. Section 8 below uses its exact differential equation to reconstruct a smooth ingoing metric perturbation.

### 4. Continuity and propagation

[EvansScaleContinuity](EvansScaleContinuity.lean) controls the scaled flow in the supremum norm over all forward propagation times as the positive rate varies. [EvansVolterraContinuity](EvansVolterraContinuity.lean) and `Family.terminal_cont` deduce frequency continuity from that control and continuity of the trial data. [EvansHandoff](EvansHandoff.lean) assembles five end values into a $20\times5$ starting matrix.

[EvansLinearFlow](EvansLinearFlow.lean) solves one operator equation over the compact interval of rates. [EvansGridEquation](EvansGridEquation.lean) and [EvansShort](EvansShort.lean) connect the singular solutions to the same radial system. [EvansJoin](EvansJoin.lean) checks the derivative at the join, constructs each family, and proves `radial_bounds` and `radial_crossing`.

The direct error proof uses 19 intervals on each horizon trajectory and seven on each infinity trajectory, at both endpoint rates. [evans_witness.py](evans_witness.py) turns the [integer data](evans_data) into 60 Lean modules. [EvansPacking](EvansPacking.lean) and [EvansPacket](EvansPacket.lean) check integer polynomial residuals with independent bounds against carries. [EvansGridLaunch](EvansGridLaunch.lean) handles the first two singular coefficients. [EvansBarrier](EvansBarrier.lean) proves the comparison inequalities for the actual systems. [EvansWalk](EvansWalk.lean) bounds the absolute terminal error by $2\cdot 10^{-43}$ per scaled component. [EvansFinish](EvansFinish.lean) removes the scalings. [EvansMeasurements](EvansMeasurements.lean) proves both matrix boxes for the actual families. The former trial residual caps and regular transfer trees are unnecessary for this proof.

### 5. Full Einstein equation identification

[EvansKerrChart](EvansKerrChart.lean) starts with the equal-spin metric in nonrotating Hopf coordinates. It checks the double root of the radial function, the horizon rotation $\Omega_H=\sqrt{19/14}$ and the Jacobian of $T=\tau/\Omega_H$, $\Psi=\psi+\tau$, $R=\sqrt{y+7/5}$. The resulting metric agrees entry by entry with [`met`](EvansChart.lean). The domain is $y>0$, $-1<\mu<1$, with both phase directions and time unrestricted.

For each $i,j$, [`solvesEinstein`](EvansFiveCoordinates.lean) requires both $F_{ij}(0)=0$ and $F'_{ij}(0)=0$ for

$$
 F_{ij}(\varepsilon) =
 \operatorname{Ric}_{ij}(g+\varepsilon h)+4(g+\varepsilon h)_{ij}.
$$

The operator differentiates along $x+z e_k$ in all five directions. [EvansMetricPencil](EvansMetricPencil.lean) proves local invertibility in $\varepsilon$ at each point and differentiates the inverse. [EvansConnection](EvansConnection.lean), [EvansConnectionDeriv](EvansConnectionDeriv.lean) and [EvansCoordinate](EvansCoordinate.lean) equate the computational curvature formula with the Christoffel formula, including the coordinate derivatives of the connection. [EvansChartEinstein](EvansChartEinstein.lean) checks that the coordinate translations used in the reduced calculation give these ordinary derivatives.

**Sufficiency.** Write $J=(Q,yQ')$ and $C=H(y,\lambda)J$ for the five constraint residuals. The kernel checks 25 background entries and $25\times20$ linear coefficients in [EvansRicci](EvansRicci.lean), [EvansContractionBase](EvansContractionBase.lean) and EvansContraction0 through EvansContraction19. These are exact symbolic identities in radius, latitude and frequency. [`full_residual`](EvansFieldEquation.lean) shows that once the radial evolution holds, each linearized component is an explicit linear combination of $C$, times $e^{\lambda\tau}$. This includes all mixed and normal components. [`coefficient_identity`](EvansVerified.lean) checks the scaled coefficients from both ends against the common [physical table](EvansPhysicalData.lean). [EvansUnscale](EvansUnscale.lean) differentiates the change of variables for the constructed solutions.

**Necessity.** Start with any ten $C^2$ radial functions. [EvansOffShellLift](EvansOffShellLift.lean) forms their actual first and second derivatives. Let $E$ be the ten differences between the actual and predicted radial accelerations. [EvansPrincipalSymbol](EvansPrincipalSymbol.lean) and [EvansDefectEquation](EvansDefectEquation.lean) compute the extra contribution of $E$ to the full Ricci variation before imposing any equation. [`recover_all`](EvansRecoverAll.lean) proves that zero residuals at $\mu=1/2$ force $E=C=0$ at that radius. This use of a single latitude is sufficient for necessity. Sufficiency holds at every latitude in the chart. The [reduction theorem](EvansEinsteinEquivalence.lean) allows every positive $\lambda$. The five-coordinate version specializes to $\lambda=\sigma/\Omega_H$ in the certified rate interval.

### 6. Constraints, gauge and the junction

[EvansCodazziPropagation](EvansCodazziPropagation.lean) proves conservation of four weighted mixed residuals, followed by the normal residual. [EvansUnscaleLimit](EvansUnscaleLimit.lean) gives their decay and [EvansCodazziExact](EvansCodazziExact.lean) proves that the five constraints vanish for both actual endpoint families. [EvansTransverse](EvansTransverse.lean) proves that neither end plane intersects the gauge plane nontrivially, by transporting a putative displacement and applying endpoint decay and seed injectivity. Together these results upgrade the [retained crossing](EvansVerified.lean) to

$$
 X a + Y b + G g=0
$$

in all 20 rows with $a,b\ne0$. Here $X,Y$ are endpoint planes propagated to $y=1$ and $G$ gives residual gauge data there. The proof no longer needs the `ExteriorEnds` premise of the earlier conditional theorem.

[EvansJoined](EvansJoined.lean) proves the radial equation and smoothness through $y=1$. [EvansJoinedSmooth](EvansJoinedSmooth.lean) proves joint smoothness of the metric components. The field equals the inner representative for $y\le1$. For $y\ge1$ it equals the negative outer solution minus the [coordinate Lie derivative](EvansLieChart.lean) along a specified displacement. [EvansJoinedEquation](EvansJoinedEquation.lean) proves the equation everywhere on the open chart, including the junction.

[`joinedField_no_vector`](EvansJoinedField.lean) uses the actual spatial components on every inner collar. It excludes every generator in [`Geometry.Vector`](EvansGeometrySmooth.lean), which permits general time and phase dependence and requires the stated coordinate regularity and vanishing radial Lie entries. The argument uses [angular averaging](EvansGeometryMean.lean), [radial transport](EvansGeometryChart.lean) and [recovery of spatial amplitudes](EvansGeometryGauge.lean). It requires no bound on the generator at the future horizon.

### 7. One smooth representative on the exterior

Let $X$ be the displacement in the junction argument and let $\chi(y)$ be a smooth transition from zero for $y\le1$ to one for $y\ge2$. The [cutoff field](EvansCutoffData.lean) is

$$
 h=h_{\rm joined}+\mathcal L_{\chi X}g .
$$

[EvansCutoff](EvansCutoff.lean) identifies it with the inner solution for $y\le1$ and the signed normalizable outer solution for $y\ge2$. The derivative of $\chi$ introduces radial components. [EvansCutoffLie](EvansCutoffLie.lean) retains these terms. [EvansCutoffPolarMatrix](EvansCutoffPolarMatrix.lean) gives smooth symmetric matrix extensions in both polar disks, including the transition region. The [polar velocity identities](EvansPolarChange.lean) give the Jacobian on the overlap.

The earlier radial-gauge reduction does not directly cover the transition. [EvansGaugeSymbol](EvansGaugeSymbol.lean) expands the extra curvature contribution in five displacement functions and their first three radial derivatives. The 20 modules from [EvansGaugeCheck0](EvansGaugeCheck0.lean) through [EvansGaugeCheck19](EvansGaugeCheck19.lean) check all $20\times25$ coefficients. [EvansGaugeDerivatives](EvansGaugeDerivatives.lean), [EvansCoupledPath](EvansCoupledPath.lean) and [EvansCovariance](EvansCovariance.lean) identify the calculation with actual derivatives of the metric, inverse, connection and curvature. [`cutoff_solves`](EvansGaugeEquation.lean) proves all 25 equations for $h$ without assuming a gauge invariance principle.

### 8. Future horizon

[EvansIngoingChart](EvansIngoingChart.lean) differentiates the coordinate change $v=\tau+\mathrm{time}(y)$, $\Psi_{\rm in}=\psi-\mathrm{angle}(y)$. [EvansIngoingTime](EvansIngoingTime.lean) separates the pole and logarithm in $\mathrm{time}(y)=-c/y+b\log y+\mathrm{regularTime}(y)$. [EvansIngoingOrientation](EvansIngoingOrientation.lean) checks the tortoise and angular derivatives, the future direction of the incoming null ray and $T\to+\infty$ at fixed $v$ as $y\downarrow0$. The [background](EvansIngoingMetric.lean) is smooth and nondegenerate across $y=0$ in the advanced chart. [EvansIngoingCaps](EvansIngoingCaps.lean) treats the axes.

To cancel the singular coframe factors, [EvansFutureSplit](EvansFutureSplit.lean) uses the singular equation and the complementary inverse to write the normalized state as $P X+y S$ with smooth $S$. The first correction in the time-time entry has another factor of $y$. Thus [`radial_regular`](EvansFutureRadial.lean) factors the ten radial amplitudes into their common envelope, powers $y^{2},y,y,y,1,1,1,1,1,1$ and smooth functions. This is an identity for the certified solution.

[EvansIngoingMode](EvansIngoingMode.lean) cancels the envelope under the advanced time shift. [EvansIngoingPolar](EvansIngoingPolar.lean) checks smoothness at both corners where an axis meets the horizon. [EvansIngoingSeed](EvansIngoingSeed.lean) gives a nonzero spatial component at $\mu=1/2$ for every advanced time and phase. Smoothness of the perturbation is one-sided on $0\le y<8\cdot10^{-6}$. No solution behind the horizon is claimed.

### 9. Fixed conformal metric and a growing response

[EvansReflectEuler](EvansReflectEuler.lean) and [EvansReflectState](EvansReflectState.lean) bootstrap the regular singular outer solution to all derivative orders. With $\rho=1/R$ and $J$ the Jacobian from the compactified coordinates to the physical chart, [EvansReflectChart](EvansReflectChart.lean) gives the identity

$$
 \rho^2 J^\mathsf{T}(g+\varepsilon h)J =
 \bar g+\varepsilon\rho^4 C,\qquad 0<\rho<1/2.
$$

[EvansReflect](EvansReflect.lean) proves a smooth even extension to $|\rho|<1/2$, with $C$ smooth and nonzero somewhere at zero. The tangential metric at zero is independent of $\varepsilon$. [EvansBoundaryLimit](EvansBoundaryLimit.lean) identifies the round cylinder in the nonrotating frame, and [EvansReflectPolar](EvansReflectPolar.lean) treats both axes. Here reflecting means fixed conformal Dirichlet data. No separate calculation of symplectic or energy flux is used.

[EvansResponseGrowth](EvansResponseGrowth.lean) proves that a component of $C$ at the boundary grows without bound in absolute value. A spatial component at a fixed exterior point also grows without bound, with such a point available arbitrarily close to the horizon. The time translation law in [EvansKerrInstability](EvansKerrInstability.lean) allows arbitrary simultaneous shifts in both azimuths.

### 10. Exclusion of pure gauge

The [log-radial chart](EvansCutoffLogChart.lean) uses $u=\log y$ and $t=y/(y+7/5)$, so $\partial_u=t(1-t)\partial_t$. [EvansCutoffGauge](EvansCutoffGauge.lean) derives the radial gauge identities on the inner collar from the full coordinate Lie equation. The angular averaging argument then rules out a generator.

The final [`NonGauge`](EvansKerrInstability.lean) statement quantifies over five ordinary real $C^1$ functions on every $0<t<d$ with $0<d\le1$, all times, $-1<\mu<1$ and both real angular coordinates. The joint periods are $\Delta\psi\pm\Delta\phi/2\in2\pi\mathbb Z$. [EvansCoverMap](EvansCoverMap.lean) proves the open quotient property of the angular covering. [EvansPeriodicChart](EvansPeriodicChart.lean) proves that first derivatives inherit the periods. [EvansRealGenerator](EvansRealGenerator.lean) and [EvansRealLie](EvansRealLie.lean) convert these functions and their Fréchet derivatives to the torus calculation and identify the two Lie formulas. No symmetry, separation in time, radial gauge condition or endpoint bound on the generator is required.

The formal result is a linear mode theorem in the displayed coordinate charts. The Einstein equation is evaluated on the open exterior. The endpoint and axis statements are smooth extensions with explicit overlap identities. No abstract spacetime atlas, general initial-value evolution theorem or nonlinear instability theorem is formalized here.

## Reproduction

From the PC-3461 directory, with the local toolchain and built Mathlib cache used by [verify_projection.py](verify_projection.py), run

```sh
python3 -B lean/verify_evans.py
```

[verify_evans.py](verify_evans.py) uses a clean temporary build, the pinned Lean 4.35.0 and Mathlib revisions, warnings as errors and `leanchecker` on every Evans module. It checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. Set `EVANS_JOBS` to control concurrency. The default is four workers. The build requires no challenge login or network service. See the [replay log](results/evans.txt) for the module hashes and axiom reports.

The [recorded replay](results/evans.txt) was staged in one build directory. The first 279 modules were checked on 14 December. The remaining 75 were added on 15 December. A final audit matched every replayed source to the workspace or a regenerated witness, checked the import graph ending at `EvansKerrInstability` and validated all 877 axiom reports across 354 modules. The run used the same compiler and kernel checks as the reproduction command. The verifier's root and namespace list were extended as modules were added.

For a quick check of the saved transcript, run `python3 -B lean/audit_evans.py`. The [audit script](audit_evans.py) regenerates 60 witness modules, checks the source and input hashes, verifies the dependency order and compares each axiom report to its expected theorem. It can also read a log supplied as a command-line argument. This checks consistency of the record only. Run `verify_evans.py` for a new kernel replay.

For the checks outside Lean, use SymPy 1.14 and python-flint 0.6.0 with Python assertions enabled.

```sh
cd research/exterior/kerr_evans
python3 -B exact.py
python3 -B check_lean_horizon.py
python3 -B check_lean_junction.py
python3 -B check_einstein_velocity.py
python3 -B lean_arb.py
python3 -B check_lean_trials.py
python3 -B lean_boxes.py
python3 -B evans.py
```

The [symbolic checks](results/evans-symbolic.txt) compare the two $20\times20$ horizon matrices, the diagonal scaling, four junction arrays and row selections with the coordinate calculation. [lean_arb.py](../research/exterior/kerr_evans/lean_arb.py) checks the sparse data and all 13,600 matrix entries and 36 scalar coefficients against the normalized solver. [check_lean_trials.py](../research/exterior/kerr_evans/check_lean_trials.py) evaluates the alternative residual recursion. [lean_boxes.py](../research/exterior/kerr_evans/lean_boxes.py) recomputes and compares the generated integer file without writing it. Its optional `--write` flag replaces the file and requires a fresh Lean replay. [evans.py](../research/exterior/kerr_evans/evans.py) runs the original determinant calculation with its own error bounds.


[lean_curvature.py](../research/exterior/kerr_evans/lean_curvature.py) and [lean_displacement.py](../research/exterior/kerr_evans/lean_displacement.py) generate the constraint and displacement tables and perform independent symbolic cross-checks. Both scripts can rewrite their corresponding Lean data files. The kernel verifies their entries using the field and transport equations. Neither script is an input to the Lean checker.
