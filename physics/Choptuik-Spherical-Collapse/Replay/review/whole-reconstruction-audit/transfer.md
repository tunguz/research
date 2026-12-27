# Stage 4 from the rising turn to the two outgoing branches

This review uses the [transfer supplement](../../paper/stage4_transfer/README.md), [one-turn analysis](../turn-reconstruction/proof.md), [negative comparison](../negative-independent/join.md), [positive comparison](../positive-reconstruction/proof.md) and [trapping supplement](../../paper/stage4_trapping/stage4-trapping.tex). [Global geometry](global.md) covers the subsequent steps. The numerical inequalities here assume valid underlying interval enclosures. The order below avoids using the outcome of a sweep to justify its own entrance.

## 1. Why the comparison applies to a physical solution

Work at fixed incoming label \(v=1-e^{-\tau}(1-y)\), so the backward foot is in the spatial interval and an axis exit is permanent. In the variables \((\log L,M)\), \(K=A_0 L\), the constraint map in [regularity.tex](../../paper/stage4_transfer/regularity.tex) uses only traces, smooth operations and \(A_i f(y)=\int_0^1s^if(sy)\,ds\). Bounds on the state bound \(L,K\) above and away from zero. The source is locally Lipschitz in the sup norm. The identity \(\partial_y^k A_i=A_{i+k}\partial_y^k\) puts the highest derivative linearly in each differentiated equation with coefficients bounded by the lower norms. This allows continuation and differentiation on each compact interval reached by the comparison. A global bound on all derivatives, uniform over infinitely many echoes, is unnecessary.

For the integrated constraint residuals, integrate the differentiated products with the radial factors before dividing. For example, the derivative of \(y^2 K^2 N\) brings the factor \(y\), and division after integration charges only half the uniform integrand error. This also fixes the value at zero by continuity. Replacing a constraint by the raw defect in its differentiated equation at \(y=0\) would give an unjustified singular estimate.

The nine phase nodes define a polynomial, and one bounds its residual between them. The [interpolation proof](../../paper/stage4_transfer/interpolation.tex) must include the full interpolation remainder of each product, the changing phase of the previous face and the first jump. The affine speed on the positive branch adds a degree to both evolution rows. In particular, even linear advection of the eighth coefficient contributes to degree nine. The [new prices](../positive-reconstruction/prices.py) include this and the convolution through degree 65 before dividing by minimum speed. The prefix, suffix and split interfaces are evaluations of the same physical phase. Their separate error enclosures can overlap at a seam without assuming smooth dependence of the solver's stopping time on phase.

The [strip proof](../../paper/stage4_transfer/comparison.tex) is an invariant bound for a continuum of characteristics. Both the incoming discrepancy and the source maximum include every closed incident origin cell. Hold the candidate vector fixed while forming the rates. The nonnegative comparison matrix bounds the growth of the positive excess over the candidate on a prefix up to first possible guard contact. Its zero initial excess and integral inequality force zero excess by Grönwall. Substitution then gives the sharper strip bound strictly below the guard, precluding contact. Only then can the attenuated outgoing momentum bound advance. Increasing a candidate during a failed attempt requires a new simultaneous test. The successful calculation uses a whole last slab for a moving section. A last-face-only test would have been insufficient.

## 2. Uniformity at arbitrarily small amplitude

Use \(m_*=100.15346556405219474910905\), \(|\mu-m_*|<5.5\,10^{-14}\), \(|\eta-1|<1.12\,10^{-15}\), \(\epsilon=.0000151\), \(U=22\epsilon\) or \(24\epsilon\), and \(t_j=\eta p\mu^j\). Let \(n\) be the first \(j\) with \(|t_j|\ge U\). The definition involves no nonlinear existence assumption. At the two outer parameter endpoints the respective upper bounds on \(|t_{43}|/U\) are .999995324 and .999191469. Consequently \(n\ge44\) and every fixed nonzero \(p\) has a finite \(n\). The estimate using 100.154 in place of the precise upper endpoint would fail for the positive window. That looser constant is safe for the phase cover and the mass floor.

Three cancellations are essential.

1. The five-node corrected reference replaces its constant and linear fields by the exact RT path and true variation in **every** constraint, residual and jump. The first two powers then vanish. The changes to nonlinear terms of higher degree must be charged, as in [the low-order lemma](../../paper/stage4_transfer/interpolation.tex#L179). Transport is linear in the differentiated fields. No derivative of a sup error or division of a fixed absolute residual by arbitrarily small \(t^2\) occurs. The pure path costs less than \(5\,10^{-8}t^2\). The separate base comparison pays its constant error once to place a \(10^{-9}\) tube around exact RT. It supplies the homogeneous response to the difference of two exact paths.
2. The section input is exactly \(pZ=t_0(V+z_0)\). Removing the growing projection, using both gauge multipliers and bounding the inner powers including the zeroth gives \(\|z_j\|_w\le4(.0288)^j\). The slope and time estimates use [window/bounds.py](../turn-reconstruction/window/bounds.py) and [induction.tex](../../paper/stage4_transfer/induction.tex#L136). Subtract the transported transient before estimating the quadratic error. The resulting source is \(t(\bar J-J_{\rm RT})D_j\), quadratic because the average is on the segment in the base tube.
3. At the fixed physical section \(S=\tau-\log E=T\), \(E=\int_0^1 L\), \(X=\int_0^yL/E\), subtract the clock term before taking the response. The base derivative of the wave mismatch along the reference gives \(f_0=-a\). The initial gauge variations, the moving clock and the signed reflection then have the signs used in Stage 3. The calculation differentiates the background and its variations only. The weight in the denominator is at the true image.

With \(d=.15,\ c=.04\), the resulting normalized transient error starts below .192 and obeys \(b_{j+1}\le db_j+2\,10^9+10^{26}c^j\). The geometric bound is below the \(3\,10^{26}\) bootstrap ceiling. At \(J=n-21\ge23\), \(|t_J|\ge U/\mu^{21}\), so the excess after removing the transient is bounded by
\[
 B=.192d^{23}+\frac{2\,10^9}{1-d}+
       \frac{10^{26}d^{23}}{d-c}
       +4(.0288)^{23}\frac{(m_*+5.5\,10^{-14})^{21}}{22\epsilon}.
\]
The lower bound on \(|t_J|\) at a relative index is decisive. It would be false at a fixed early index as \(p\to0\).

For the next sixteen steps I summed the recurrence independently in [joins.py](joins.py). For \(m=100.15\), \(a=1412/m^2\), \(A=73015000715516/2^{44}+41(700)(5\,10^{-8})\), use
\[
 e_k=a^k B+\frac{A(1-a^k)}{m^2-1412}.
\]
The program checks the small input and guard inequalities at each \(U m^{k-20}\) on each sign. It gives \(e_{16}<.001629612<.001632\), with .015 allowed at the next step. The input bound divided by amplitude is dominated by \(3.0824+105(1.85\,10^{-17})+(.192+e_k)U m^{k-20}\). It increases since \(am>1\). Thus the continuous edge estimate can use .0000000000112 at \(i=4\) and the successive factors \(100^{4-i}\) back to \(i=10\). The earlier transient bound suffices before \(J\). This establishes the history at equal log-radius clock. No common central proper time is required. At \(p=0\) use the exact echo separately.

## 3. Reset, both signs and the old allowance file

For each proposed crossing the bracket is on the last slab. The nominal secant \(f_0\) of \(w+P(X)\) against \(S\) makes \(w+P(X)-f_0(S-T)\) equal at the two nominal times. Freeze this secant on the state segment at the actual crossing. There the actual clock correction is zero. This permits the use of the loss estimate for the log-density and momentum at fixed label. A bound inferred just from the instantaneous field error at the proposed time would miss a clock term.

A precision caveat in [the one-turn text](../turn-reconstruction/proof.md#L390) concerns the time movement \(<3.03\,10^{-10}\). Dividing the stated \(10^{-9}+1.43\,10^{-20}\) by 3.30 alone gives a larger number. The smallest of the three [actual speed floors](../turn-reconstruction/moving.json) exceeds 3.30462. Both the original moving-section code and the audit check the actual floors, which establish the claim. The same check fits the image change inside the reserved \(10^{-5}\) padding.

At each upper phase \(x\) the audit begins with \(v=x\epsilon,\ r=v/\mu_-^4\). It applies the four positive-coefficient predecessor recurrences with the full nominal wave and clock polynomials, charges the multiplier drift, and adds the sign-specific cut, refit and reserve. All 244 predecessor steps stay inside their tubes. For the positive groups the required cost is below .538712 times \(10^{-12}(1+2x+6x^2)\). For the negative groups it is below .508863 times \(6\,10^{-12}(1+x+x^2)\). These are the actual sweep inputs. The check enumerates groups, verifies their closed cover and compares each resulting cost, without using the old list to **choose** the available budget. The old list is still read in the one-turn producer to report a separate comparison. The polygon in [weight.json](../escape-independent/weight.json) is a norm definition. The range, knot and Lipschitz bounds are explicit tests.

The negative sweep covers the 14 prefixes and 112 suffixes. All 112 cuts meet \(.01055762<R<.048639,\ |Q|<.108708\) and the scaled derivative bound .79316. The [joint strip argument](../negative-independent/join.md) includes all touching rows at a knot. The late positive paths need no late negative joint bound. Their exterior starts with the common early history through \((n-4)T\), which has at least 40 periods. The later positive calculation instead uses terminal log-density and momentum errors below .000222 and .000175. These fit the assumed .000277 and .000262, which themselves fit the restart tubes \(1/2000\) and \(1/2500\).

## 4. Additional terminal proof

[faces.py](faces.py) uses the 575 raw clock faces and exact signed velocities. It independently recomputes the 992 restart inputs, conditional on the comparison and the solver's enclosed leaf outputs. It restricts to each leaf by **Newton forward differences**, checking the transformation on all nine monomials. The input phase coordinate is affine on the leaf. Integer bit lengths and quotient with remainder give the two adjacent binary64 endpoints of each rational coefficient, or a point in the representable case. The script compares all 3,446,208 interval pairs by packed payload hash. It also checks the group, patch and bin seams against the fresh handoff and path records.

For \(E\), integrate the terminal \(L\) with the exact shifted Chebyshev moments. On a leaf in node coordinates \([x,y]\), evaluate the Newton recursion directly in Bernstein form. Multiplication of a degree \(r-1\) polynomial with ordinates \(b_i\) by \(t-k\) gives ordinate
\[
 ((r-i)(x-k)b_i+i(y-k)b_{i-1})/r .
\]
Use zero outside the old index range. Divide by \(k+1\) and add the order-\(k\) forward difference to obtain the next Horner step. The smallest resulting ordinate bounds the entire leaf from below. Odd Taylor sums of degrees 9 and 37 bound the density correction and elapsed-time attenuation separately from below. The latter uses the larger endpoint speed of the leaf. This gives an independent check on both stored decimal floors.

For each leaf let \(D\) be its lower bound on \(R_b/R_n\), \(s\) its terminal lower bound on squared normalized radius, and \(x_I\) its upper physical phase. The certified regular annulus and \(J_z<0\) imply a first zero and smaller terminal radius. Put \(B_I=(1-1.12\,10^{-15})/(100.154\,\epsilon x_I)>1\). The checked exponent exceeds \(43/115\). The exact test
\[
 (2C_I)^{230}\le (D^2s)^{115}B_I^{86}
\]
verifies the correlated floor on each leaf before taking a minimum. The minima of the reported floors are .00411136852859 for the radius and .03010450164 for the coefficient. The latter needs the phase of the same leaf. These checks do not infer the interior PDE inclusions from the archived endpoints. Those inclusions are the work of the separate [trapping solver](../trapping-independent/README.md), rerun in the fresh positive reconstruction.

The [global audit](global.md) concerns the remaining implications from local trapping to the final mass, from the negative cuts to future completeness, and from the constructed solution to the maximal Cauchy development. In particular a marginal Hawking mass alone is insufficient to identify the final Bondi mass.
