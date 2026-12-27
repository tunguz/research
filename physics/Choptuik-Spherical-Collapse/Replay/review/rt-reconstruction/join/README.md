# From the fresh columns to full inverse bounds

[Exact join](check.py) · [Small transport proof](transport.py) ·
[Raw displacements](gaps.py) · [Independent tail and tiling checks](high.py) ·
[Controls](controls.py) · [Receipt](certificate.json)

The operator result uses the new finite and exterior enclosures and only
the coarse reference. The correction application also uses the refined
dyadic table and a stated hypothesis on its polynomial residual.
All checks in this directory use Python integers and fractions. Final
nonnegative decimal bounds are rounded toward positive infinity.
The exact operator data come from the integer columns and rectangles
before display rounding.

| System | Maximum finite defect | Maximum high defect | One-pass inverse | Two-pass inverse |
|---|---:|---:|---:|---:|
| Primary | .457785852 | .924047583 | 348.538307 | **318.796586** |
| Constraint | .513364393 | .794831717 | 13.053416 | **13.053416** |

The two-pass bound for each system is for its ordinary weighted
sum norm, with no additional component factors. The primary component
constants \(L_f\) in order are bounded by
\((104.639406,318.796586,34.060909,145.224295)\).

On the original ball the Lipschitz constant is below .000656.
With the total residual hypothesis the correction is strictly below
\(2^{-285}\). With the four row hypotheses it is strictly below
\(2^{-286}\). The sharp defect throughout that ball is below .794837
at the endpoint and .794852 at the smaller width.

## Reproduction

With the new evidence under `review/rt-reconstruction` and the two raw
tables under `output/verification/inputs/rt`, run from the repository root.

~~~sh
.venv/bin/python -B -S review/rt-reconstruction/join/controls.py
.venv/bin/python -B -S review/rt-reconstruction/join/check.py --operators-only
.venv/bin/python -B -S review/rt-reconstruction/join/check.py --out tmp/rt-join.json
cmp tmp/rt-join.json review/rt-reconstruction/join/certificate.json
~~~

Use `--root` for another directory containing the fresh finite and
exterior evidence and `--tables` for an alternate raw input directory.
The operator-only command does not open the refined table. Neither
command reads any previous inverse or residual report. This layer verifies
the join between the new computations. The enclosure of each product
and each box remains the responsibility of the respective producer.

## 1. Two passes over the column bounds

Use the [weighted spaces and equations](../../../paper/four_stage_review/echo.tex)
with \(t=65/64,\ R=5/4,\ c_j=2-\delta_{j0}\) and
\(\mu_A=722873400/2^{32}\). Absorb \(c_mc_nt^mR^n\) into each real
field coordinate and give the scalar in the primary domain weight one.
Only the **range** has additional weights \(H\), equal to
\((20,60,6,25)\) or \((1,1)\). The low candidate maps the entire low
range to the low domain, where the primary real field coordinate
\((4,1,0)\) has been replaced by the scalar. The high block is identity.
Write \(U\) for either preconditioned linearization and \(V\) for its
candidate inverse. For each real range coordinate \(i\), put
\(D=I-UV\) and let

\[
 m_i=\|Ve_i\|_1,\qquad
 d_i\ge\|HD e_i\|_1/H_i .
\]

The checker enumerates low keys in both systems independently from the
parity and axis rules. It requires all 34,887 and 2,925 rows in order
and validates the input weights and denominator \(H_i2^{50+p_i}\).
Each defect is the sum of the three exact numerator charges divided by
this denominator. A candidate norm is its integer mass divided by
\(2^{p_i}\). On a high sector take \(m_i=1\) and the verified sector
maximum for \(d_i\). All these upper bounds are strictly below one for
the defects. There are finitely many distinct bounds, hence the gap is
uniform.

The Neumann series gives invertibility of \(UV\) in the equivalent
\(H\) norm. Therefore \(V\) is injective. Its finite block is square,
so the direct sum of this block with identity is a bounded isomorphism.
This proves two-sided invertibility of \(U\). Write
\(Y=\|U^{-1}H^{-1}\|_1\). The identity
\(U^{-1}=V+U^{-1}D\) yields
\[
 \|U^{-1}e_i\|_1/H_i \le m_i/H_i + d_iY.
\]
Put \(M=\sup_i m_i/(H_i(1-d_i))\). If \(Y>M\), the right side is
at most \(M+(\sup_i d_i)(Y-M)<Y\), contradicting the supremum.
Thus \(Y\le M\). Retain that **same** value \(M\) on a second pass
and compute
\[
 L_f=\sup_{i\text{ in field } f}(m_i+H_i d_i M),
 \qquad L=\max_f L_f\le M\max_f H_f.
\]
This yields \(\|U^{-1}v\|\le\sum_f L_f\|v_f\|\). Both the one-pass
and two-pass bounds are recorded, with the maximizing column index or
high sector. This distinction is useful when applying the inverse to a
residual with separate component charges.

## 2. Exhaustion of the high input set

The fresh exterior proof prices the residual of each high sector with
its high degree identity column already subtracted. The join independently
rechecks the finite tiling. For each time index and sector use one bit
for each eligible radial index up to 2399. Mark every covered bit exactly
once, testing parity, inclusive endpoints, radial singleton requirements
through 122, absence of low inputs and nonnegativity of the recorded costs.
The result must be all high bits in that row. The zero time index counts
once, and the others twice. This accounts for 6,679,113 primary and
2,873,475 constraint real columns in the finite region. The maximum and
a claimed witness are checked against the individual rectangle bounds.

There is a second calculation of the missing infinite and division tails.
With \(P\) four times the selected primary quadratic polynomial, form
\((P(v+e)-P(v-e))/2\) at each raw coefficient and sector unit \(e\).
This gives four times the derivative kernel. The constraint kernel
comes directly from its bilinear equations. Sum absolute real and
imaginary parts after adding terms of either sign, using the full
multiplicities and integer powers of the two weights. This gives the
kernel norm \(C\) for each input sector and output field. The absolute
multiplier for a unit division numerator is included via
\(G=2\mu_A|\gamma|/(1-R^{-2})\).

For stride \(h\in\{1,2\}\), put \(\sigma=R^{-h}\).
After subtracting the next equation, a forcing term incurs at most
\(1+\sigma\), then the first denominator, then a sum bounded by
\(1/(1-\sigma)\) in complex modulus. The multiplicity ratios do not
increase along this descent. Convert once to real component sums using
\(\sqrt2<17/12\). For the far set \(m\ge800\) or \(n\ge2400\),
retained shifts cost at most \(C+G/R\). The starting denominator is
at least \(\min(380,\mu_A(2400-121+1-h))\), by the time support
40 or the downward shift through 121 followed by the difference.
Every omitted shift costs in aggregate at most \(G/R^{123}\), using
denominator \(\mu_A\) everywhere. Multiply by the row/input ratio
of \(H\), sum the rows, and round the far and omitted costs up to
\(2^{-50}\) and \(2^{-65}\) respectively. All rational results must
match the fresh sector records. The final high estimate adds the
omitted allowance to the larger of the far and finite costs.

## 3. Sharper bounds for transport

There is a direct small calculation of the **exact** transport norm
\[
 \|J_{\mu_A}^{-1}\|_\theta=1/\mu_A,\qquad 128/129\le\theta\le1.
\]
Use \(q=129/160\), the maximum of \((R\theta)^{-1}\), and
\(c=99/70>\sqrt2\). A single input at frequency \(m\) and radial
degree \(N\) has outputs at \(N,N-h,\ldots\). In the differenced
recurrence, with \(D_n=\mu_A(n+1)+im/2\) and
\(E_n=\mu_A(n+h-1)-im/2\), one has \(|E_n/D_n|\le1\).
For \(m\ge8\), both starting denominators are at least 4 in modulus.
Summing the propagated differenced input bounds the column by
\[
 c(1+q^h)/(4(1-q^h)).
\]
For \(N\ge16\), the first two coefficients are \(1/D_N\) and
\(-2\mu_A N/(D_ND_{N-h})\). Summing the latter's descendants
bounds the column by
\[
 \frac c{\mu_A}\left(\frac1{17}
 +\frac{32}{17(17-h)}\frac{q^h}{1-q^h}\right).
\]
Both prefactors attain their maximum on \(N\ge16\) at 16, since
\(N/((N+1)(N+1-h))\) decreases there. Both tail arguments only discard
radial multiplicity factors at most one.

The remaining 160 lines are inverted by exact back substitution into
the original, undifferenced transport with suffix
\(2\mu_A\sum_{k=n+h,n+2h,\ldots} k v_k\). Substitution and component
sums are checked as fractions, retaining the axis ratios. Multiplying
an input by \(i\) does not change this sum. At maximum \(q\), the
respective maximizing \((m,N)\) for field types one, two and four
are \((0,3),(0,0),(1,5)\). Field three equals type two.
These finite maxima \(j_f\) dominate the two analytic tails and
\(j=\max j_f=1/\mu_A\). Decreasing \(q\) can only decrease a column
sum, and the \((0,0)\) column of field two costs exactly \(1/\mu_A\)
at every width.

There is also a sharper estimate for the parameter derivative.
At a fixed frequency \(\xi=m/2\) one has
\[
 \mu_A J^{-1}\dot J=I-i\xi J^{-1}.
\]
Its diagonal is \(\mu_A(N+1)/D_N\) of modulus at most one.
For \(N\ge h\), the next entry is
\(2i\xi\mu_A N/(D_ND_{N-h})\) of modulus at most
\(2N/(2N+2-h)\le1\). Indeed
\[
 |(x+i\xi)(y+i\xi)|^2=(xy-\xi^2)^2+\xi^2(x+y)^2
\]
with \(x=\mu_A(N+1)\), \(y=\mu_A(N+1-h)\). Subsequent entries
propagate by factors of modulus at most one. At \(q_\theta=1/(R\theta)\)
this gives
\[
 \|J^{-1}\dot J\|_\theta\le
 K_2(\theta)=\frac{99}{70\mu_A(1-q_\theta)}.
\]
Use also \(K_1(\theta)=4q_\theta/(1-q_\theta^2)\), bounding the
division operator by the alternating shift expansion. The sharp
division costs at most \(K_1/2\).

## 4. Conditional application to the joint contraction

The gap reader verifies both raw hashes after decompression, checks
the format, phase condition, reality and parities, and directly sums
integer coefficient magnitudes with factors
\(c_m65^m64^{M-1-m}\) and \(c_n5^n4^{N-1-n}\).
The denominator includes \(64^{M-1}4^{N-1}\) and the field
dyadic scale. Before subtraction the coarse array is zero-extended
and rescaled by \(2^{580}\). Write \(A\) and \(P\) for the coarse
and refined pairs, \(b=|\mu_B-\mu_A|\), \(z=\|\omega_B-\omega_A\|\)
and \(r=2^{-277}\). The gap, parameter displacement and coarse norm
are recorded exactly.

The following are **separate assumptions from the polynomial proof**
in [the residual note](../../rt-independent/residual/README.md).
The inverse calculation uses neither one. The two applications are
reported independently.

* The total residual is bounded by \(15312135\,2^{-320}\).
* Alternatively the four component residuals are bounded by
  \((1644339.33,2789640.17,5843455.64,5034699.10)2^{-320}\).
  Their sum is below the first cap.

For total cap \(F\) or row caps \(F_f\), respectively, bound the
preconditioned constant term by
\[
 A_0=F\max_f L_f j_f\qquad\text{or}\qquad A_0=\sum_f L_f j_f F_f .
\]
Here \(J^{-1}\) acts field by field. Put \(C=K_2(1)+jK_1(1)\) and
\[
 \ell=L\max(Cz,Cb+6jz),\qquad k=L\max(C,6j).
\]
The polynomial sector unit test in the tail checker bounds both
bilinear norms by 3. Subtracting the derivative at \(A\) from the
selected equations at \(P+(\lambda,v)\) leaves, apart from the
constant,
\[
 \lambda(\dot J+G)(\omega_B-\omega_A)
 +(\mu_B-\mu_A)(\dot J+G)v
 +2B(\omega_B-\omega_A,v)+\lambda(\dot J+G)v+B(v,v).
\]
In the joint sum norm \(s=|\lambda|+\|v\|\), applying \(-U^{-1}J^{-1}\)
bounds the linear term by \(\ell s\). The polarized quadratic term
has norm at most \(k/2\), by checking a scalar-field pair and a
field-field pair. Thus the self-map cost in units of \(r\) is
\(A_0/r+\ell+kr/2\), and the Lipschitz bound is \(\ell+kr\).
The exact inequalities below one give a unique gauged fixed point
in this ball, with positive parameter. At the fixed point,
\(s^2\le rs\) gives
\[
  s/r\le \frac{A_0/r}{1-\ell-kr/2}.
\]
The checker selects the strongest strict dyadic bound furnished by
this inequality using integer comparisons.

After issuing the join, a [separate comparison](compare_residual.py)
checked these hypotheses against the external residual certificate.
The [comparison record](residual_comparison.json) gives the margins and
binds both reports by hash. The minimum row slack exceeds
\(.000955\,2^{-320}\). The independently computed coarse norm and two
gap norms also agree with that certificate's upward rounding on the
\(2^{-400}\) lattice. This comparison does not regenerate the residual
polynomial. Run it separately from the repository root.

~~~sh
.venv/bin/python -B -S review/rt-reconstruction/join/compare_residual.py \
  review/rt-independent/residual/certificate.json
~~~

## 5. Constraint injectivity at two widths

Write \(V_0=\|V^\sharp\|\) and let \(\eta\) bound the endpoint
sharp defect. For any scale \(v\le1\) in the allowed range the
candidate costs at most \(V_0v^{-102}\), since its nonidentity block
has input degrees summing to at most \(25+77\) and the high block
is identity. On the entire joint ball the change in the sharp defect
is at most
\[
 P(v)=V_0v^{-102}
 \left[(b+r)(K_2(v)+jK_1(v)/2)+3j(z+r)\right].
\]
The endpoint defect bound \(\eta+P(1)<1\) proves injectivity there by
the square-block argument. For use with the ordinary loss-of-width
proof take \(u=128/129,\ \theta=1-2^{-36}\). At \(u\) an independent
triangle estimate for the coarse defect gives
\[
 C_0=1+V_0u^{-102}\left[1+j(\mu_AK_1(u)/2+3\|\omega_A\|)\right].
\]
Each absolute normalized matrix entry varies as \(v^d\) times a
constant for integer \(d\), so it is convex. Sum its chord bound
first on finite subsets, then take increasing limits and suprema.
With \(\alpha=(1-\theta)/(1-u)\), the checker establishes
\((1-\alpha)\eta+\alpha C_0+P(\theta)<1\). This gives the original
strictly smaller width test independently of the observation below.

### Endpoint regularity without a loss of width

One can also place the differentiated residuals directly at weight one.
Give the signed Laurent coefficients the additional factor
\((1+|m|+|n|)^s\) for integer \(s\ge0\), and denote the resulting
space by \(X_s\). This factor is submultiplicative, so each \(X_s\)
is a convolution algebra. Shifts toward lower radial degree still
cost at most \(R^{-h}\), and the division operator is bounded on
every \(X_s\).

For the positive **true** parameter \(\mu\), transport inversion gains
one moment, \(J_\mu^{-1}\colon X_s\to X_{s+1}\). Indeed the factor
\(D_n^{-1}\) gains that moment by
\[
 (1+m+n)/|\mu(n+1)+im/2|\le\sqrt2/\min(\mu,1/2).
\]
The difference \(I-T_h\) is bounded on \(X_s\), and the series for
\((I+D^{-1}ET_h)^{-1}\) converges on \(X_{s+1}\). For the latter
claim estimate each entire chain of complex multipliers in modulus
before converting to the component sum norm, incurring \(\sqrt2\)
only once per power of the operator.

Starting from the selected equation,
\(J_\mu\omega=-\mu G\omega-B(\omega,\omega)\), the right side lies
in \(X_0\). Invert first at a strictly smaller admissible width,
where all derivative terms converge, and identify the result with
the endpoint inverse coefficientwise by the absolutely convergent
shift series. Thus \(\omega\in X_1\). Induction gives all \(X_s\).
In particular the time derivative and the radial Chebyshev derivative
belong to \(X_0\). The former costs a factor \(m/2\), the latter
has a suffix of terms bounded by twice the radial degree of the
input, summed against the descending geometric weights.
Multiplication by the radial variable is bounded. Consequently the
omitted geometric residual pair, polynomial in the fields and first
derivatives, belongs directly to \(X_0\). The same reasoning places
its derivatives there as needed. The separate homogeneous geometric
identities then let the endpoint sharp injectivity test annihilate it.
This argument does not require an extension beyond the endpoint ellipse.
