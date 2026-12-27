# Signed shape residuals and the zero-amplitude comparison

[Integer reconstruction](shape_residual.py) · [Per-slab bounds](shape_residual.json) ·
[RT center check](shape_residual_center.py) · [Field-box results](shape_residual_center.json) ·
[Tests](../../../tests/test_reduced_shape_residual.py)

The coefficient calculation started from the **645 raw proposals** in
`tmp/stage4-shape/lin`. On all 129 slabs it recovered all 2,064 ceilings for
the base, first variation, face jumps and radial derivatives. Upper and lower
estimates gave the same integer after rounding up in units of \(10^{-55}\).
All 1,290 nonlinear bounds fit the stored allowances. The largest fraction
among the eight nonlinear residuals is below .041195, in the \(D\) row on
slab 128. The two jump rows are much closer to one. Both are checked against
the exact dyadic values of their stored binary64 caps.

For the **small return** both signed Jacobian calculations can use the
exact RT evolution as their center. The new test checks that center in all
7,397,376 closed field boxes. This removes the need to prove a second
five-node family of exact solutions on the older amplitude interval for this
step. The older polynomials still supply the proposed boxes.

## Replay

Run at the repository root with the original proposal directories, residual
tables and first trajectory array available.

~~~sh
.venv/bin/python -B output/verification/reduced/shape_residual.py --workers 8 --write
.venv/bin/python -B output/verification/reduced/shape_residual_center.py --workers 4 --guard --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_shape_residual.py
~~~

The first command never imports the proposal generator, angular sampling
code or earlier residual audits. The input nodes are decompressed and
hashed in slab order, with the launch, residual and nonlinear table digests
checked against the inputs to the signed calculation. Each adjacent jump
must use the same five digests as its predecessor. The optional `--check`
mode compares the saved bounds and digests to those inputs. The integer
products are recomputed by the default mode.

The second command reads the verified ceilings, the first two columns of
the base trajectory in `tmp/stage4-shape/fields.npy` and the zero-amplitude
raw polynomials. The signed routines supply candidate field boxes.
With `--guard` the script reruns the homogeneous comparison in the final
weight and the forced comparison. It checks the arrays actually passed to
the signed field conversion, in order, for each run separately. The
working files go to `tmp/reduced-shape-recheck`.

## Coefficient calculation

Let \(x\in[-1,1]\) be slab time, \(y\in[0,1]\) the incoming label and
\(t\) the amplitude. A raw integer in time row \(i\), column \(j\)
multiplies \(2^{-164}x^i T_j(2y-1)\).
The amplitude nodes are \(t=k2^{-27}\), \(-2\le k\le2\).
The checker forms the five cardinal polynomials by products and
interpolates each coefficient. It stores \(2^{-14a}P_a\) for the amplitude
coefficient \(P_a\), \(0\le a\le4\). This accounts for both the stencil
spacing and the distinct variation scale. The common denominator
\(24\cdot2^{200}\) also holds the exact launch data. The initial \(L\)
is one. Initial \(M\) has its RT wave, rational direction and quadratic
profile, converting each of the latter two by \(n\mapsto2n+yn'\).
For later jumps the right face at \(x=1\) is subtracted from the next
left face at \(x=-1\), with no rounding.

Use \(2y-1=(z+z^{-1})/2\). For an even Laurent row \(z^{-d}p(z)\),
\[
 \partial_y(z^{-d}p)=
 4z^{1-d}\frac{zp'-dp}{z^2-1}.
\]
The integer division must have zero remainder. Evaluation at the axis
uses \(z=-1\). For two time series with maximum radial degrees \(d,e\)
shift the two Laurent arrays by \(d,e\) respectively and encode \(x\)
by \(z^{2(d+e)+1}\). Each product time row has indices \(0\) through
\(2(d+e)\) inside its block. Thus a single integer polynomial multiplication
gives every Cauchy coefficient without aliasing across time powers.
The calculation trims zero ends and checks that no nonzero lower-end
coefficient was lost. No time or radial product truncation is needed.

The norm is the absolute sum of all time and Laurent coefficients. It
bounds the supremum on the closed rectangle and is submultiplicative.
Each amplitude coefficient is enclosed by an integer midpoint and a norm
radius, with denominator \(2^{296}\) for orders 0 and 1 and \(2^{164}\)
for orders 2 through 4. Input rescaling allows two units per entry.
For a product with input denominators \(U,V\) and output denominator
\(W\), the divisor is \(D=UV/W\), a power of two. The bit length test
checks \(\max_j\lvert p_j-Dq_j\rvert<D\), so one output unit per
available slot suffices. For input masses \(A,B\) and errors \(a,b\)
in their respective integer units the extra charge is
\(\lceil(a(B+b)+Ab)/D\rceil\). Multiplication by \(y\) uses
\((1+2z+z^2)/(4z)\). The radial derivative charges \(2d^2\) times
the error with the **full** degree bound before rounding, by the
Chebyshev derivative identity. The time derivative of each input costs
at most \(500\cdot23\) times its error.

Put \(\mathcal D=500\partial_x-(1-y)\partial_y\), \(c=l(0)\),
\(S=2ykgn^2\), \(H=2+y\partial_y\).
The eight differential rows are
\[
 (yk)'-l,\quad lw-m,\quad H(k^2n)-kw,\quad
 g'-lS,\quad g(0)-1,\quad H(k^2d)-klS,\quad
 \mathcal Dl+cld,\quad \mathcal Dm+m-cl^2n(S-3d).
\]
At orders 0 and 1 the norm is the sum of the two scaled coefficient
norms. The two jumps and the \(y\)-derivatives of rows \(W,N,L,M\)
and of the jumps complete the 16 entries. In particular the dual metric
row uses the full differential defect.

At orders 2 through 4 the normalization after division by \(t^2\) costs
\((2^{14}b)^a/b^2\) at order \(a\), with \(b=6\cdot10^{-6}\).
For all higher orders take the positive coefficient products of the
field norm series. Write \(J=kgn^2\) and let \(c\) now use the norm
after axis evaluation. The eight majorants are
\[
 0,\quad lw,\quad 2k^2n+kw,\quad lJ,\quad 0,\quad
 2k^2d+\tfrac43 klJ,\quad cld,\quad cl^2n(2J+3d).
\]
The last product can reach degree 32. All terms above order four are
summed with the same positive weights. Here \(A_j f=\int_0^1s^j f(sy)\,ds\)
and \(A_1 H=I\). The \(N,D\) charges are doubled so that the subsequent
comparison can halve them. The metric tail bounds the primitive per unit
radius since \(2y^2\|A_1\|\le y\). It makes no assertion about \(g'\)
at higher orders. These are precisely the conventions needed in the
[surrogate comparison](../../../plan/centre_cone/bondi_stage4_shape_defects.md#integrated-higher-powers-and-replacements).
Substitution of the true base and first variation still requires their
errors and the positive replacement charges in that comparison.

## A direct check of the RT center

The [small return](entry.md) controls the surrogate and the actual
solution relative to the **same exact RT background**. Their log-density
and transported scalar remain within \(10^{-4}\) of that center by the
[small-input comparison](../../../plan/centre_cone/bondi_stage4_shape_transport.md#small-input-return-and-restart).
The two users of [midfields](../../../plan/centre_cone/bondi_stage4_ray_signed.py#L143)
only need intervals containing a suitable central state together with
upper bounds on its algebraic defects and the displacements from it.
If those intervals contain exact RT, the central defects are zero.
The legacy extra \(10^{-7}\) in log density, \(2\,10^{-7}\) in scalar
and \(10^{-8}\) for the integrated defects can all be retained.

### Independent algebraic errors

Use only the absolute \(e_l,e_m\) from the first trajectory returned by
[advance_variation](../../../plan/centre_cone/bondi_stage4_shape_dual.py#L37).
The full array is authenticated. The other five algebraic columns and the
matched trajectory play no role in this center test. Denote polynomial
sup bounds by lower-case letters in the following inequalities and
reconstructed differential caps by \(r_k,r_w,r_n,r_g,r_0,r_d\).
With \(l_*,k_*>0\) the polynomial lower bounds decreased by \(e_l,e_k\),
the Hardy identities give
\[
 e_k=e_l+r_k,\quad
 e_w=(r_w+e_m+w e_l)/l_*,\quad
 e_n=\frac{r_n/2+((k+e_k)e_w+w e_k)/2+n(2k+e_k)e_k}{k_*^2}.
\]
Put \(I=kln^2\), \(I_+=(k+e_k)(l+e_l)(n+e_n)^2\) and
\(\delta=I_+-I\). The unperturbed polynomial product inside the metric
equation is nonnegative since \(l,k\) have positive lower bounds.
Let \(\widetilde G\) solve the lapse equation with that product and
unit axis value. Variation of constants gives
\(\lvert g-\widetilde G\rvert\le(r_0+r_g)\widetilde G\)
pointwise. The exact lapse differs from \(\widetilde G\) by at most
\(\widetilde G(e^\delta-1)\). For \(0\le\delta<1\),
\[
 e_g=\frac{g}{1-r_0-r_g}
       \left(r_0+r_g+\frac{\delta}{1-\delta}\right),\qquad
 e_d=\frac{r_d/2+\tfrac23[(k+e_k)(g+e_g)I_+-kgI]+d(2k+e_k)e_k}{k_*^2}.
\]
All these calculations use rational arithmetic. They bound the exact
seven fields on each closed slab independently of the previous
96-bit polynomial evolution.

### Every closed cell and both signed consumers

Evaluate the zero node on the grid of 1024 radial cells and eight
time strips per slab. Slab \(a\), strip \(h\), radial cell \(i\)
means the closed set
\[
 \tau=(2a+1+x)/500,\quad
 -1+h/4\le x\le -1+(h+1)/4,\quad i/1024\le y\le(i+1)/1024.
\]
Time endpoints are exact dyadics in \(x\). At
\(z_i=(i-512)/512\) compute \(512^j T_j(z_i)\) by the integer
recurrence and round to a lattice of step \(2^{-70}\), checking every
remainder. The error allowance per coefficient \(x^s T_j(2y-1)\) is
\[
 2^{-70}+\frac{j^4-j^2}{6\cdot1024^2}
          +\frac{s(s-1)}{2\cdot8^2}.
\]
The last two terms follow by piecewise linear interpolation in each
variable, using \(\|T_j''\|_\infty\le(j^4-j^2)/3\). Each interpolation
operator has norm one. A bilinear interpolant stays in the range of
its four corners. Widen each range by this weighted sum and the
corresponding algebraic error above. Compare both endpoints with the
proposed binary64 box as exact dyadics. The least clearance exceeds
\(2.14\cdot10^{-8}\). Both neighboring bins include each shared
boundary, as do the first and last strips of adjacent slabs. No change
of amplitude or physical time is made at the seams.

The guarded replay checks all 1,032 field conversions in each of
[the homogeneous computation](../../../plan/centre_cone/bondi_stage4_shape_weight.py#L258)
and [the forced computation](../../../plan/centre_cone/bondi_stage4_shape_transport.py#L104).
It compares the ordered digest of both endpoints of every field to the
integer-tested run and checks the numerical terminal arrays against the
archived digests. The direct center argument is restricted to these
small-return estimates. A width using a finite-amplitude solution as
its center, such as the wider shape comparison through .000363, would
need its own proof.

The stored base digest uses the ordered, uncompressed payloads. The
[signed input check](../../../plan/centre_cone/bondi_stage4_ray_signed_base.py#L16)
accepts this digest and returns the historical identifier of the gzip
members. The per-use guard hashes the resulting arrays independently
of the packet encoding.

## Separate cross-check of the older five-node reference

For completeness the older [base residual checker](../audit/signed/residual_base.py)
also ran on all 645 packets in `tmp/stage4-cubic/return`.
It regenerated [the base bounds](../audit/signed/residual_base_bounds.jsonl)
byte for byte. Its formula checks passed 42 direct comparisons.
The [field check](../audit/signed/residual_base_fields.py) enclosed all 924,672
closed field intervals on the older grid. The [independent propagation](../audit/signed/early.py)
rechecked those inclusions at use and bounded the uniform errors in
\(\log L,M\) by \(8.559\cdot10^{-8},1.767\cdot10^{-7}\).
These checks use the older launch and initial error allowance.

~~~sh
audit=output/verification/audit/signed
work=tmp/reduced-shape-recheck
mkdir -p "$work"
.venv/bin/python -B "$audit/residual_base.py" --workers 4 --out "$work/residual_base_bounds.jsonl"
cmp "$work/residual_base_bounds.jsonl" "$audit/residual_base_bounds.jsonl"
.venv/bin/python -B "$audit/residual_base_checks.py"
.venv/bin/python -B "$audit/residual_base_fields.py" --workers 4
.venv/bin/python -B "$audit/early.py" independent_base --workers 3 --out "$work/early"
~~~

## Scope

This is a computer-assisted comparison conditional on the RT launch,
the first dual transport errors and the regular characteristic equations.
The guard reruns the signed consumers under the repository's
[arithmetic hypotheses](../../../plan/centre_cone/bondi_stage4_arithmetic.md).
The earlier [independent five-node audit](../audit/signed/residual_base.md)
is a separate way of justifying the wider center. The positive-exponent
argument above uses no propagation estimate from it. The earlier signed
code retains its input digest checks for both paths.
