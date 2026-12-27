# One dominant line from forward estimates

[Checker](dominant.py) · [Checked bounds and input digests](dominant.json) ·
[Rejection tests](../../../tests/test_reduced_dominant.py)

The arithmetic gives a **conditional** certificate for the raw signed half-return
\(A\) at the rising turn. It uses the real RT background and its complexified
linear evolution on the anchored space
\(\|f\|_H^2=|f(0)|^2+\int_0^1|f'|^2\).
For \(m=100.15346556405219474910905\), the positive simple eigenvalue satisfies
\(|\mu-m|<1.06\,10^{-13}\). The rest of the spectrum has radius below 62.
The [finite launch](entry.py) can keep the looser paper allowances.

The [new source calculation](source_proof.md) repeats this argument
with the [signed trial](trial_source.md) and the reconstructed bounds.
It gives \(|\mu-m|<5.50\,10^{-14}\) and complementary radius below 48.15.

| Checked bound | Paper allowances | Direct comparison |
|---|---:|---:|
| \(\|A\|\) | 2450 | 2300 |
| Complementary radius | 70.2 | 62 |
| \(\lvert\mu-m\rvert\) | \(1.50\,10^{-13}\) | \(1.06\,10^{-13}\) |
| \(\|v-D\|_H\) | \(6.73\,10^{-17}\) | \(4.85\,10^{-17}\) |
| \(\|\Lambda\|\) | 231 | 164 |
| \(\lvert\Lambda D-1\rvert\) | \(1.6\,10^{-14}\) | \(8\,10^{-15}\) |

The normalization is \(\ell v=\ell D\), \(\Lambda v=1\).
The resulting interval for \(T/\log\mu\) is
\([0.37396071601257399274,0.37396071601257416459]\).
Identifying this number with a mass exponent requires the nonlinear entry,
trapping and mass comparison arguments.

Run at the repository root.

~~~sh
.venv/bin/python -B output/verification/reduced/dominant.py --json output/verification/reduced/dominant.json
.venv/bin/python -B -m pytest -q tests/test_reduced_dominant.py
~~~

The Python function `verify()` returns the report without writing files.
Use `bounds` for the paper allowances and `direct_bounds` for the sharper result.
All proof comparisons use Arb balls at 240 bits. The two interval endpoints in
each report are rounded outward at 20 decimal places.

## Inputs and scope

SHA-256 checks identify the following inputs. Their analytic meaning and
upstream error enclosures remain hypotheses.

* The [RT certificate](../../../plan/centre_cone/results/hypothesis_b_cert.json)
  supplies \(\nu,T\). The [Track 2 axis reduction](../../../plan/track2/cert_harmonic.py)
  supplies a compact dyadic trace with weighted error at most \(2^{-205}\)
  relative to the RT reference. The exact RT correction costs \(2^{-277}\).
* The [spatial discrepancy](../../../plan/centre_cone/bondi_dilation_signed_source.md)
  supplies the continuous errors on the three input bands ending at degrees
  48, 64 and 80. The [joint source](../../../plan/centre_cone/bondi_dilation_joint_source.md)
  supplies the complete high-input norm and the transformed full source bound.
* The [forward packet](../../../plan/centre_cone/bondi_stage4_tangent.py#L69)
  at weight \(.715\) supplies the propagator, upper Grams and causal bounds
  with their integration, truncation and rounding errors. The checker verifies
  the decompressed packet digest. It uses the [forward construction](../../../plan/centre_cone/bondi_dilation_signed_green.md)
  up to aggregation. No boundary correction enters.
* The [rational trial](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
  fixes \(D\). Only the integer tuple defining the unit anchor is extracted
  from the tangent script. The signed response, normalization and gains come
  from the [first seven lines](../audit/signed/section.log#L1) of the section
  calculation, before the spectral count assumption. The [proposal record](../../../plan/centre_cone/results/bondi_stage4_shape_dual.log#L11)
  supplies the four terminal errors for the first trajectory. The checker
  inflates the printed errors by \(1.0001\), checks the four raw caps and
  recomputes the residual allowance using the gains and the \(2^{14}\) divisor
  correction. The center is the exact decimal \(m\) used by the
  [section computation](../audit/signed/section.py#L25).

The checker does not replay RT existence, source cells, Green integration,
ray propagation or the Laurent algebra of the signed section. It requires no
spectral count, high radial energy transcript or matched variation. Other
parts of the launch can still need the matched variation.

## Turn and forward comparison

For the exact binary start \(s_b=1244678822333071/2^{48}\), put
\(t=s_b-\log(2)/\nu\). Direct evaluation of the odd modes of
\(\omega_4(\cdot,0)\) gives opposite signs at \(t,t+2\,10^{-13}\).
The derivative is negative on the larger interval from \(4\arctan(3/40)\)
to \(4\arctan(5/64)\), which contains both points. The derivative tail
costs at most \(2^{-204}/(2e\log(65/64))\) by the weighted Fourier norm.
Thus the forward phase shift satisfies \(0<d<2\,10^{-13}\).

Use \(P=P_{80}\), \(Q=I-P\), \(\lambda=.715\), \(L=2\pi\),
\(q=e^{T+(\lambda-2\nu)L}\), \(\alpha_0=\lambda+\nu/2\),
\(\zeta=.150048597\). The [joint source argument](../../../plan/centre_cone/mass_joint_source.md#1-share-one-source-bound-between-the-two-channels)
gives \(0\le\theta\le\zeta\) for each high solution, with
\(\alpha_\theta=\alpha_0-\theta\), \(\zeta_\theta^2=\zeta^2-\theta^2\).
Set
\[
 a=\alpha_0-\zeta,\qquad j=\sqrt{\alpha_0^2-\zeta^2},\qquad
 f=(\alpha_0+j)/2 .
\]
Then \(\alpha_\theta\ge a\),
\(\zeta_\theta/\alpha_\theta\le\zeta/j\) and
\(\zeta_\theta^2/\alpha_\theta\le\zeta^2/f\).
After clearing denominators the latter two follow from the squares
\((\alpha_0\theta-\zeta^2)^2\) and
\(f(\theta-\zeta^2/(2f))^2\).

For bulk and trace costs \(b,v\), a unit free high input obeys
\(2\alpha_\theta X^2+Y^2\le1\), where \(X\) is its time \(L^2(H)\)
norm and \(Y=\sqrt\nu\|h_x(\cdot,1)\|_2\). Maximizing
\(b\zeta_\theta X+v\sqrt\nu Y\) on this ellipse gives the first bound
below. The second uses the forced disk in the joint argument.
\[
 H(b,v)=\sqrt{(b\zeta)^2/(2f)+\nu v^2},\qquad
 C(b,v)=\sqrt{b^2+(s+\sqrt{s^2+\nu v^2/(2a)})^2},
 \qquad s=\zeta b/(2j).
\]
Only the pointwise rate \(a\) enters the high endpoint kernel.

Use [the forward column formulas](../audit/signed/section.md#green-estimate-used-in-the-projection)
with these two bounds. Every finite matrix norm is bounded by
\(\operatorname{tr}((F^*F)^8)^{1/16}\) for the respective matrix \(F\).
The causal feedback is below .247. Only the finite low propagator is
lifted backwards. The last interval uses full source norm below 259 and
charges the growth of the high state to both projected rows. Charge an
additional \(4\,10^{-6}\) times the full column to each projected row.
This covers every \(\Pi_u=I-u\ell\) with \(\ell u=1\) and
\(\|u-d_0\|\le4\,10^{-6}\), where \(d_0\) is the unit anchor and
\(\ell=\langle d_0,\cdot\rangle_H\).
For the full output and the \(P,Q\) parts of \(\Pi_u A\), respectively,
the two input columns are bounded by
\[
 R=(2008,1119),\qquad M=\begin{pmatrix}52.34&256.4\\1.663&14.3\end{pmatrix}.
\]

## From the columns to the eigenpair

Use the [scalar fixed point and triangular decomposition](../../../plan/centre_cone/mass_joint_source.md#3-the-eigenpair-and-the-finite-launch).
For \(B_u=\Pi_u A|_{\ker\ell}\), positivity of \((62I-M)^{-1}\)
gives a vector \(w=(62I-M)^{-1}(1,1)^t>0\) with \(Mw<62w\).
Thus \(r(B_u)<62\). For \(|z|\ge100\), put \(N=(100I-M)^{-1}\).
The componentwise Neumann bound gives
\(\|(z-B_u)^{-1}\|\le K=\|N\|_F\) and
\(\|\ell A(z-B_u)^{-1}\|\le J=\|RN\|_2\).

Take \(\epsilon=10^{-12}\), \(\delta=6.455\,10^{-16}\) and
\(U=(1+\epsilon)/(1-\epsilon)\).
Then \(u_0=D/(\ell D)\) has norm at most \(U\) and tilt at most
\(2\sqrt\epsilon/(1-\epsilon)\). Since \(\|\Pi_{u_0}\|=\|u_0\|\),
the fixed point displacement is at most
\((1+JU)\delta/(1-\epsilon)\) throughout \([100,101]\).
The image lies strictly inside this interval, so a real fixed point exists.
The tangent error is at most \(K U\delta\). Dividing by \(1-\epsilon\)
and adding the initial tilt keeps \(u=v/(\ell D)\) inside the same
projection allowance. The left norm is bounded by
\((1+J(U+KU\delta/(1-\epsilon)))/(1-\epsilon)\).
Multiplying by the tangent error bounds \(|\Lambda D-1|\).
Triangularization gives simplicity and the complementary radius above.
The [two gauge identities](../../../plan/centre_cone/fixed_family_mass_exponent.md#projection-of-the-actual-line)
then give positive projection of the prescribed line, since both gauge
multipliers differ from \(\mu\).
