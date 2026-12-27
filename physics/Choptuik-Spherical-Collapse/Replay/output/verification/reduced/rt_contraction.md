# RT contraction and the constraint estimate

[Checker](rt_contraction.py) · [Saved record](rt_contraction.json) ·
[Tests](../../../tests/test_reduced_rt_contraction.py)

The [combined proof](rt_proof.md) uses §§1–4 below.
There are two ways to use this argument. The shorter one uses bounds on
a right inverse defect for the **whole** operator. It needs no entries
from the original RT inverse tables. The other one reproduces the
finite-block argument in §§4–5 of [Reiterer and Trubowitz](https://arxiv.org/abs/1203.3766v1).
The saved record concerns this second route and labels it conditional.
The scalar statements in the two archived inverse tables cannot by
themselves establish that the proposed inverse columns exist.

Given either set of operator bounds below, and the indicated [reference
and residual bounds](rt_residual.py), the conclusion is a solution of
the selected equations satisfying
\[
 |\mu-\mu_{AB}|+\|\omega-\omega_{AB}\|\le R=2^{-277}.
\]
The sharp estimate then makes the remaining constraints vanish, using
the homogeneous identity in [the geometric argument](rt_geometry.md).
The radius is joint, so it also bounds each error individually.

## 1. Spaces and operator estimates

Use the real coefficient spaces of the geometric argument. With
\(c_j=2-\delta_{j0}\), \(\alpha=65/64\), \(\beta=5/4\), use the sum
of the component norms
\[
 \sum_{m,n\ge0}c_m c_n\alpha^m\beta^n
       (|\Re v_{mn}|+|\Im v_{mn}|).
\]
The \(m=0\) entries are real. Fields 1–3 have even \(m\), field 4 odd
\(m\), and field 1 odd \(n\). The sharp system uses the first two
types. In the primary domain replace \(\Re v_{4,1,0}\) by a scalar
\(\lambda\) with norm \(|\lambda|\). In the range retain the original
field coordinate. The finite-norm spaces are closed real subspaces of
weighted \(\ell^1\), hence complete. The operator norm is the supremum
of the norms of real coordinate columns divided by the input weights.
This includes both the real and imaginary columns at \(m>0\).

At scale \(1/\alpha<\nu\le1\), replace \((\alpha,\beta)\) by
\((\nu\alpha,\nu\beta)\) and write \(r=1/(\nu\beta)\). Extend the
coefficients to signed indices by conjugation in time and even radial
reflection. Full convolution has norm at most the product of the norms
by submultiplicativity. Radial reflection \(P\) of the *function* acts
on coefficients by \((-1)^n\). Its even and odd projections have
disjoint support. Thus the seven primary input types are field 1 and
the even and odd radial parts of fields 2, 3 and 4. The three sharp
types are field 1 and the two parts of field 2.

Write \(F=S\Omega^+\), \(B=S\Xi\Gamma_2\), \(G=S\Gamma_1\),
\(B^\sharp=\Gamma_2^\sharp\), and \(G^\sharp\) for regularized
division applied to \(\Gamma_1^\sharp\). For each input type, evaluate
the RT product table on every pure type of its first argument.
Summing the absolute output coefficients, then taking the maximum
over that first type, gives
\[
 B:\ (1,3,1,1/2,1,1,1),\qquad B^\sharp:\ (1,2,3).
\]
The checker evaluates this signed table and checks symmetry of \(B\).
Both bilinear norms are at most 3. Column cancellation at the specific
input \(\omega_A\) gives the separate bounds \(L_1,L_1^\sharp\)
used below.

Write \(T_h v_{mn}=v_{m,n+h}\). Regularized division is
\(2T_1(I+T_2)^{-1}\). The first output of \(G\) vanishes. The others
are division applied to \(v_1+v_2-Pv_2,-v_1,v_4-Pv_4\). For
\(G^\sharp\) the inputs to division are \(0,w_1\). Since
\(\|T_h\|\le r^h\), the bounds are
\[
 K_1=4r/(1-r^2),\qquad K_1^\sharp=K_1/2.
\]

### Transport

Let \(J=\mathcal J_{\mu_A}\), with the same notation for the two sharp
blocks, and write \(\dot J=\partial_\mu\mathcal J_\mu\). Here
\(\mu_A=722873400/2^{32}\). At fixed \(m\) let \(h=2\) for field 1
and 1 otherwise. With \(d_n=im/2+\mu_A(n+1)\) and
\(q_n=(-im/2+\mu_A(n+h-1))/d_n\), the blocks are
\[
 J_h^{-1}=(I+qT_h)^{-1}d^{-1}(I-T_h),\qquad
 \dot J_h=(I-T_h)^{-1}[(n+1)+(n+h-1)T_h].
\]
Here \(d,q\) are diagonal. Products of the \(q_n\) have modulus at
most 1. Each complex multiplier has real two-coordinate norm at most
\(\sqrt2\) times its modulus. Expanding the first inverse, and
cancelling the adjacent \(I-T_h\) factors in the derivative estimate,
gives
\[
 \|J^{-1}\|,\ \|J^{-1}\dot J\| \le
 K_2=\frac{2(1+r)}{\mu_A(1-r)}.
\]
This is valid because the two numerators of \(\dot J\) after
multiplication by \(d^{-1}\) have modulus at most \(1/\mu_A\).

There is a useful improvement for \(J^{-1}\) alone. In column \(N\)
the diagonal entry is \(1/d_N\). The entry at \(N-h\) is
\[
 -\frac{1}{d_{N-h}}-\frac{q_{N-h}}{d_N}
 =-\frac{2\mu_A N}{d_{N-h}d_N}.
\]
Successive entries below that radial index are obtained by multiplying
by \(-q_n\). Ignoring the decreasing weight ratios, the sum of
complex moduli is bounded by \((1+2N)/[\mu_A(N+1)]\) for \(h=1\).
For \(h=2,N\ge2\) it is at most
\[
 \mu_A^{-1}\left(\frac{1}{N+1}
             +\lfloor N/2\rfloor\frac{2N}{N^2-1}\right)
 \le 2/\mu_A.
\]
For \(N<h\) only the diagonal occurs. It follows that
\(\|J^{-1}\|\le2\sqrt2/\mu_A<17\) at every allowed scale. The
full-operator check uses \(j=17\). The original block check uses
\(j=K_2\).

These inverse identities hold first on finite sequences. They extend
to exponentially decaying coefficients by absolute convergence at any
strictly smaller scale. In particular \(\dot J\) alone can lose analytic
width. The paired expression \(J^{-1}\dot J\) extends as a bounded map
at the original scale. Identities involving an unpaired derivative can
always be read coefficientwise after an arbitrarily small loss.

## 2. Full right inverse criterion

Define
\[
 a=(\dot J+G)\omega_A,\quad
 A=\mu_A G+2B(\omega_A,\cdot),\quad
 A^\sharp=\mu_A G^\sharp+B^\sharp(\omega_A,\cdot).
\]
Use
\[
 U_\infty(\lambda,v)=v+J^{-1}(\lambda a+Av),\qquad
 U_\infty^\sharp w=w+J^{-1}A^\sharp w .
\]
These are the full derivatives at the coarse reference, after
preconditioning. The two systems can use different rectangular
cutoffs and different positive diagonal weights. For either, assume
\(V=\mathrm{diag}(X,I)\) with a finite square block \(X\) on the
rectangle \(m<M,n<N\) containing the gauge coordinate. In the sharp
system no scalar is needed. Assume the following **whole-space**
bounds in the coefficient norms of §1, with \(H\) on the range of \(U\)
and \(U=U_\infty\) or \(U_\infty^\sharp\),
\[
 \|V H^{-1}\|\le v_0,\qquad
 \|H(I-UV)H^{-1}\|\le\delta<1,\qquad 0<h_-\le H\le h_+<\infty.
\]
A check on low input columns must include **all output rows**, and
a bound on the complementary input columns is also required. The two
defect bounds combine by maximum. A high input column sees \(V=I\),
so the latter test is exactly the corresponding weighted
\(J^{-1}A\) or \(J^{-1}A^\sharp\) estimate. The scalar replaces the
gauge column in \(X\). Its norm has weight 1 in the domain.

After replacing \(H\) by \(H/h_-\), use
\(W=h_+/h_-\), \(v=\max(1,h_-v_0)\), \(n=Wv\).
The one covers the identity outside the finite block. A separate
bound on \(\|X\|\) can lower \(n\), retaining \(n\ge1\), and then
\(v\) can also be lowered to \(\min(n,v)\).

Put \(D=H(I-UV)H^{-1}\) with this normalized diagonal. Since
\(I-D\) is invertible, \(UV\) is invertible and \(V\) is injective.
The square block \(X\) is therefore bijective. Together with the
identity on its complement this makes \(V\) bijective with bounded
inverse. Thus \(U\) is invertible. The expansion
\[
 U^{-1}=V+V H^{-1} D(I-D)^{-1} H
\]
gives the bound \(L=n+Wv\delta/(1-\delta)\). In particular we do
not rely on surjectivity alone to infer uniqueness.

## 3. Primary fixed point

Write \((\mu_{AB},\omega_{AB})=(\mu_A,\omega_A)+(\mu_B,\omega_B)\).
Assume
\[
 |\mu_B|\le b=43\,2^{-40},\quad
 \|\omega_B\|\le L_2,\quad \|F(\mu_{AB},\omega_{AB})\|\le L_3.
\]
The actual \(\mu_B\) is negative. Its **absolute value** is required
in the estimate of the term linear in the field, including when
replaying the paper's printed scalar inequalities.

For the full derivative use \(E=0\). In the block variant of §5 use
\(E=A-sAs\). With \(U(\lambda,v)=U_\infty(\lambda,v)-J^{-1}Ev\)
the desired correction obeys
\[
 \begin{split}
 (\lambda,v)=-U^{-1}J^{-1}\big[&
 F(\mu_{AB},\omega_{AB})+\mu_B(\dot J+G)v
 +\lambda(\dot J+G)\omega_B+2B(\omega_B,v)\\
 &+\lambda(\dot J+G)v+B(v,v)+Ev\big].
 \end{split}
\]
This follows by expansion of the polynomial \(F\), which has linear
part \((\mathcal J_\mu+\mu G)\omega\) and quadratic part
\(B(\omega,\omega)\). Conversely the displayed identity implies
\(F=0\) by injectivity of the transport inverse, using the smaller
scales from §1 if necessary.

Let \(g=K_2+jK_1\) at \(\nu=1\) and let \(e\) bound
\(\|U^{-1}J^{-1}E\|\). For \(x=|\lambda|\), \(y=\|v\|\), bound the
right hand side by \(S_1+S_2x+S_3y+S_4xy+S_5y^2\), with
\[
 (S_1,S_2,S_3,S_4,S_5)=
 (LjL_3,\ LgL_2,\ L(bg+6jL_2)+e,\ Lg,\ 3Lj).
\]
For \(s_1=\max(S_2,S_3)\), \(s_2=\max(S_4,2S_5)\), the last two
terms are bounded by \(s_2(x+y)^2/2\). The derivative in a direction
\((\lambda',v')\) is bounded by
\((s_1+s_2(x+y))(|\lambda'|+\|v'\|)\) by the same bilinear estimates.
The checker requires
\[
 S_1/R+s_1+s_2 R/2\le1,\qquad s_1+s_2R<1,\qquad
 0<R<\mu_A-b .
\]
The closed ball is complete. The contraction mapping theorem gives
the asserted zero with positive scalar, unique within that ball.

## 4. Sharp system with a strict loss of width

Put \(w=S^\sharp\Omega^+(\mu,\omega)\). The homogeneous identity in
[the geometric argument](rt_geometry.md), multiplied by the sharp
transport inverse, gives
\[
 (U_\infty^\sharp+P_*)w=0,\qquad
 P_*=J^{-1}\big[(\mu_B+\lambda)(\dot J+G^\sharp)
                   +B^\sharp(\omega_B+v,\cdot)\big].
\]
The constraint residual contains derivatives. It has finite norm at
each \(1/\alpha<\nu<1\), since any polynomial frequency factors times
\(\nu^{m+n}\) are bounded and the downward shift sums converge there.
For the identity with an additional derivative one can start at any
scale strictly between \(\nu\) and 1. We require no endpoint norm
for \(w\). The perturbation satisfies
\[
 p(\nu)=(b+R)(K_2+j K_1^\sharp)+3j(L_2+R)\ \ge\ \|P_*\|_\nu,
\]
where the \(K\)'s use the scale \(\nu\).

For the full right inverse from §2, use the sharp values \(V,H,v,W,\delta\).
Set \(D_*=H[I-(U_\infty^\sharp+P_*)V]H^{-1}\).
At the endpoint the checker requires \(c=\delta+Wv\,p(1)<1\).
To obtain a strict scale, first choose \(u=128/129>1/\alpha\).
Let \(s\) denote the coarse support rectangle \(m<41,n<101\). We use
\(s\omega_A=\omega_A\) and
\(\|B^\sharp(\omega_A,\cdot)\|_1\le L_1^\sharp\).
Such a convolution can lower the total degree \(m+n\) by at most
\(40+100=140\). This remains true after grouping reflected terms.
Bound the absolute entries of each endpoint column with its new
weight ratio to obtain
\(\|B^\sharp(\omega_A,\cdot)\|_u\le u^{-140}L_1^\sharp\).
Likewise \(\|V H^{-1}\|_u\le u^{-(M+N-2)}v\).
Consequently
\[
 \|D_*\|_u\le C=1+Wv u^{-(M+N-2)}
 \big[1+17(\mu_A K_1^\sharp(u)+u^{-140}L_1^\sharp)+p(u)\big].
\]
This estimate may be large. Only finiteness is essential.

If \(\nu=u^\theta\) for \(0<\theta<1\), every absolute matrix entry,
in the normalized column sum, is its endpoint value times
\(z^\theta\), where \(z=u^{m'+n'-m-n}\) for output indices \(m',n'\).
Since \(z^\theta\le 1-\theta+\theta z\), summation gives
\[
 \|D_*\|_\nu\le(1-\theta)c+\theta C .
\]
Take the integer \(k=1+\lceil 2C/(1-c)\rceil\) and the rational
\(\nu=1-(1-u)/k\). The arithmetic-geometric mean inequality gives
\(\nu\ge u^{1/k}\), hence \(\theta\le1/k\). Thus
\(\|D_*\|_\nu\le c+C/k<1\) with \(\nu<1\).
All the maps on finite inputs are consistent between the spaces, so
the column argument applies to their bounded extensions. The finite
block of \(V\) remains bijective at the new scale. Section 2 applied
to \(D_*\) now implies \(w=0\). This supplies a width loss using just
one endpoint defect check.

## 5. Alternative using the original RT blocks

Here \(s,q,t\) are rectangular projections with exclusive upper
limits \((250,750),(1350,4050),(1600,4800)\), respectively. A bar
means complementary projection. In either system write
\(E=A-sAs\) with the sharp version understood where needed.
The operator \(U\) in §3 and \(U^\sharp=I+J^{-1}sA^\sharp s\)
are block diagonal because \(s a=a\) and \(J^{-1}\) preserves
the low rectangle. The diagonal \(H\) for this argument has entries
between 1 and \(W\) and is the identity outside \(s\).

### What the inverse transcripts record

The [primary](rt_contraction_inv.dat.xz) and
[sharp](rt_contraction_sharp_inv.dat.xz) files are lossless XZ
encodings of the two INV files from the
[RT source archive](https://arxiv.org/src/1203.3766v1).
The checker pins the decompressed SHA-256 digests and reads the two
inequalities for every output coordinate \(e=(d,k,m,n)\), with
zero-based component \(d\), real or imaginary direction \(k\).
The printed integers \(i_e,j_e\) assert existence of a domain
column \(f_e\) supported in the low block satisfying
\[
 \|e-U f_e\|\le 2^{-32}i_e\|e\|,\qquad
 \|f_e\|\le 2^{-13}j_e\|e\|.
\]
The primary low block includes the replacement scalar. The scanner
checks grammar, parity, ranges, uniqueness, full coverage, and both
integer inequalities \(i_e\le2^{16}\),
\(j_e\le2^{13}H_e\). Each staircase entry is the value at
\(\max(\lfloor m/50\rfloor,\lfloor n/150\rfloor)\) in
\((256,16,4,2,25/16)\). There are 654,375 primary and 280,125
sharp coordinates. Their separate maxima in each annulus and
witness indices are saved in the record.

The files supply no \(f_e\). The following implication assumes their
existence. Assemble \(V\) columnwise from those vectors and use the
identity on the high block. Let \(D=I-UV\) and assume bounds
\[
 \|D\|\le d<1,\quad \|DH^{-1}\|\le d_w,\quad
 \|V\|\le n,\quad \|VH^{-1}\|\le v.
\]
The same finite-dimensional argument as in §2 gives invertibility.
Using \(U^{-1}=V+U^{-1}D\), we get
\[
 L=n/(1-d),\qquad L_w=\min(L,v+L d_w)
\]
as bounds for \(U^{-1}\) and \(U^{-1}H^{-1}\). For the original
weights, \(d_w\le d\le2^{-16}\), \(v\le1\), \(n\le256\).
The paper's alternative conjugated defect gives
\(Wd\le 2^{-8}\), \(L_w\le1.004\), \(L\le258\).
The maxima from the reports can also be used to lower those bounds.
Changing \(H\) requires a matching weighted exterior estimate.

### Beyond the finite exterior rectangle

Assume the finite-column estimate
\(\|H J^{-1} E t\|\le f\) in each system, and the reference product
bounds \(L_1,L_1^\sharp\) from §1, at the endpoint.
The [exterior checker](rt_exterior.py) treats finite columns separately.
For a scale \(\nu\) use
\[
 K_3=\mu_A K_1+2\nu^{-140}L_1,\qquad
 K_3^\sharp=\mu_A K_1^\sharp+\nu^{-140}L_1^\sharp .
\]
These bound \(A,A^\sharp\) by the support argument of §4. Write
\(m_s,n_s\), etc., for the cutoff limits. Define
\[
 M_1=\frac{4\mu_A r^{n_t-n_q+1}}{1-r^2},\quad
 M_2=\frac{4r^{n_q-n_s+1}}{\mu_A(1-r)},\quad
 M_3=2\frac{1+r}{1-r}
       \max\left(\frac2{m_q},\frac1{\mu_A(n_q-1)}\right).
\]
The inequalities \(q\le t-s+1\) on cutoff limits imply that
convolution by \(\omega_A\) has zero \(q,\bar t\) block. Regularized
division crossing this gap uses odd downward shifts of at least
\(n_t-n_q+1\), hence \(\|q A\bar t\|\le M_1\).
For \(sJ^{-1}\bar q\), time frequency is unchanged and each
crossing has radial shift at least \(n_q-n_s+1\).
Each entry has norm at most \(4/\mu_A\) by the two terms of
\(I-T_h\). Summing the geometric tail gives \(M_2\).
Finally, after \((I-T_h)\bar q\) either \(m\ge m_q\) or
\(n\ge n_q-2\), so the inverse diagonal in §1 followed by the
geometric series gives \(\|J^{-1}\bar q\|\le M_3\).

Split \(H J^{-1} A\bar t\) at \(q+\bar q\), and the second part
at the output \(s+\bar s\). Since \(H\bar s=\bar s\) and
\(E\bar t=A\bar t\), this gives the bound in RT (52c,d),
\[
 T_\nu=W(K_2 M_1+M_2 K_3)+M_3K_3,\qquad
 \|H J^{-1} E\|_\nu\le f_\nu=\max(T_\nu,\nu^{-6398}f).
\]
Use \(K_3^\sharp\) for the sharp system. The other term in the maximum
uses the fact that each finite input column in \(t\) has degree at most
6398 and output weights can only shrink. At \(\nu=1\) the two
\(T_\nu\) are below \(0.600\) and \(0.234\), respectively.
In §3 take \(e=L_w f_1\) for this block argument.

For the sharp constraint at scale \(\nu\), both inverse bounds
inflate by at most \(\nu^{-998}\) since the inverse is finite on
\(s\), with input degree at most \(249+749=998\), and the identity
outside. The homogeneous equation now yields
\[
 \|w\|_\nu\le \nu^{-998}
       (L p(\nu)+L_w f_\nu)\|w\|_\nu .
\]
The endpoint is checked numerically as a bound on the operator.
The proof of vanishing uses \(\nu=65535/65536\), where the norm of
\(w\) is known finite. With the original defect and norm hypotheses,
\(L_1=10.5,L_1^\sharp=8,L_2=2^{-25},L_3=2^{-294}\), and
\(f=5/8\) in each system, the primary image ratio is below 0.842,
the Lipschitz bound below 0.633, and the reduced sharp bound below
0.705. The looser printed RT scalar relaxations also pass. For their
specific sharp \(L_2^\sharp=2^{-25}\), use the stronger reference
bound \(\|\omega_B\|\le94\,2^{-32}\) before adding \(R\).

## 6. Replay and interface

From the repository root run

```sh
.venv/bin/python -B output/verification/reduced/rt_contraction.py
.venv/bin/python -B -m pytest -q tests/test_reduced_rt_contraction.py
```

Add `--anc tmp/rt-proof/anc` to use the uncompressed source tables.
Use `--write` to refresh the JSON. The full scans and comparisons
are integer or rational. Decimal upper bounds in the record are
rounded up after all comparisons.

For the full operator use the following interface with independently
certified bounds. Numerical inputs are integers, rational strings or
`fractions.Fraction` values.

```python
from output.verification.reduced import rt_contraction as rt

primary = rt.FullEstimate(weights, weighted_norm, defect, cutoff=(M, N))
sharp = rt.FullEstimate(sharp_weights, sharp_weighted_norm, sharp_defect,
                        cutoff=(M_sharp, N_sharp))
result = rt.full_defect(primary, sharp, l2=rt.BUDGET_B, l3=rt.BUDGET_RESIDUAL)
```

Here `weighted_norm` bounds the original domain norm of
\(V H^{-1}\), with the diagonal in the caller's normalization.
For example, if the weights are scaled from \((0.8,2.4,0.24,1)\)
to \((10/3,10,1,25/6)\), multiply the supplied weighted norm bound
by 0.24. The conjugated defect is unchanged. The optional keyword
`norm` bounds the plain norm of the finite block. The returned
`primary` contains `image_over_radius` and `lipschitz`, and
`sharp_reduced` contains `bound` and `weight_loss` as exact fractions.
Omitting the second estimate performs just the primary check.
Neither call reads the historical inverse tables.

For the paper's finite-block variant use
`bootstrap(Estimate(...), Estimate(...))`. Each estimate accepts
`weight`, `weighted_norm`, `defect`, `exterior`, and optionally
`norm`, `weighted_defect`, as defined in §5. In particular the
two `exterior` arguments are the respective finite-input bounds
for \(L_4\) and \(L_3^\sharp\), while `defect` here is the
unconjugated norm. Both interfaces raise an error if a required
scalar comparison fails. The operator hypotheses in each call must
be established by the caller.
