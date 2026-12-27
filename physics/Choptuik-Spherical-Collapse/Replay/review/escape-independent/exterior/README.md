# Exterior enclosures on both branches

From the repository root run

```
.venv/bin/python -B review/escape-independent/exterior/verify.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/escape-independent/exterior
```

The first command recomputes and compares the complete JSON. Add
`--write` to replace that JSON. It reads only the pinned independent
Stage 2 spectral certificate for the period, chart parameter and exponent,
and the raw dyadic periodic polynomial. The latter has no trusted error
bounds. Neither the old exterior ledger nor its code supplies inputs.
The arithmetic uses Python arbitrary precision integers, SymPy rational
polynomials, FLINT integer multiplication and Arb balls. JSON upper bounds
are rounded upwards by integer division of the dyadic upper endpoint.

The result is conditional. In particular, match the face and strip
premises in `certificate.json` with the independent edge and flow
calculations, including physical errors on the prelaunch edge. Supply the
taper, regularity, matching, same-generator trapping and weak cut on the
core separately. The limiting arguments for one member at a time,
continuation, causal identification and smooth gluing are analytic
obligations. This calculation alone establishes neither the spacetime
theorem nor existence of a trapped surface.

## Joint barrier

The equations and variable conventions are in
[negative exterior §§1–2](../../../output/verification/reduced/negative_exterior.md).
In log radius let \(f=e^{-5x/2}\), \(W=Q_b,n=q_b\). At first contact of
\((Q-fW)/(1-f)\) with \(M=.35\), reflection handles a negative contact.
Writing \(z=e^{-x/4}\), radial integration gives
\(q=z^4 n+2(z^4-z^{10})W/3+(1-z^4-2(z^4-z^{10})/3)p\),
where \(|p|\le M\). This convex combination ensures \(2q^2<1/4\).
Scalar comparison with the constant sources \(c_i=i/4\) therefore
bounds the local metric and lapse ratio by the two endpoints
\[
 D_i=1+k_b+(c_i-k_b)z^{4+i},\quad K_i=(1+c_i)(1+k_b)/D_i-1,
 \qquad X_i=z^{4-i}D_i/(1+c_i).
\]
For \(F(k,Q,q)=(2k-1)Q+2(1+k)q^3-3kq\), the contact numerator is
\[
 H(K,X)=X F(K,fW+(1-f)M,q)-f[F(k_b,W,n)+5(1-X)(M-W)/2].
\]
It is separately affine in the two enclosed quantities. The four exact
polynomials \(D_i H(K_i,X_j)/[(1-z)z^{4-j}]\) divide without remainder.
`contact.py` converts each to tensor Bernstein form using an integer
matrix. In degree \(d\), ordinate \(j\) of a power \(x^i\) is the mean
product of \(i\) draws without replacement from \(d-j\) left endpoints
and \(j\) right endpoints. This follows by conditioning \(d\)
independent endpoint choices on their number of right endpoints.
The box maximum is bounded by the largest of these normalized ordinates.
We use all eight joint strips, both signs of \(n\), four intervals of
\(p\) and both halves of \(z\). Every one of 3,391,488 ordinates is below
\(-.001\). The transport derivative at contact is \(H/(1-f)\). At
\(z=1\), \(D_i\le5/4\) and \((1-z)/(1-f)\to1/10\), giving upper limit
\(-1/12500\). This covers the edge contact as well as every finite
interior point. One still needs strict initial entry and every strip
touched by the edge enclosure.

## Periodic trial and positive launch

`spectral.py` uses the last four fields of the 5 × 61 × 69 integer
proposal. The coordinates are \(T_i(1-x/4)\) and real Fourier modes in
\(\pi s/T\), with coefficients scaled by \(2^{-64}\). Replace cosines
and sines by their exponential pairs on each circle. At product order
\(m\le5\) store the coefficient of \((i,j)\) at integer polynomial
index \(i+60m+601(j+34m)\), denominator \(2^{68m}\). Since
\(120m<601\), convolution is exact and has no collisions. Differentiate
radially before transfer, and multiply the temporal derivative by a
dyadic frequency, charging the full discrepancy against the absolute
derivative sum. The absolute sums bound the residuals of
\[
 q_x+q-Q,\quad k_x-(1+k)(2q^2-k),\quad a_x-(k-1)a,
 \quad Q_s+(1-a)Q_x-aF.
\]
The radial errors are below \(1.02\cdot10^{-11}\), transport below
\(5.1\cdot10^{-12}\). Sign parity extends the half-period grid. In each
angular variable a chord of length \(h\) costs \(h^2/8\) times the
second absolute moment. Positive trial \(k,a\) follow by integrating
their scalar equations to a putative first zero using the face bounds,
global field bounds and residuals.

The comparison variables are \(w=|\Delta Q|,z=|\Delta q|\) and
\(P=|\Delta\log(1+k)|+|\Delta a|/(1.1a)\).
Use [the differential inequalities](../../../output/verification/reduced/exterior_proof.md)
§3 with [the shorter travel estimate](../../../output/verification/reduced/window_mass.md)
§§1–2. In particular the initial slope allowance is
\(1.901>(.35+.202)5/2+.52\), and the exact period integral of
\(1-k_b\) for the critical metric is \(2\pi\nu\). Integrating the
coarser lapse bound directly from 1 to \(\log(3000 V)\) after
twelve periods gives travel time below 68.677, less than 40 periods.
For each logarithmic cell, intersect all touching angular ranges,
substitute the prefix bounds for \(z,P\) into the inequality for \(w\)
and solve the scalar inequality. The denominator exceeds .9998 and
the prefix stays below .00035, inside the .001 bootstrap. The endpoint
update of \(z\) retains its linear damping.

At radius 8 take the first temporal harmonic directly from the endpoint
series. On the continuation with \(|Q|\le.003\), \(k\le k_8^+\),
\(a\le a_8^+e^{-(1-k_8^+)(x-8)}\), the integrated source and phase
shift cost at most
\((.0031+.0047)a_8^+/[(1-k_8^+)(1-a_8^+)]\).
Adding the other harmonics and endpoint error yields defect
below .00031, closing the continuation. At radius 3000 the bound
\(d\ge1-k_8^+e^8/3000-2(.003)^2\) gives initial cylinder energy
\(q^2-\log d/2<.00018\).

## Cylinder and end

`mass.py` checks the near and far barriers, clipping, moving range
and both incident integrals in [window mass §§3–4](../../../output/verification/reduced/window_mass.md).
The near and far metric splits are evaluated independently. The far metric
split occurs at \(10^9\) and the source split at \(F=.0005/x\).
For the moving boundary \((1+1.5s)^{.54}\) the code verifies the
weighted field and metric caps and positivity of all tail exponents.
The response uses [the projection argument](../../../output/verification/reduced/exterior_transfer.md)
§§3–5. Solve the two norm inequalities
\(P\le C_I I+C_W W, W\le U+2P\), then bound
\(2R_1 W^2+2R_2 WP-U^2\) by completing the square in \(U\).
The remaining coefficient of \(I^2\) is below .722. With the early
integral \(E\) and late pairing \(B\), the first-contact bound is
\((\sqrt{D_0}+E)^2+B\), strictly below .011. The unrounded older
launch allowance gives .009562 and the refined allowance gives
.009279. Monotonicity and the fixed-member limit from §6 then give
the respective conditional upper coefficients 558507 and 542124
in units \(R_0p^\gamma\).

`end.py` checks 29 symbolic identities including the virial and
projection identities, shifted dispersion barrier, null constraints,
warped-sphere Ricci terms and spacelike data. It uses
[spacelike end §§1–6](../../../output/verification/reduced/spacelike_end.md)
with \(V\ge1024D\) in the original radius units, separate from the
launch label. Radius \(1/4\) is taken in the maximum norm after
dividing the wave and mass by \(D\). The reciprocal of a quantity
with Lipschitz constant \(L\) and floor \(b\) costs \((1/b,L/b^2)\).
Since \(\int_0^\infty(v+s)^{-3}ds=1/(2v^2)\), the integrated wave
derivative coefficient is at most \(j<28\). The four map components
have displacement below .027 and Lipschitz constant below .171.
Choosing the short trace with \(\|F_b'\|_2\le2^{-12}\), the flux
bound in units of \(D\) is
\((2^{-12}+j/(\sqrt3\,1024^{3/2}))^2<5.28\cdot10^{-7}\).
This last conclusion also uses the analytic trace continuation and
ADM identification.
