# Enclosing the trial trajectory defects

[Verifier](defects.py) · [129-slab certificate](defects.json) · [Tests](test_defects.py)

This calculation uses only the 645 raw candidate files under
**tmp/stage4-shape/lin**. It treats their generation as untrusted. There is
no input from the residual tables, numerical evolution, graph estimates or
previous checkers. Only the base and first variation are relevant. In
particular an accuracy statement about finite perturbations is unnecessary.

## Coordinates, polynomials and defects

On slab \(i=0,\dots,128\), write \(x=500\tau-2i-1\), with
\(-1\le x\le1\) and \(0\le y\le1\). Each JSON array gives the seven
candidate fields \(l,m,w,k,n,g,d\) in that order, with rows indexed by the
power of \(x\) and columns by \(T_j(2y-1)\). The denominator is \(2^{164}\).
A missing radial coefficient at the end of a row is zero.

For a raw integer coefficient \(a_q\) at amplitude \(q2^{-27}\),
\(q=-2,-1,0,1,2\), use
\[
 a_0/2^{164}+\varepsilon
 \frac{a_{-2}-8a_{-1}+8a_1-a_2}{12\cdot2^{137}},
 \qquad \varepsilon^2=0 .
\]
This defines a polynomial witness for the tangent in physical amplitude
units. The stencil is the exact derivative of the quartic interpolant.
Any discrepancy from the desired launch is charged at the initial face.
The dual product \( (a+\varepsilon b)(c+\varepsilon d)
=ac+\varepsilon(bc+ad) \) tests the differential of the constrained
equations along this candidate pair. All bounds on the tangent are
**unscaled**. A consumer using the \(2^{-14}\) norm must scale them once.

Let \(c=l(x,0)\), \(S=2ykgn^2\), \(Hf=2f+y f_y\) and
\(Bf=500 f_x+(y-1) f_y\). The raw constraints in differentiated form
and the two transport equations require the following eight defects to
vanish on an exact solution.
\[
\begin{array}{ll}
 K=(yk)_y-l, & W=lw-m,\\
 N=H(k^2n)-kw,& G=g_y-lS,\\
 \text{axis}=g(x,0)-1,& D=H(k^2d)-klS,\\
 L=Bl+cld,& M=Bm+m-cl^2n(S-3d).
\end{array}
\]
In particular, integrating the first constraint from 0 and dividing
by \(y\) gives the ordinary radial average. Applying
\(\int_0^1 t\,(\cdot)(ty)\,dt\) inverts \(H\) by the derivative of
\(t^2 f(ty)\), so a constant bound on its error incurs a factor \(1/2\)
in the averaged constraint. The metric error includes a separate
integration constant at the axis.

The two extra rows jL, jM compare the left face of each slab to the
preceding right face as full polynomials in \(y\). The zeroth predecessor
is \(l=1\) with zero variation, and \(m\) equal to the candidate initial
scalar. Hence jM and jMy are zero there. The launch calculation must
separately compare this initial \(m\) and its tangent with the true
background and prescribed direction. A suffix y denotes a full radial
derivative, including for the jumps. Each integer in the base and tangent
dictionaries is a ceiling in units \(10^{-70}\). The hashes identify
decompressed data in the order \(-2,-1,0,1,2\) and check adjacent joins.

## Exact product and error accounting

Put \(2y-1=(z+z^{-1})/2\). For \(|z|=1\), the absolute sum of the
bivariate Laurent coefficients dominates the sup norm and the sum is
submultiplicative. Store only the nonnegative radial half, counted twice
except at the center. The integer denominator \(U=3\cdot2^{222}\) exactly
represents both starting columns, including the division by two for
nonconstant Chebyshev terms. Track an integer error mass \(e\) so that
the full difference from the exact polynomial has coefficient sum at
most \(e/U\). This controls the whole polynomial, including discarded terms.

For two stored midpoint series with actual radial half-widths \(d,e'\),
shift each time row to start at radial exponent zero, then space the rows
by \(2(d+e')+1\). Ordinary univariate convolution places the product
center at offset \(d+e'\) in each block with no spill into a different
time power. Empty rows still occupy a full block. Removing zeros only
from the end of the entire packed vector preserves its indexing.

The default convolution uses CPython decimal integers. Write \(A,B\)
for the input integer masses. Zero input is handled separately. Choose
\(h=10^{\mathrm{digits}(AB)}\) and radix \(b=10h\).
Each signed input digit \(a_j\) is represented by the decimal block
\(h+a_j\), then subtract the integer whose every block is \(h\).
The resulting integer is exactly the evaluation of the signed digit
sequence at radix \(b\), most significant block first. Multiply those
integers and add the \(h\)-block vector of length \(n+m-1\). Every output
coefficient \(c_j\) satisfies \(|c_j|\le AB<h\), hence
\(0<h+c_j<2h<b\). Splitting into blocks and subtracting \(h\) recovers
each coefficient, including negative ones. If \(w\) is the decimal width
of \(h\), the precision and maximum exponent are both \(w(n+m+2)\).
These exceed the length of every operand and product. All decimal
signals, including rounding and inexactness, are trapped. The alternate
backend invokes FLINT integer polynomial multiplication on the same
two packed coefficient vectors. Neither backend interprets floating
point data. They share the bivariate encoding and error recurrences.

For input errors \(u/U,v/U\), the product error before rounding has
integer cost \(Av+Bu+uv\) at denominator \(U^2\). Pay the absolute
mass of each product coefficient omitted above time power 36 or radial
index 352. Divide retained integers by \(U\), rounding to nearest and
charging a full \(U\) per slot at denominator \(U^2\). The half-series
bounds count both sides, including a harmless double charge of the
constant term. Round the entire cost up on conversion back to denominator
\(U\). Addition adds radii. Multiplication by \(y\) uses the stencil
\((1,2,1)/4\) of mass one and charges one unit per rounded slot.

The derivative in \(y\) of \(2a_jT_j(2y-1)\) is
\(4j a_j U_{j-1}(2y-1)\), where the Chebyshev polynomial of the second
kind is the sum of the \(j\) Laurent modes with exponents
\(j-1,j-3,\ldots,1-j\). This gives the backward step
\(b_{j-1}=b_{j+1}+4j a_j\) and multiplies a remainder by at most
\(2D^2\) for the **full** degree \(D\). This degree is propagated through
all products, irrespective of clipping. Time differentiation is restricted
to exact input series. At \(x=\pm1\) or \(y=0\) the evaluation operator
is contractive for coefficient mass.

## Size and reproducibility

Both full computations produced identical 360,767-byte certificates with
SHA-256 `d60a4e808db86f458b1f7a10feb772dfee95cc99348558fd09b4ddd06b28e0a5`.
The standard-library run used CPython 3.12.16 with libmpdec 4.0.0,
site packages disabled, and ten workers. It took 143 seconds on this host.
The alternate FLINT run took 39 seconds with eight workers.

Maxima over all closed slabs, rounded upward, include the following.

| Defect | Base | Tangent |
|---|---:|---:|
| L | 5.454e-36 | 1.960e-27 |
| M | 2.119e-33 | 7.883e-27 |
| Ly | 1.568e-33 | 1.034e-26 |
| My | 5.863e-31 | 2.273e-24 |
| jL | 7.430e-40 | 1.546e-34 |
| jM | 2.734e-37 | 3.350e-31 |
| jLy | 2.098e-37 | 4.151e-31 |
| jMy | 7.893e-35 | 1.628e-28 |

Run at the repository root after restoring the raw proposals.

~~~bash
set -eu
p=review/trial-independent
out=$(mktemp -d)
.venv/bin/python -B -S "$p/defects.py" --workers 10 --output "$out/decimal.json"
cmp "$p/defects.json" "$out/decimal.json"
.venv/bin/python -B "$p/defects.py" --backend flint --workers 10 --output "$out/flint.json"
cmp "$out/flint.json" "$out/decimal.json"
.venv/bin/python -B -S "$p/test_defects.py"
~~~

The independent spot tests evaluate rational Taylor jets in physical
radius and amplitude by forward Chebyshev recurrence at \(x=-1,0,1\),
\(y=0,1/2,1\) on slabs 0, 1, 64 and 128. They expand the two \(H\)
constraints by the product rule, test all residuals and jumps and check
a deliberately shifted scalar. Additional tests cover signed integer
convolution and differentiation after truncation. The point tests are
diagnostic. Uniformity follows from the coefficient bounds above.
