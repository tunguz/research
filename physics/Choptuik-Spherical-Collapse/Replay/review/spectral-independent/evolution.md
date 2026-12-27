# A finite evolution certificate from two midpoint solutions

[Implementation](evolution.py) · [Panel tests](test_evolution.py) ·
[Run record](blocks.json) · [Separate probes](evolution_probe.py)

The inputs are the new temporal source polynomial and the scale interval
from the [independent turn calculation](../trial-independent/phase.md).
The choice of origin enters through the temporal polynomial. No further
shift is made here. This calculation reads no prior finite evolution,
spectral proposal matrix, Gram packet, trajectory or spectrum.

For each of 256 consecutive blocks the output contains a transition
enclosure, three upper observation Grams, two upper control Grams and
six upper bounds on **squared** local causal Hilbert–Schmidt norms.
These are unweighted. For a nonnegative damping factor one scales the
transition by the exact scalar exponential over the block. The original
Grams still dominate because the observations and controls acquire
pointwise weights of modulus at most one. The causal kernel acquires
the same kind of factor at each time pair. The mixed signed calculation
must use those Grams as ordered pairs before expanding its square.

## Differential equations

The anchor is coordinate 0 and coordinates 1 through 80 correspond to
normalized Legendre modes of the derivative. The energy split fixes
\[
 e_0=0,\quad e_j=\sqrt{2j-1},\quad
 D_{jj}=-\nu j,\qquad D_{ij}=-\nu e_i e_j\quad(i<j),
\]
with zero entries below the diagonal. Indeed the dilation preserves
polynomial degree and has leading multiplier \(-\nu j\) on degree
\(j\). Integration by parts gives
\(D+D^*=-\nu(K+ee^*)\) with \(K=\operatorname{diag}(0,1,\ldots,1)\),
which specifies all off-diagonal entries. In particular \(\|e\|^2=6400\).

Let \(h=2\pi/2048\), and let \(B(u)=\sum_{j=0}^5 B_j u^j\) be the
given dyadic polynomial on a panel, using elapsed time divided by
\(h\). In coordinates \(r=2u-1\) the ODE matrix is
\[
 H(r)=(h/2)\left[D+B((1+r)/2)\right].
\]
For the fundamental solution \(V\) in these coordinates, define
\(U(r)=V(r,0)\) and \(W(r)=V(0,r)^*\). They satisfy
\[
 U'=HU,\qquad W'=-H^*W,\qquad U(0)=W(0)=I.
\]
Thus \(V(1,-1)=U(1)W(-1)^*\). Both equations involve only left
multiplications. The adjoint equation uses the same physical time
orientation as the forward one.

The two polynomials computed through degree \(p=22\) have coefficients
\[
 A_0=I,\qquad A_{j+1}=\frac{1}{j+1}
   \sum_{k=0}^{\min(5,j)}G_k A_{j-k},
\]
where \(G=H\) or \(-H^*\). Write \(b_k=\|H_k\|_F\).
The uniform operator error of either polynomial on the panel is at most
\[
 E_A=\frac{\sum_k b_k\sum_{j=p-k}^p\|A_j\|_F}
                {p+1-\sum_k b_k}.
\]
For the proof apply the recurrence to all orders from \(p+1\) through
any finite upper index. The denominator of each recurrence is at
least \(p+1\), and the terms with input order above \(p\) cost at
most \(\sum b_k\) times the same tail sum after clearing this factor.
The implementation checks strict positivity of the denominator.
Taking the limit gives the displayed estimate. An entrywise symmetric
interval of radius \(E_A\) is added to each endpoint evaluation.

## Integrating every polynomial term

Use the three coordinate projections \(P_i\) onto degrees 0–48,
49–64, and 65–80. For an input channel \(J=I\) or \(e\), the
panel Grams for observation and control are
\[
 \begin{aligned}
 O_i &= W(-1)\left[\tfrac h2\int_{-1}^1 U^*P_i U\,dr\right]W(-1)^*,\\
 C_J &= U(1)\left[\tfrac h2\int_{-1}^1 W^*JJ^* W\,dr\right]U(1)^*.
 \end{aligned}
\]
For each of the two Taylor polynomials use the ordinary Legendre basis
on \([-1,1]\). Rodrigues' identity and integration by parts give
\[
 \widehat A_l=\sum_{k\ge l,\ k-l\text{ even}}
        \frac{(2l+1)k!}{(k-l)!!(k+l+1)!!}A_k .
\]
The bracket for the polynomial becomes
\(h\sum_l \widehat A_l^* R \widehat A_l/(2l+1)\), where
\(R=P_i\) or \(JJ^*\). For \(S=\sum_j\|A_j\|_F\), expansion of
the quadratic product bounds the bracket error in operator norm by
\(h\|R\|E_A(2S+E_A)\). Add this quantity times the identity before
the endpoint congruence. The resulting matrices inside the Arb entry
intervals are upper bounds in positive-semidefinite order. Subtracting
twice the correction gives corresponding lower bounds. Independently
selecting arbitrary entries from those intervals need not preserve the
order or symmetry.

## The direct causal kernel

Let \(s,t\) be physical times in \([0,h]\), and now use \(V(t,s)\)
with these arguments. By dissipativity of \(D\) and the bound
\(\beta=\sum_j\|B_j\|_F\), one has
\(\|V(t,s)\|\le \exp(\beta(t-s))\) for \(t\ge s\).
The integral of its squared upper bound over the causal triangle is
bounded by
\[
 T=h^2(2+e^{2\beta h})/6,
\]
using the secant line of the exponential over \([0,h]\). Hence the
bulk causal square for a projection of rank \(d\) is at most \(dT\)
and the trace causal square is at most \(6400T\).

A second trace bound follows by differentiating in the earlier time,
with \(A=D+B\),
\[
 \partial_s(V(t,s)V(t,s)^*)=-V(t,s)(A(s)+A(s)^*)V(t,s)^*
 \succeq \nu Vee^*V^*-2\beta VV^*.
\]
Integrate in \(s\) up to \(t\), compress by \(P_i\), take traces
and integrate in \(t\). This bounds the trace-control causal square
by \((hd-\operatorname{tr}O_i+2\beta dT)/\nu\) using the lower
observation Gram. Take the smaller of the two valid upper bounds.

Pairs of adjacent intervals combine by the semigroup property, with
earlier tuple \((F,O,C,H)\) and later tuple \((G,P,L,K')\).
The combined transition is \(GF\), and the Grams are
\(O+F^*PF\) and \(L+GCG^*\). The causal square gets the two
within-interval costs plus \(\operatorname{tr}(PC)\) for the
off-diagonal rectangle. Monotonicity in each positive factor justifies
the use of the upper Grams. Three such levels make each eight-panel
block.

## Replay and verification boundary

Run from the repository root after generating the new temporal data.

~~~sh
.venv/bin/python -B review/spectral-independent/evolution.py --workers 12
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/spectral-independent/test_evolution.py
.venv/bin/python -B review/spectral-independent/evolution_probe.py --workers 8
~~~

The calculation uses python-flint and Arb at 144 bits. The numerical
input arrives as finite binary64 values converted by NumPy to Python
floats and then exactly into Arb. The block binary uses units
\(2^{-128}\), an 18-byte signed center rounded down and an 8-byte
unsigned radius rounded up plus one unit. Both fields are little-endian
with checked range. The metadata file records the ordered binary digest,
the temporal input digest, scale ball as dyadic mantissa/exponent pairs
and the maximum Taylor tail rounded up in units of \(2^{-140}\).
The digest identifies a computation. Rebuilding the blocks verifies the
inequalities.

The optional [probe script](evolution_probe.py) takes a separate
208-bit route through each block. Each binary64 source coefficient is
checked against the integer lattice of step \(2^{-42}\). A signed
input vector is integrated from the left edge of each panel, and a
different dual vector from the right edge in reversed time. The
reversed coefficient of power \(l\) is
\((-1)^l\sum_{k\ge l}\binom{k}{l}H_k^*\) for the forward
elapsed-time polynomial on \([0,1]\). For the degree-34 approximate
solution \(Y\), the error is bounded by
\[
 \exp(\sum\|H_k\|_F)\sum_{k\ge34}\|(HY)_k\|_2/(k+1)
\]
by integrating the polynomial ODE defect. The Gram probes use direct
monomial moments \(1/(i+j+1)\) and the uniform solution error.
They check agreement of both endpoint actions and look for
contradictions to the one-sided Gram bounds. One direction per block
does not certify a matrix inequality. The complete certificate comes
from the matrix calculation above.

The differential equation, the RT correction theorem, the temporal
source comparison and the later spectral argument are separate inputs
or obligations. The local certificate controls only the specified
finite polynomial dynamics.

## Recorded run

Across all 2,048 panels, the larger of the two midpoint Taylor tails
never exceeded \(6950\cdot2^{-140}<5\cdot10^{-39}\).
[Additional probes](evolution_probe.json) passed for both directions
of all 256 blocks. On those probes the largest local defect-based
solution error was at most \(23308\cdot2^{-200}\). The largest
absolute difference between the directly integrated quadratic form and
the corresponding stored upper Gram evaluation, including the interval
radii, was at most \(784855243\cdot2^{-140}<6\cdot10^{-34}\).
All 12 analytic and input tests passed.
