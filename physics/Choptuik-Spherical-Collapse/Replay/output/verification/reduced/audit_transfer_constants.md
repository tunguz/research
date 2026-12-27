# Independent phase interpolation bounds

From the repository root with Python 3.10 or later run

~~~sh
python3 -B -S output/verification/reduced/audit_transfer_constants.py
~~~

The [checker](audit_transfer_constants.py) reads no files. It generates
rational candidates, then proves every inequality by a second argument
using integer arithmetic. No special polynomial library is needed.

## Bounds needed in the transfer

Let \(x\in[-1,1]\), \(x_i=i/4\) for \(-4\le i\le4\), and let \(L_i\)
denote the Lagrange cardinal polynomials. Write \(s=(1+x)/2\),
\(s_i=(1+x_i)/2\). For \(i>-4\), the shortened cardinal polynomial
\(J_i\) on the eight nodes excluding \(-1\) satisfies
\(s J_i(x)=s_i L_i(x)\). Both sides are polynomials of degree at most
eight agreeing at all nine nodes, including \(-1\).

The checker certifies
\[
\begin{aligned}
\sum_i |L_i(x)| &\le \Lambda = 649653219527/59190018048,\\
\sum_{i>-4}|J_i(x)| &\le D = 255,\\
\left|x^k-\sum_i x_i^k L_i(x)\right| &\le E_k,\qquad 0\le k\le65.
\end{aligned}
\]
The first nine \(E_k\) vanish and the largest is \(E_{65}<0.588\).
For any normed-space-valued polynomial \(R\) of degree at most 65,
subtracting its interpolant term by term gives
\[
 \|R(x)\|\le\Lambda\max_i v_i+\sum_{k=9}^{65} E_k m_k
\]
when \(v_i\ge\|R(x_i)\|\) and \(m_k\ge\|[x^k]R\|\).
For a separated constant and linear estimate, bound the interpolated
term instead by \(\Lambda v_{-4}+sD\max_{i>-4}v_i/s_i\).
The alias contribution stays in the constant part. There is no
division by \(s\) at the left endpoint.

## Candidate generation

Put \(U=(1-x)/2\), \(V=(1+x)/2\). For a grid \(a,\ldots,4\) of degree
\(d=4-a\), the homogeneous form of the \(i\)th cardinal times \(d!\) is
\[
 (-1)^{4-i}\binom{d}{i-a}
 \prod_{j\ne i}\big((-4-j)U+(4-j)V\big).
\]
For the alias difference in degree \(k\) use the monomial
\((V-U)^k\), homogenizing the interpolant by \((U+V)^{k-8}\).
Dividing the ordinary form coefficient at \(U^{d-r}V^r\) by
\(\binom d r\) gives Bernstein control values. Applying six successive
midpoint subdivisions to the control values yields candidate envelopes
on 64 cells. All denominators are cleared before the subdivisions.

## Independent proof by secants

The verifier separately builds ordinary power coefficients of
\(\prod_{j\ne i}(4x-j)/(i-j)\), checks all Kronecker identities, and
constructs the 66 alias polynomials anew. It checks the degree at most
eight identities coefficient by coefficient. For each remaining
family \(p_i\) of integer numerators with common denominator \(q\), set
\[
 C=\sum_{i,j}\binom{j}{2}|[x^j]p_i|.
\]
This majorizes \(\frac12\sum_i\|p_i''\|_\infty\) on \([-1,1]\).
On any closed interval \([a,b]\) of width \(h\), the error of linear
interpolation of \(p_i\) is at most
\(\|p_i''\|_\infty (x-a)(b-x)/2\) by Rolle's theorem. The triangle
inequality applied to the convex combination of endpoint vectors gives
\[
 \sum_i |p_i(x)| \le
 \max_{t\in\{a,b\}}\sum_i |p_i(t)|+C h^2/4.
\]
Starting at the quarter-grid intervals, bisect until this upper
bound is at most \(q\) times the proposed constant. Endpoints are
evaluated as integers after multiplying by \(2^{md}\) on a cell
of width \(2^{-m}\) for polynomials of degree at most \(d\).
An endpoint violation or an unresolved interval at depth 32 fails
the check.

For the shortened grid, on \([-1,-3/4]\) each distance to a grid point
is nonincreasing, so the absolute product for every cardinal is largest
at \(-1\). The exact endpoint sum is 255. This one interval is covered
directly. The secant proof accepts 6,220 closed intervals across the
other checks, with largest depth 13. Thus even an error in generating
Bernstein candidates could not by itself validate an undercharge.
