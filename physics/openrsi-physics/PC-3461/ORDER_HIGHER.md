# Threshold certificates from the Jacobi trial space

Use the order convention, angular constant and endpoint
normalization of [the order-two theorem](ORDER_TWO.md). The
polynomial reduction below holds uniformly in the even order.
The remaining matrix sign is proved for the finite list in §3.

**Theorem.** At each order \(n\) in that list,
\[
                    K_{n-1}<M_{n-1}<K_n=M_n<K_{n+1}.
\]
The unique maximizer on the order-\(n\) space with resonances
is the homogeneous seed. Every \(K\in(0,K_n)\) and no other level
occurs on its non-affine locus. For some \(\delta_n>0\) the entire
order-\(n\) space over \(K\ge K_n-\delta_n\) is a single closed disk
with one critical point. Its levels below \(K_n\) in the disk are
circles with two affine resonances and the same signed counts as in
[the order-two table](ORDER_TWO.md#6-consequences-for-the-first-three-orders).

## 1. The reduction for arbitrary even degree

Fix even \(n\ge4\). Write
\[
 \lambda_i=i(i+7),\quad \mu=\lambda_n,\quad
 b=\frac{10}{3\mu+28},\quad m=\frac{1-b}3,\quad
 L=2(1-m),\quad J=2(1-2m),\quad K_n=m^3 L^2 J .
\]
Use exactly \(H,X,t,d,w,z,u,v,e,E_p\) from
[the order-two argument, §1](ORDER_TWO.md#1-a-common-phase-coordinate)
with these new seed constants and suppose \(K\ge K_n\).
The change of variables (2) holds unchanged. Consider any mode with
at most \(n\) nodes.

Use the trial space \(f=td^2\sum a_i p_i\) for
\(p_i=P_i^{(3,3)}(X)\), ordering the degrees as \(n,0,1,\ldots,n-1\).
Since \((d^4p_i')'=-\lambda_i d^3p_i\), the integrated matrix (5)
is unchanged. The lower and mixed entries use
\(\Delta=b(\mu-\kappa)-z(4+\kappa)\) in the same shift by \(I_p\),
since \(16m-2=b(\mu+4)\). For the top entry take \(p=p_n\) and
\[
 \begin{aligned}
 S&=d^3p^2,\qquad N=m(16S+3C),\\
 C&=d^3\big[(\mu d+4)p^2-7Xd pp'+d^2(p')^2\big],\\
 Z_0&=\tfrac12 d^3\big[\mu X p^2+(1-7X^2)pp'+Xd(p')^2\big].
 \end{aligned}
\]
Differentiation with \(dp''=8Xp'-\mu p\) gives
\[
 C'+XC/d=10d^2d'p^2+d^3pp',\qquad
                (d Z_0)'=C-(\mu+4)S .
\]
Thus adding \(\mathscr D(H C w-z d Z_0)\) gives (6) exactly,
with \(p_n\) in place of \(p_2\).

The even polynomials \(A,B\) of degree at most \(2n+6\) are fixed
by the same adjoint equations
\[
 b(dA')'=(2m-L)A+(2m+L-J)B-N,\qquad
 b(dB')'=L A-(L+2J)B.
\]
Indeed at each even power \(i\) descending from \(2n+6\) the two
coefficients have a system with eigenvalues
\(b[i(i+1)-2]\) and \(b[i(i+1)-(\mu+12)]\). These are both nonzero,
since \(\mu+12=(n+3)(n+4)\) with \(n+3\) odd. Thus for this
step there is no order cutoff.

A uniform sign identity useful for the adjoint is obtained with
\[
 C_-=C-S/2,\qquad
 T=d^2\left[(dp'-7Xp/2)^2+
                   (\mu d+21-49X^2/4)p^2\right].
\]
Direct differentiation gives \(C_-'=-XT\),
\(d T=C_-+35 S/2\), and \((d C_-)'=-X N/m\).
Since \(p,p'\) cannot vanish simultaneously in the interior,
\(T>0\) there. Thus \(C_->0\) in the interior by its endpoint
values and \(N=m(3C_-+35S/2)>0\) there as well. In fact
\(A_* = A+2mB/L\) satisfies
\[
 b[(d A_*')'+2 A_*]=-N,\quad
 b(A_*-X A_*')=-m C_-,\quad b A_*''=-m T.
\]
The second identity follows by differentiating after multiplication
by \(d\) and using the boundary values. In particular \(A_*\) is
strictly negative and strictly concave in the interior.

## 2. Uniform construction of the boxes

An entry of the table uses \(a\le H/b\le53/50\).
By [the mean and phase bounds](ORDER_PHASE.md) the upper estimate
uses only \(K\ge K_n\) and the lower one follows provided
\[
 \left(\frac{157/50}{(22/10)(n+1)+45/16+61/20+8/5}\right)^2>ab .
\]
Indeed the length bound (4) there applies for any count up to \(n\)
as \(K\ge K_n\ge K_2\). The maximum test in the order-two proof yields
\(w^2\le C_0/(1-1/(4C_0))\) for \(C_0=1+2/(ab)\), and
\(e<1/m-1\).

For the stronger bound on \(v\), set
\[
 c_*=\tfrac{51}{10}b,\quad \rho=\tfrac65 b,\quad
 R_0=m^3L\sum_{i=0}^6 c_*^i/i!,\qquad K_*=\tfrac{32}{729}.
\]
It suffices to check
\[
 \begin{gathered}
 K_n>K_*(1-\rho^2)^3,\qquad R_0>\tfrac4{81}(1+\rho)^2,\\
 (6G-4)G^3+R_0+K_nG^6/R_0^2>0\qquad(0\le G\le1).
 \end{gathered}
\]
For the last inequality the driver checks positivity at zero
and counts roots on the closed interval by exact polynomial arithmetic.
Indeed at a maximum of \(R=G^2 P\), the
[maximum bound argument](ORDER_LENGTH.md) gives
\[
 0\ge 6G-4+R/G^3+K G^3/R^2
       \ge 6G-4+\frac{2(K/K_*)^{1/3}}{3G}.
\]
Hence \(|3G-1|<\rho\). The minimizer \((2K)^{1/3}G^2\) in \(R\)
is less than \(4(1+\rho)^2/81\) since \(K<K_*\).
At \(R_0\) the expression is already positive, so \(R<R_0\)
at this maximum. It follows that \(v<c_*-2u\) throughout.

## 3. Interval checks

The following table records all orders certified here. The phase
column gives the three cut points in \(H/b\), including both
endpoints. The column \(q\) gives the number of Chebyshev terms
per polynomial.

| \(n\) | Phase cuts | \(\lvert w\rvert\) bound | \(e\) upper bound | \(q\) | Integer data | Box visits |
|---:|---|---:|---:|---:|---|---:|
| 4 | 0.45, 0.65, 1.06 | 10 | 2.21 | 5 | [coefficients](order_4_coefficients.txt) | 529308 |

Run [the exact driver](verify_order_higher.py) with SymPy and a
C++17 compiler as in [the order-two verification](ORDER_TWO.md).
This builds and runs [the interval check](verify_order_higher.cpp)
in a fresh temporary directory.

~~~sh
python3 -B verify_order_phase.py
python3 -B verify_order_higher.py 4
~~~

Here are the full changes to the certificate in
[ORDER_TWO.md, §§3–5](ORDER_TWO.md).

1. Use the constants and polynomials in §1. Equation (7) uses
   \(c_*\) in place of \(16/25\). The strict signs \(g,l,j>0\)
   are still verified by the interval program.
2. For each of the two successive phase bands there is a block
   of integers. Divide every entry by \(10^8\). Read the lower
   triangle in row order in the specified degree ordering. Use
   \(\alpha,\beta,r,c\) for the first diagonal, \(\eta_i,r,\alpha,
   \beta,c\) for every remaining diagonal and \(r,c\) for every
   mixed entry. The weights are single numbers and each polynomial
   uses one line of \(q\) coefficients with the same parity rules.
   Adjust \(\beta(1)\) and scale \(r,c\) as in §4 there, replacing
   the distinguished degree two throughout by \(n\).
3. As before, the first band uses the two endpoint tests by
   affinity before minimizing in \(v\). The last band uses the
   full \(z\) interval. Use 256 initial slabs in \(X\).
   The Bernstein control matrices are of size \(n+1\).
   The second test for the last band lifts to size \(n+3\), with
   variables \(w a_n,z a_n,e a_n,a_0,\ldots,a_{n-1}\).
   The driver checks the necessary vanishing orders of each
   polynomial entry. In either size the interval check works
   through successive Schur complements from the last variable,
   at each stage lowering diagonals to their interval lower
   endpoints and requiring strict positive pivots. Each lowering
   subtracts a nonnegative diagonal matrix. The arithmetic,
   logarithm series and remainder bounds are the same as at order
   two. Every split is checked on both closed children.

Thus the pointwise corrected form is nonnegative, with strict
positivity for a nonzero trial vector unless every lower coefficient
vanishes and \(w=z=e=0\). Choose the polynomial of degree equal
to the number of interior nodes vanishing at precisely those nodes.
Equation (4) in the order-two proof then forces equality, so the
node count must be \(n\), and \(G=m,\ Q=b(1-x^2),\ P=mL,\ K=K_n\).

## 4. Passage to global bounds and counts

[Compactness](COMPACTNESS.md) implies \(M_{n-1}<K_n\) from the
strict exclusion of all smaller orders. The
[odd-order transverse sign](AFFINE_SIGN.md) gives \(M_{n-1}>K_{n-1}\).
At order \(n\) all lower levels occur by the
[fixed-level continuation theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Compactness and uniqueness of the maximizer force every profile
of order \(n\) sufficiently near \(K_n\) into the
[local bifurcation chart](BIFURCATION.md).
The [even-order Hessian](EVEN_ORDERS.md) and the fixed-ratio sign
then give the same disk, circles and counts by the argument of
[ORDER_TWO.md, §6](ORDER_TWO.md#6-consequences-for-the-first-three-orders).
These conclusions concern the listed orders. The polynomial
identities by themselves do not show matrix positivity at every
even order.
