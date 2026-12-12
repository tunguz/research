# A pure qubit test shared by all words in the coherent plane

Work in the perpendicular type-3 profile with $v$ the repeated marginal eigenray of eigenvalue $5/21$. Scale the marginal by 21. On $P=\operatorname{span}(u,w)$ its block $C$ has eigenvalues 6 and 10, and $D=\det G=300$. Refine the fifth POVM into rank-one effects $p_f ff^*$ of positive weight. For every outcome let $s=\|P f\|^2$ and $V=|v^*f|^2$. An outcome with $s=0$ is already excluded because it is $v$. Put $g=P f/\sqrt{s}$, $b=V/s$, and write $gg^*=(I+F\cdot\sigma)/2$. The Pauli $z$ matrix is $\operatorname{diag}(-1,1)$ in $(u,w)$ order, so north is $w$. The real vector $F$ has length exactly one. Under the probability weights $p_f s/2$, fifth-measurement completeness gives
$$
                   \mathbb E F=0,\qquad \mathbb E b=1/2 .
$$
These follow by compressing $\sum_f p_f ff^*=I$ to the plane and to its complementary line. [Rank-one refinement and marked $v$](../../round29/fifth/PROOF.md)

Use a Hermitian witness $H=n\cdot\sigma-tI$ on $P$ and extend by zero on $v$. Take the ray $u$ in both bases through $u$, which is allowed when $n_z\ge t$. From each companion qubit basis in $P$, with unoriented Bloch axis $m$, one can select a companion with nonnegative perpendicular compression when $|n\cdot m|\ge t$. This word can differ from witness to witness. For $T=\operatorname{tr}(CH)<0$ and $|t|<\|n\|$, the fifth-ray determinant inequality is
$$
        b\ \ge\ g^* M g,\qquad
        M=\frac{T C H C}{300(\|n\|^2-t^2)} .
$$
All such bounds hold at the same fifth outcome. A single witness with $\operatorname{tr}M/2>1/2$ excludes by averaging. A collection of witnesses excludes if, for a fixed real vector $d_*$, every unit $F$ has at least one witness with
$$
            g^*Mg>1/2+d_*\cdot F .
$$
The witnesses may vary with $F$, and the affine lower bound averages to exactly $1/2$. Keeping $F$ on the sphere allows a collection to exclude even when each witness has mean at most $1/2$. [Individual determinant inequality](../../round23/planar/PROOF.md)

## Rational interval and polytope checks

Write $q=\sqrt{p/(1-p)}$ where $p$ is the squared overlap of the larger block eigenray with $u$. Rephase so the off-diagonal entry of $C$ is real nonnegative. Then
$$
 C=8I+d\cdot\sigma,\qquad
 d=(4q/(1+q^2),0,2(1-q^2)/(1+q^2)).
$$
In particular $q=0$ gives $C=\operatorname{diag}(6,10)$. Direct multiplication, or Cayley–Hamilton in dimension two, gives
$$
 T=2(d\cdot n-8t),\qquad
 TCHC=(8T^2+60tT)I+(60Tn+T^2 d)\cdot\sigma .
$$
For one rational $q$ interval in $[0,1]$, the two nonzero components of $d$ are monotone. The checker bounds $T$ by evaluating the signed endpoint terms and requires its upper endpoint to be strictly negative. The scalar and all three vector coefficients are then bounded by rational interval operations. Using each vector interval's midpoint and subtracting the Euclidean norm of the three half-widths from the scalar lower bound gives a single affine lower bound $c+a\cdot F$ for every unit $F$ and every $q$ in the interval. An integer square root rounded up is used before division by $300(\|n\|^2-t^2)$.

For a collection of witnesses, a fifth ray missing every strict test would belong to the rational polytope
$$
          (a_j-d_*)\cdot F\le 1/2-c_j\qquad\text{for every }j ,
          \qquad -1\le F_i\le1 .
$$
The dynamic cube-face verifier also uses $b\ge 0$, which supplies the additional half-space $-d_*\cdot F\le 1/2$ for any fifth ray that misses the strict test. This bounded polytope is empty or is the convex hull of its vertices, including if it has lower dimension. Every vertex is the intersection of at least three linearly independent active planes. The checker enumerates every triple by Cramer's rule with exact integers. It tests membership for every candidate vertex whose squared norm is at least one. If none is feasible, convexity puts the whole polytope strictly inside the unit ball. The procedure permits empty or lower-dimensional polytopes and is valid for every finite fifth POVM and every finite Bob measurement family. [Exact fifth-ray checker](fifth.py)

### Uniform supports with one positive polynomial denominator

The [integer coefficient checker](../cover/bounds.py) also computes uniform supports without bounding each factor separately. For a closed interval $L/R\le q\le H/R$, substitute $q=(L+Hz)/(R+Rz)$ with $z\ge0$. The limit at infinity includes the upper endpoint. Set
$$
 B=R+Rz,\quad J=L+Hz,\quad U=B^2+J^2,\quad X=4BJ,\quad Z=2(B^2-J^2),
 \quad A=2(n_xX+n_zZ)-16tU.
$$
Then $d=(X,0,Z)/U$ and $T=A/U$. Requiring all three coefficients of $A$ strictly negative proves $T<0$, including the endpoints. Set $D=300(\|n\|^2-t^2)>0$. With common denominator $DU^3$, the scalar coefficient of $M$ has numerator $8A^2U+60tAU^2$. Its vector coefficient has numerator $60n AU^2+A^2(X,0,Z)$. All seven coefficients $h_k$ of $DU^3$ are strictly positive. Divide each scalar and vector numerator coefficient of $z^k$ by $h_k$ to obtain $(s_k,v_k)$. The scalar/vector tuple at $z$ is a convex combination of these seven tuples with weights $h_k z^k/(DU^3)$, including both endpoint limits.

If every $s_k>1/2$, the integral of this witness over any fifth ensemble gives a contradiction. Otherwise choose an integer vector $m$ at scale $S=16384$ and an integer $c$ no larger than $S(s_k-1/2)-\|Sv_k-m\|$ for every $k$. Then $g^*Mg-1/2\ge(c+m\cdot F)/S$ holds for every unit $F$ and throughout the tilt interval. The checker uses the midpoint of rational coordinate ranges rounded to integers for $m$, and computes each radius with an upward-rounded integer square root before dividing by $h_k$.

### Dependence on the repeated eigenvalue

Hold the coherent block fixed at eigenvalues 6 and 10, and let the repeated eigenvalue be $b_v$ in the same units. Then $T$ and $CHC$ stay fixed and $D=60b_v$. Every pointwise affine bound for $M$ at $b_v=5$ scales by $5/b_v$. A strict lower bound $1/2+d_*\cdot F$ therefore gives an ensemble lower mean strictly greater than $5/(2b_v)$. This contradicts $\mathbb E b=1/2$ for all $0<b_v\le5$. This argument applies to the tilt intervals certified by coherent-plane forms; applications of separate two-plane disk tests have their own spectral hypotheses.
