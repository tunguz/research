# A population bound for every fifth outcome

Fix any complex fifth basis. At every geometry of the perpendicular type-3 profile, a common viable marginal must satisfy
$$
 f^*Gf\le 51/100
$$
for each of its three outcomes $f$. The marginal eigenbasis, the independent orientations of the first four bases and the other two fifth rays are unrestricted. If one of $f$'s three anchor-frame components vanishes, the bound improves to $1/2$.

## Forms valid for all four companion orientations

Let $a$ be one of the anchors and write $Q=I-aa^*$. For any Hermitian $H$, either of the following conditions lets every basis through $a$ offer a ray on whose perpendicular $H$ has positive semidefinite compression.

1. $QHQ|_Q$ is positive semidefinite. Select $a$.
2. $h=a^*Ha\ge0$, $s=\operatorname{tr}(QH)\ge0$, and $hs\ge\|QHa\|^2$. For $h>0$, the Schur complement $QHQ-QHaa^*HQ/h$ has nonnegative trace. Some member of every orthogonal qubit pair has nonnegative expectation on this Schur complement. Select the other member, so the selected perpendicular is spanned by the first member and $a$. For $h=0$ the coupling $QHa$ vanishes and $s\ge0$ gives the same assertion.

For each of the four choices of conditions at $u$ and $v$, use a real symmetric matrix $H$. If each $H$ also has positive semidefinite compression to $f^\perp$, word positivity requires $\operatorname{tr}(GH)\ge0$ for all four forms. They may select different words and those words may use different Bob settings. A bound $cI-\sum H\succeq ff^*$ then gives $f^*Gf\le c$.

## Exact cover of all complex directions

Diagonal rephasing of the anchor frame makes $f$ real and nonnegative. Old companion phases are unrestricted. Let $k$ index a largest component. By interchanging the two anchors it is enough to use $k=0,2$. A representative is $z=e_k+x e_i+y e_j$ for $0\le x,y\le1$, where $i,j$ are the remaining indices in increasing order, and $f=z/\|z\|$. Each of the two charts is partitioned into closed dyadic squares with side $h$. The archive contains 4,556 leaves in total and four forms per leaf, stored as integers scaled by $10^6$.

The two columns of $E=[e_i-xe_k,\ e_j-ye_k]$ span $f^\perp$. The difference between the bilinear interpolant of the four corner matrices $E^*HE$ and the matrix at an interior point equals $H_{kk}$ times a diagonal matrix whose entries are the two coordinate variances under the corner interpolation weights. Each variance is at most $h^2/4$. At each corner the checker therefore verifies $E^*HE\succeq (h^2/4)\max(0,H_{kk})I$. The stated compression holds on the whole closed square.

Next set $A=(51/100)I-\sum H$. The checker verifies positive definiteness by principal minors. The remaining condition $A\succeq zz^*/(z^*z)$ is equivalent to $z^*(I-A^{-1})z\ge0$. Put $J=I-A^{-1}$. The bilinear interpolant of this quadratic differs from the actual value by at most $(h^2/4)[\max(0,J_{ii})+\max(0,J_{jj})]$. The corner tests reserve that amount. The replay uses the adjugate after clearing positive denominators and checks directly that the archived leaves tile both charts. Numerical optimization was used to find the forms. The proof uses only the integer forms and exact inequalities. [Integer verifier](columns.py) · [Forms and boxes](columns.json.gz)

## Directions in a coordinate plane

Suppose $f=\sqrt{p}\,e_i+\sqrt{1-p}\,e_j$ after rephasing, and let $k$ be the third coordinate. Split $I-2ff^*$ into its diagonal part and its off-diagonal part. The diagonal is $(1-2p,2p-1,1)$ in $(i,j,k)$ order. Every pair of entries has nonnegative sum, and its two largest entries are nonnegative. For an anchor at its negative entry use condition 1. At either other anchor use condition 2. The selected fifth perpendicular also has nonnegative compression, since it is spanned by $e_k$ and the orthogonal qubit line of expectation $(1-2p)^2$.

The off-diagonal part has only its $ij$ and $ji$ entries nonzero, equal to $-2\sqrt{p(1-p)}$. At an anchor in the $ij$ plane use condition 1 and at anchor $k$ use condition 2. The compression to $f^\perp$ is positive semidefinite by the chosen sign. Both matrices thus pair nonnegatively with $G$, so $1-2f^*Gf\ge0$.

For any $f$, a second explicit bound is $f^*Gf\le(3/2)\sum_i |f_i|^2 g_i$. For each unordered pair $ij$ define a form with off-diagonal entries $-f_i\bar f_j$ and its conjugate and remaining diagonal $H_{kk}=|f_k|^2/2$. All other entries vanish. The same anchor choices apply. On $y\in f^\perp$ its quadratic form is $|\bar f_i y_i-\bar f_j y_j|^2/2$, using $\sum_i\bar f_i y_i=0$. Adding the three forms gives the claimed bound; an unbiased fifth ray in particular obeys $f^*Gf\le1/2$.
