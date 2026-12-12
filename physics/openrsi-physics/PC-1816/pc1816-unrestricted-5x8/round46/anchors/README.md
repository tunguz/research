# Five retained inputs, 99 more subsets

**Theorem.** Alice has five active rank-one triples. Bob has at most eight
finite POVMs. At five different Bob settings, partition the outcomes into
three blocks with the required zeros of five different Cabello anchors.
Every two-qutrit support of this form has a deterministic classical response
in the following cases.

* **$2,2,1$** in the column labels, all 81 subsets.
* **$3,1,1$** with the two singleton anchors omitting **different**
  coordinates, all 18 such subsets.
* The nine other $3,1,1$ subsets whenever the marginal entries on
  the common retained coordinate pair are unequal. With equal entries,
  every nonreal point of the chart below is also excluded.

The first two cases hold for every shared state and every choice of the bases,
and no case requires positive entries or ranks on Bob. The other three Bob
inputs are unrestricted. Together with the 18 subsets of type $3,2,0$
in [Round 45](../../round45/anchors/README.md), this covers 117 of 126
five-anchor subsets. The nine remaining $3,1,1$ subsets use the **same**
omitted coordinate for the two singleton labels. For these only a
real two-parameter family at equal entries, including its boundary,
remains open here. The proof requires the indicated anchor zeros
and projective measurements on Alice.

Run `python3 -B verify.py` here. The [self-contained verifier](verify.py)
checks the finite arguments, with no external data or dependencies.
It also confirms that the four missing Cabello inputs pass all local
tests and complete the cover at nine. The geometric arguments follow.

## Notation and splits

As in [Round 45](../../round45/anchors/README.md#required-zeros-and-reduction-of-ranks),
Alice's triples are indexed by the coordinate basis and the signs
$S=I,D_2,D_1,D_0$, where $D_i$ flips coordinate $i$. The sign labels do
not yet prescribe any geometry. The three outcomes in a signed input
are columns $t=0,1,2$. For an anchor $(k,t)$ let $i,j$ be the other two
coordinates. The axis block annihilates Alice's $i,j$ on the first basis.
The two other blocks annihilate $k$. The signed column $(S,t)$ must
annihilate the minus block if $S_{ii}S_{jj}=1$, and the plus block
otherwise. There are 40 prescribed zeros after grouping.

Bob's positive conditional matrices on Alice sum at each setting to the
same marginal $G$. If singular, the [small-support argument](../../round43/controls/RIGIDITY.md)
supplies a classical response. Otherwise, at least two different $k$
occur, so the axis and plane constraints make $G$ diagonal. Set
$p_i=(1/G_{ii})/\sum_j(1/G_{jj})$, $d_i=\sqrt{p_i}$. Summing within a
block preserves all required zeros. The axis block is on $\mathbb C e_k$.
For a repeated column both plane blocks have rank one. A rank-two block
would force its two designated signed columns onto $e_k$. They have
opposite relative signs on the pair in any other anchor of this column,
so both plane blocks there would annihilate $e_k$, contradicting $G>0$.

For each rank-one plane pair there are three branches. It consists of
the two axes in one of two orders (a split), or both rays have both
components nonzero. In the latter case the corresponding Alice column
has either both components or neither. For a singleton also allow one
plane block of rank two in either position, imposing the two forced axes
but leaving the other two signed columns unconstrained. This covers
a zero block since its partner would have rank two. For each signed
basis the support must contain a permutation and no pair of columns
can overlap on exactly one coordinate. Checking all 34 such supports,
the verifier finds, up to coordinate and column permutations, only
the following possibilities.

1. A common coordinate axis occurs in all signed bases. Choose it
   everywhere. Each Bob input has a compatible original outcome by
   $G>0$.
2. Every repeated label is unsplit. There may be a split on a singleton,
   and there are no rank-two plane blocks.

Thus in the remaining analysis all anchor blocks are rank one. Their
nonzero constituents are proportional to the block, so classical
answers lift from the blocks. Each repeated column has full support
since its two or three pairs connect the coordinates.

Remove the sign $S$ from each basis. On an unsplit pair $i,j$, the
ratios of components $j/i$ of an unflipped column have two values
$z$ and $p_j/(p_i\overline z)$ according to $S_{ii}S_{jj}$. This follows
by taking perpendiculars to the two plane rays, which are orthogonal
after whitening by the inverse square root of their sum. In particular
the product of one ratio with the conjugate of the other is $p_j/p_i$.
An unsplit singleton cannot have both components absent since it must
be orthogonal to a full column. A split instead forces one component
to vanish for one relative sign and the other for the opposite sign.

## Two repeated labels

The center of a twice-occurring column is the common coordinate in its
two pairs. The ratio rule puts the two leaf components relative to the
center in the form of fixed phases times $d_i/d_c$ times a positive
number raised to the relative sign. Global column phases and a common
diagonal unitary on coordinates are immaterial.

### Equal centers

Use coordinate order $c,i,j$ with center $c$, and write
$\sigma=S_{cc}S_{ii}$, $\tau=S_{cc}S_{jj}$. The signs vary independently.
Orthogonality of the two columns for all signs forces the positive
factors on each leaf to be reciprocal, by subtracting the two versions
with one sign switched. Thus the unflipped columns have directions
$$
 X=(d_c,d_i r^\sigma,d_j s^\tau),\qquad
 Y=(d_c,d_i\alpha r^{-\sigma},d_j\beta s^{-\tau}),
$$
with $r,s>0$, $|\alpha|=|\beta|=1$ and $p_c+p_i\alpha+p_j\beta=0$.
Use the conjugate of the third column, $Z=X\times Y$ up to scale.
The ratio rule is unchanged by conjugation.
$$
 Z_c=d_i d_j(\beta r^\sigma s^{-\tau}-\alpha r^{-\sigma}s^\tau),\quad
 Z_i=d_j d_c(s^\tau-\beta s^{-\tau}),\quad
 Z_j=d_c d_i(\alpha r^{-\sigma}-r^\sigma).
$$
If $Z_i$ or $Z_j$ vanishes even once it vanishes identically. A singleton
split must force one of these to vanish somewhere. At the other sign
there would be two zero components, impossible by orthogonality to $X$.

If $\alpha=\beta=-1$, reversing both signs swaps the actual columns $X,Y$
up to scale, so only two signed bases occur. Also $p_c=1/2$. Whenever
there are at most two signed bases and $G$ is nonscalar, the
[duplicate-basis argument](../../round43/SPLITS.md#the-duplicate-basis-branch)
gives a classical response. In brief, on each of three bases sample
a unit column $u$ with probability $u^*Gu$ and whiten to
$G^{1/2}u/\sqrt{u^*Gu}$. The expected sum of squared pair overlaps is
$3\operatorname{tr}(G^2)>1$, whereas an excludable triple has sum at
most one. Duplicate a basis if needed.

* If the singleton omits $c$, equality of the ratio $Z_i/Z_j$ under
  simultaneous sign reversal requires
  $Z_i(+)/Z_i(-)=Z_j(+)/Z_j(-)=\pm1$, by applying it to both
  products $\sigma\tau$. A minus sign gives $\alpha=\beta=1$,
  which is impossible. A plus gives $r=1$ or $\alpha=-1$, and
  $s=1$ or $\beta=-1$. If either phase is $-1$, both phases are
  real. Besides the duplicate case, one is then $+1$, and its
  factor is one, making a required component zero. Hence $r=s=1$.
* Otherwise interchange $i,j$ so the singleton omits $i$. Equality
  of $Z_c/Z_j$ under switching $\sigma$ gives $r=1$ or
  $\beta s^{-\tau}=s^\tau$ for both $\tau$, by cross multiplication.
  In the second case $\beta=1,s=1,\alpha=-1,p_i=1/2$.
  Reversing $\sigma$ swaps the actual columns, again giving duplicates.
  With $r=1$ the condition $Z_j\ne0$ implies $\alpha\ne1$.
  The product $Z_c(+)\overline{Z_c(-)}$ for the two $\tau$ must be
  strictly positive real. Its imaginary part is proportional to
  $(s^2-s^{-2})\operatorname{Im}(\beta\overline\alpha)$. If $s\ne1$,
  both phases must be real by orthogonality. Apart from duplicates
  only $\alpha=-1,\beta=1$ remains, where $Z_c$ reverses sign.
  This contradicts positivity. Thus $s=1$ as well.

### Different centers

Use order $c,d,h$ with centers $c,d$, and $\sigma=S_{cc}S_{dd}$.
At fixed $\sigma$, varying $\tau=S_{cc}S_{hh}$ changes only the $h$
term of the inner product by a factor $(r_h s_h^\sigma)^\tau$.
Both factors must therefore equal one, using both $\sigma$. After
phase choices the unflipped directions are
$$
 X=(d_c,d_d r^\sigma,d_h),\qquad
 Y=(d_c\alpha s^\sigma,d_d\beta,d_h),\qquad
 p_c\alpha s^\sigma+p_d\beta r^\sigma+p_h=0.
$$
Now
$$
 Z=(d_d d_h(r^\sigma-\beta),\
     d_c d_h(\alpha s^\sigma-1),\
     d_c d_d(\beta-\alpha(rs)^\sigma)).
$$
Any component vanishing once vanishes identically, precluding a split.
If one of $r,s$ is one then both are. Otherwise subtract the orthogonality
equations to see that $\alpha,\beta$ are collinear, hence both real.
If the singleton omits $c$, varying $\tau$ at fixed $\sigma$ forces
$|Z_d/Z_h|=d_d/d_h$ for both $\sigma$. But the ratio of its two
magnitudes is $s/(rs)=1/r$. This is impossible, and interchanging the
centers excludes omission of $d$ as well.

For omission of $h$, positivity of the product of the two ratios $Z_c/Z_d$
implies $\alpha=\beta=-1$. Write $R=(r+1/r)/2$, $T=(s+1/s)/2$.
The magnitude condition and the difference of the orthogonality
equations give respectively
$$
 p_d^2(R+1)=p_c^2(T+1),\qquad
 p_d^2(R^2-1)=p_c^2(T^2-1).
$$
Thus $R=T$, $p_c=p_d$, $s=1/r$ and $p_h=p_c(r+1/r)$.
Take $r>1$ by choosing which sign to call positive, applying the
corresponding coordinate flip throughout.

**A word in this last branch.** In the $c,d$ plane use orthonormal
directions $L=(1,r)/\sqrt{1+r^2}$, $M=(-r,1)/\sqrt{1+r^2}$.
After whitening Alice by $G^{1/2}$, choose $e_d$ at the first basis,
the third column at $\sigma=-1$ (its direction is $L$), and the first
column at $\sigma=+1$. In coordinates $(L,M,e_h)$ these rays are
$$
 (1,1/r,0),\quad (1,0,0),\quad (1,0,\pm1/\sqrt{1+r^2}).
$$
The Hermitian matrix
$$
 W=\begin{pmatrix}
 -1&-1/3&0\\
 -1/3&1/3&0\\
 0&0&4/(3(1+r^2))
 \end{pmatrix}
$$
has negative trace. It is nonnegative on each perpendicular plane.
For the first ray the first two coordinates of a perpendicular vector
are proportional to $(-1/r,1)$ with form value
$(r-1)(r+3)/(3r^2)$. The second plane is immediate. For the last two,
substituting the third coordinate into the form gives
$|v_1-v_2|^2/3$ on the first two coordinates. Whitening Bob by
$G^{-1/2}$ makes every input sum to the identity. It cannot consist
entirely of rays on these planes since their positive sum would give
$\operatorname{tr}W\ge0$. This word therefore survives every input.

### The common outcome of the reductions

When $r=s=1$ all four signed bases have form $SU$ for a fixed unitary
$U$. The squared moduli of the two repeated columns are both $p_i$,
so those of the third are $1-2p_i$. If $p_i=1/2$ then $D_i$ interchanges
the first two columns up to phase by equality in their orthogonality
triangle, and preserves the third. The duplicate-basis argument applies.
Otherwise all $p_i<1/2$. The fixed projected ratio of the singleton
on its retained pair $i,j$ now forces $p_i=p_j$ from
$(1-2p_i)/(1-2p_j)=p_i/p_j$. Thus the only possible squared modulus
equal to $1/2$ is the singleton column at its omitted coordinate.

## One complete label, two different omitted coordinates

Relabel the complete column as 0 and the singleton anchors as
$(0,1),(1,2)$. The three pairs on label 0 force a fixed unflipped
column of squared moduli $(x,y,z)=(p_0,p_1,p_2)$ as in
[Round 44](../../round44/signed/README.md#transporting-signs).
Indeed each sign flip changes two ratios around the triangle, so
every pair of their positive change factors has product one. Each
factor is therefore one after removing signs.

On either singleton the settings differing by the omitted-coordinate
flip give the same unflipped projected line, even for a split. The
line and orthogonality to the full column determine the whole column.
The last column then follows by orthogonal completion. The two flips
connect all four signs, so all bases are $SU$. A split would force
both components of a fixed column to vanish and is impossible.

The two retained ratios and the row and column sums determine
$$
 (|U_{it}|^2)=
 \begin{pmatrix}
 x&1-x-d&d\\
 y&d&1-y-d\\
 z&x&y
 \end{pmatrix},\qquad d=xy/z.
$$
Indeed the projected squared entries of column 1 at rows 1 and 2
are proportional to $y,z$ and those of column 2 at rows 0 and 2 to
$x,z$. Normalization gives factors $x/z,y/z$, respectively.
In the inner product of columns 0 and 1, scale the three lengths by
$\sqrt{z/x}$. Their squares become $z(1-x-d),y^2,z^2$.
The first minus the other two is $y(2z-1)$, so the triangle inequality
gives $z\ge1/4$, with a strict triangle for $z>1/4$.

**Boundary $z=1/4$.** Up to row and column phases $U$ is the real
reflection $I-2vv^T$ with $v=(\sqrt x,\sqrt y,1/2)$ and columns ordered
$2,0,1$. It has the required moduli. Equality of the triangle fixes
column 1 up to phase once the full column 0 is fixed, and orthogonal
completion fixes column 2. This holds even when a summand vanishes.
Interchange $x,y$ and the singleton labels if necessary to take
$0<x\le3/8$. The whitened unsigned columns are proportional to
$$
 (1,1,-1),\quad (2x-1,2x,2x),\quad (3-4x,1-4x,3-4x).
$$

On each closed interval $[j/128,(j+1)/128]$, $0\le j<48$, the
verifier exhibits a symmetric matrix $W$ of trace $-1$ positive
definite on a coordinate plane, and one ray in each signed setting
on whose perpendicular plane $W$ is nonnegative. Use the corresponding
axis as Alice's first answer. The negative trace argument above applies.
Specifically $W$ has two positive eigenvalues. A plane perpendicular to
$u$ contains a strict positive direction, so it suffices to have
$Q(u)=u^T\operatorname{adj}(W)u\ge0$, the restriction determinant
times $\|u\|^2$. For endpoint vectors $a,b$ of each affine column the
verifier requires $Q(a),Q(b),Q(a+b)-Q(a)-Q(b)$ all nonnegative.
Expanding $Q((1-t)a+tb)$ proves the whole interval. All tests use integers.

## The ninth orbit with unequal marginal entries on the common pair

Let $k$ be the common omission, write coordinates in order $k,i,j$,
and assume $a=p_i>b=p_j$ by relabelling. As before the complete column
is fixed and full after removing signs, with direction $(d_k,d_i,d_j)$.
Neither singleton can have a rank-two block since it would force an axis
perpendicular to this full column. Describe an unflipped singleton by
its two projected coordinates $(d_i u,d_j v)$. Its first component is
$-(au+bv)/d_k$ by orthogonality. The inner product of these lifts is
given up to scale by
$$
 M=\begin{pmatrix}a(1-b)&ab\\ab&b(1-a)\end{pmatrix}.
$$
Their directions depend only on $S_{ii}S_{jj}$. Changing that sign
transforms both projected lines by $J(u,v)=(\overline v,\overline u)$,
by the ratio rule including the split case. For the two projected
columns $(u,v),(u',v')$ at the first sign, orthogonality for both
signs and subtraction give
$(a-b)(\overline u u'-\overline v v')=0$. No entry can vanish since
the two coordinate lines are not $M$-orthogonal. Thus the ratios are
$w,1/\overline w$. Substitution gives
$$
 w+1/w=2-1/a-1/b<-2,
$$
using $a+b<1$. The two ratios are real and negative. Order them as
$-t,-1/t$ with $t>1$. Hence $J$ simply swaps the projected columns,
and after permuting answers the four bases are signed copies again.

After whitening, the three unflipped rays are
$$
 X=(1,1,1),\qquad Y=(C,1,-t),\qquad Z=(-E,t,-1),
$$
where
$$
 C=\frac{bt-a}{1-a-b}=\frac{(a+b)t}{at-b},\qquad
 E=\frac{at-b}{1-a-b}=\frac{(a+b)t}{bt-a}.
$$
Indeed $ab(t+1)^2=(a+b)t$, whence
$(bt-a)(at-b)=(a+b)t(1-a-b)>0$. In particular $0<C<E$ and
$1/C+1/E=1-1/t$.

If $t>C+1$, choose axis $j$ and the four signed $Y$ rays.
The diagonal witness $\operatorname{diag}(\lambda C,\lambda,-1)$
works for $(C+1)/t^2<\lambda<1/(C+1)$, by
$|C v_1\pm v_2|^2\le(C+1)(C|v_1|^2+|v_2|^2)$.

Otherwise put $u=1/C$, $v=1/E$, so $0<v<u\le1/(t-1)$ and
$u+v=1-1/t$. These imply $t<2+\sqrt3$. We claim
$$
 (1+t^2)(u^2+v^2)<4.
$$
For $1<t\le(3+\sqrt5)/2$, the upper bound
$(1+t^2)(1-1/t)^2$ increases to 3. Above this threshold
$u^2+v^2$ is maximal at $u=1/(t-1)$ by convexity. Subtracting the
resulting bound from 4 and multiplying by $t^2(t-1)^2$ gives
$$
 -(t^2-4t+1)(t^4-2t^3-2t+1)>0.
$$
The quartic divided by $t^2$ is $s^2-2s-2>0$ for $s=t+1/t>3$.

Take the unit vector $(P,Q)$ in the direction $(tv+u,tu-v)$.
Both entries are positive. The strict bound above implies
$2(tP-Q)>(1+t^2)v$ and $2(P+tQ)>(1+t^2)u$.
Now write $w=(P,-Q)^T$ and take the trace-zero matrix
$$
 W_0=\begin{pmatrix}-1&w^T\\w&I_2-ww^T\end{pmatrix}.
$$
Its restriction to $e_k^\perp$ is nonnegative. Its adjugate form on
$(x,y,z)$ is $-y^2-z^2+2x(Qz-Py)$. For the four signed bases
(normalizing the sign on coordinate $k$ to $+1$) choose the following
whitened rays, up to overall sign.
$$
 Z:(E,-t,1),(E,-t,-1),\qquad X:(1,-1,1),\qquad Y:(C,-1,t).
$$
The two inequalities and $P+Q>1$ give strict positivity of the
adjugate form on all four. Since $W_0$ has two positive eigenvalues
(restrict to the plane spanned by the axis and $w$ to see opposite
signs), each corresponding perpendicular restriction is positive
definite. Subtracting a sufficiently small positive multiple of the
axis projector preserves those four restrictions, leaves the first
plane unchanged and makes the trace negative. This gives a surviving
word at every such marginal.

### Equal entries on the common pair

There is also an exact reduction when $a=b$. Write
$u=(e_i+e_j)/\sqrt2$, $v=(e_i-e_j)/\sqrt2$ and
$\ell=\sqrt{(1-p_k)/p_k}$. In coordinates $e_k,u,v$ the first full
column in the unflipped basis has direction $(1,\ell,0)$. Assume first
that the other two columns have nonzero first component. Normalize
each to first component one. Their projected coordinates must then be
$(-1/\ell,B e^{i\phi})$ and $(-1/\ell,-C e^{i\phi})$, where
$B,C>0$ and $BC=1+1/\ell^2$, by orthogonality. If a first component
vanishes, the column must be the pure $v$ axis and its partner has
projected coordinates $(-1/\ell,0)$.

The map $J$ above still takes each projected line to its partner
for the other relative sign, with the lift determined by orthogonality.
After the actual coordinate flip $D_j$ this acts in $u,v$ components
as $(z,w)\mapsto(-\overline w,\overline z)$ and conjugates the first
component. Rephasing the last coordinate by $\xi=e^{-i\phi}$ thus
gives the following chart for nonvanishing first components.
$$
 L_0=(\ell,0),\quad L_1=(-1/\ell,B),\quad L_2=(-1/\ell,-C),\quad
 R(z,w)=(-w,z).
$$
The four signed bases consist of $(1,\pm L_t)$ and
$(1,\pm\xi R L_t)$ respectively. The coordinate basis is now the
first axis and the lines $(0,1,\pm\xi)$. This leaves only
$\ell,B,\phi$ as free real parameters.

**Additional exclusion.** When $\xi=\pm i$ both original leaf entries
of every unflipped column have equal absolute values. Therefore $J$
preserves every projected line. The four original bases have form $SU$.
Their orthogonality triangle is strict because the two leaf terms for
columns 0 and 1 are nonreal conjugates with nonzero real parts, and
the axial term is nonzero real. Only the $k$ row of the squared-modulus
matrix can contain an entry $1/2$. The verifier applies the signed
test below for the four resulting incidence possibilities, finding
no completion.

## The signed nondegenerate branches

In these reductions a strict orthogonality triangle implies all entries
nonzero and all two-row, two-column phase products have nonzero imaginary
part. Indeed in an orthogonality sum of three complex terms the imaginary
parts of the three cyclic pair products are equal. Applying this first to
the two columns, then to the rows, propagates the strict triangle.
For each coordinate pair $i,j$ the only real relation among
$H_t=U_{it}\overline U_{jt}$ is therefore their sum.

The [Round 44 plane classification](../../round44/signed/README.md)
uses exactly this noncollinearity for the determinant tests. All 15 rays
are distinct. A plane containing an axis and a signed slot contains
exactly the two signed slots with the same projected ratio, giving
18 triples. A plane without axes can contain at most one slot per
label since the span of two of one label contains an axis. Three
distinct signs on three labels cannot be coplanar by the nonreal
two-row phase product in the determinant. With two equal signs, the
remaining column $t$ flipped at $h$ lies in the plane precisely when
$|U_{ht}|^2=1/2$, giving four triples per such entry. Three slots of one
sign form a basis. Include all other pairs, each singleton and the empty
signature. All retained blocks have their prescribed exact incidences.
In the complete-label branch the verifier tests every union of equal
entries of the displayed matrix that could equal $1/2$, imposing only
that they occupy distinct rows and columns. This overcounts the cases.

The [three-input cover test](../../round45/anchors/README.md#checking-the-three-remaining-inputs)
is used with two changes.

* Every axis and signed column have nonzero $G$-inner product. So do
  columns of **different labels and different signs**. In the latter
  product the real weights on a strict orthogonality triangle are
  $\pm G_{ii}$ of both signs and hence cannot be constant. Each such
  pair needs a simultaneous positive neighbour on every free input.
  Also apply the Round 45 rule for pairs with a unique simultaneous
  positive neighbour at any retained anchor.
* Use the [off-diagonal formula](../../round45/anchors/README.md#off-diagonal-cancellation-for-every-pair)
  for signatures with two distinct labels $t,u$ and signs $S,T=SD_h$
  modulo global sign. The coefficients are
  $T_{ii}T_{jj}(1-2|U_{hu}|^2)$ on $H_t$ and
  $S_{ii}S_{jj}(1-2|U_{ht}|^2)$ on $H_u$. For an exceptional triple
  use its two slots of the same basis. Test each coefficient difference
  on all three vertices of the full row-probability simplex. An actual
  row is strictly interior. If no available signature can contribute
  positively, remove every signature with a negative vertex value,
  since it must contribute strictly negatively. Test both orientations
  and iterate. Singletons and the empty signature allow both signs.

Briefly, refine the free inputs into rank-one terms. A measurement
excludes the intersection of the word sets hit by its signatures.
Some measurement must exclude at least a third of the remaining words.
Generate all such intersections and retain maximal ones whose available
signatures pass the tests. These also require a positive neighbour for
every slot and at least three distinct lines if all signatures fix
lines. For each maximal target form the bipartite graph of signature
pairs hitting every word outside the target. Enumerate intersections
of neighbourhoods and check their common neighbours. This includes
every maximal biclique. The tests are monotone under enlarging an
available set, so failure permits pruning all subsets. No compatible
biclique passes.

| Column profile | Centers or singleton omission | Subsets | Surviving words | Incidence tests | Maximal targets across tests |
|---|---|---:|---:|---:|---:|
| $2,2,1$ | Same centers, singleton omits a leaf | 18 | 57 | 2 | 456 |
| $2,2,1$ | Different centers, singleton omits one center | 18 | 53 | 2 | 556 |
| $2,2,1$ | Same centers, singleton omits center | 9 | 49 | 2 | 352 |
| $2,2,1$ | Different centers, singleton omits outside coordinate | 36 | 49 | 2 | 376 |
| $3,1,1$ | Two different singleton omissions | 18 | 62 | 14 | 1,642 |

An additional four tests in the signed subfamily of the ninth orbit
start with 68 surviving words and give 146, 138, 174 and 174 maximal
targets, all excluded.

### Nonreal chart off the signed subfamily

Assume $\xi$ nonreal and $\xi\ne\pm i$. Use $k=0,i=1,j=2$.
Call the first pair of signed settings $A_s=(1,sL_t)$ and the
second $B_r=(1,r\xi R L_q)$ for $s,r=\pm1$. Label the two first-basis
leaves $E_\epsilon=(0,1,\epsilon\xi)$ for $\epsilon=\pm1$. In this
chart the two leaf entries of $G$ are equal. All 15 Alice rays are
distinct. Write $m=1/\ell$. The relations $L_t\cdot L_q=-1$ for
$t\ne q$ and the cyclic positive determinants of $L_0,L_1,L_2$ will
be useful.

**Planes.** In affine coordinates at first component one, collinearity
of three points is the plane test. Within one family the projected
points are three vectors and their negatives, related to the other
family by $\xi R$. A line through the origin can contain only a pair
of opposite points. For three labels, all signs equal give a basis.
With one flipped sign the usual reflection determinant gives a triple
exactly when the flipped column has first squared modulus $1/2$. This
can occur at most once, giving two triples in each family.

A line through two $A$ points and one $B$ point would give a determinant
of the form $\alpha+\xi\beta$ for real $\alpha,\beta$. Vanishing forces
both to be zero, so the $A$ points are opposite and their line contains
the $B$ point. This contradicts the nonzero dot products of the $L_t$.
The argument with the families exchanged is the same after rescaling.
Lines through the origin are the six triples with axis $k$.

A line in the direction $E_\epsilon$ cannot contain two points from
one family since its slope is nonreal. Write
$(u,v)=s L_t$, $(w,h)=r L_q$. The corresponding $A,B$ points lie on
such a line exactly if
$$
 \epsilon h \xi^2+(\epsilon u+w)\xi-v=0.
$$
When $v=h=0$ this gives the four triples involving label 0 and a leaf
axis. Otherwise the nonreal unit root forces $\epsilon h=-v\ne0$.
Equal labels would then give $\xi=\pm i$, already handled. Distinct
labels require $B=C$, $s=\epsilon r$, and
$\operatorname{Re}\xi=m/(\epsilon (L_q)_2)$, where the component index
2 here denotes the second component of the leaf vector.
This yields four extra triples in each of the two exceptional parameter
cases distinguished by the sign of $\operatorname{Re}\xi$.
Then $B=C=\sqrt{1+m^2}$, so neither label 1 nor label 2 can have first
squared modulus $1/2$. The list is complete since the two leaf axes
alone span the plane at infinity. Each retained block has precisely
its prescribed signature.

**Tests.** Use the same intersection and biclique search as for the
signed cases. Every axis has nonzero $G$-inner product with every
signed column. Between families the inner product has a nonzero real
constant term plus a real multiple of $\xi$, hence cannot vanish.
Between opposite signs of one family, different labels give a positive
inner product by $L_t\cdot L_q=-1$. For two opposite occurrences of
label 0 the product is nonzero since the leaf-to-axis ratio of
marginal entries is $2/\ell^2$. These pairs all require simultaneous
positive neighbours. Also require an available ray with nonzero
component at each leaf coordinate in the new chart. The verifier
imposes this only when a zero component follows immediately from
an axis incidence or from a pair of one basis.

For a conditional ray $b=(b_0,b_1,b_2)$ record six real quantities.
The first four are the coefficients of $b_1\overline b_0$ and
$b_2\overline b_0$ in the real basis $1,\xi$. The last two are the
imaginary part of $b_1\overline b_2$ divided by $\operatorname{Im}\xi$
and its real part. Their sums must all vanish. Use the sign deletion
test above, allowing both signs on indeterminate quantities. Here
are the formulas underlying `chart_info`, up to positive scales.

* For $A,B$ with the notation just introduced, a perpendicular is
  $(\overline\xi d,v-\overline\xi w,-u-\overline\xi h)$ with
  $d=uw+vh$. The first five quantities are
  $d(-w,v,-h,-u,-1)$. The sign of $d$ follows from the dot products.
* For two $A$ points with vectors $(u,v),(w,h)$ use
  $(D,v-h,w-u)$ where $D=uh-vw$. For two $B$ points rotate the
  last two components by $\xi R$. For different labels the sign of
  $D$ follows from the cyclic order and the two signs. When the signs
  differ, leave $v-h$ untested for labels 1 and 2 and leave $w-u$
  untested for pairs involving label 0. When the signs agree the
  ray is the third column of that basis. Use this also for the
  within-family exceptional triples.
* For $E_\epsilon$ and a signed point take $b_1=1$ and
  $b_2=-\epsilon\xi$. For an $A$ point $b_0=-u+\epsilon\xi v$.
  For a $B$ point with projected vector $\xi R(u,v)$ one has
  $b_0=\overline\xi v+\epsilon u$. Use
  $\xi^2=2(\operatorname{Re}\xi)\xi-1$ and leave the coefficient
  involving an unknown cosine untested. At a leaf-axis triple use
  its two signed points instead.
* At an axis-$k$ triple the leaf part is perpendicular to $L_t$ or
  $R L_t$ and the axial component is zero. For two first-basis axes
  the remaining axis fixes the ray. The real leaf product is used
  only for same-basis and axis-$k$ triples or pairs with known sign.

The verifier cross-checks every sign and incidence at two explicit
Gaussian-rational frames with $\xi=(3+4i)/5$. One has
$(\ell,B,C)=(2/3,1,13/4)$, the other $(4/3,5/4,5/4)$ and the extra
mixed triples. These are controls. The uniform sign rules above prove
coverage over the full chart. All eight incidence cases start at 68
surviving words. With no extra mixed triples the maximal target counts
are 156, 148, 157 and 157 for no half entry or a half entry on
label 0, 1 or 2 respectively. With either sign of the mixed exception
they are 156 and 148. Every case has zero completions. Thus any
unresolved same-omission strategy admits real Alice bases in the
chart, including its zero-component boundary.


The finite intersection and biclique checks are adapted from the
[Round 45 verifier](../../round45/anchors/verify.py).
