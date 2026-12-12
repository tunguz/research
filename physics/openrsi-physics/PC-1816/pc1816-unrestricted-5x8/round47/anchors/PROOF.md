# Five retained Cabello inputs suffice in all 126 cases

**Theorem.** Alice has five active rank-one triples on a qutrit, with
the bases free. Bob has at most eight finite measurements. For five
different inputs of Bob, group the outcomes into three blocks and
prescribe the 40 zeros of five different Cabello anchors as in
[Round 46](../../round46/anchors/README.md#notation-and-splits).
Every such support has a deterministic classical response for any
shared two-qutrit state. Neither positivity of the other cells nor
any ranks for Bob's outcomes are assumed.

The [previous two rounds](../../round46/anchors/README.md) settled
117 choices. The last nine have label frequencies $3,1,1$ with
the same omitted coordinate for the singletons. Round 46 treats
unequal marginal entries on their common pair, all nonreal points
with equal entries and the reductions from split or singular cases.
We finish [the real chart with equal entries](../../round46/anchors/README.md#equal-entries-on-the-common-pair)
including its zero-component boundary. **Once this chart has been
reached, no constraints on Bob's measurements are needed.**
Except at one point a single Alice word survives every finite Bob
measurement. At that point exactly fourteen Bob inputs are necessary and sufficient.

## Compact coordinates

Let $k,i,j$ be the omitted axis and the two common coordinates.
Use the orthonormal coordinates $e_k,(e_i+e_j)/\sqrt2,(e_i-e_j)/\sqrt2$.
Following the preceding reduction, put
$p_i=p_j=(1-p_k)/2$, $p_h\propto1/G_{hh}$ for the diagonal marginal
$G$, and $\ell=\sqrt{(1-p_k)/p_k}$. Whiten Alice by $G^{1/2}$.
Represent a whitened ray $(x,\sqrt2 y,\sqrt2 z)$ by $(x,y,z)$.
Thus the signed bases have rays
$$
 X=(1,1,0),\qquad Y=(1,-a,b),\qquad Z=(1,-a,-c),
 \qquad a=1/\ell^2,\quad b=B/\ell,\quad c=C/\ell,
 \qquad bc=a(1+a)
$$
and the three successive quarter-turns by $R(x,y,z)=(x,-z,y)$.
Indeed the whitening multiplies both leaf coordinates relative to
the first by $\sqrt2/\ell$. The two choices of real phase in
Round 46 give the same list up to permutations. Reflecting the last
coordinate interchanges $R$ and $R^{-1}$ and exchanges $b,c$ after
swapping the last two labels. We may therefore take $b\ge c$.
The first basis is $E_0=(1,0,0), E_+=(0,1,1), E_-=(0,1,-1)$.
A word gives five zero-based answer labels in this basis, then the
four signed bases in the order $I,R,R^2,R^3$.

Write $r=a/(1+a)=p_k$ and $s=c/(1+a)$. Then $0<r<1$ and
$0\le s\le\sqrt r$. Use polynomial representatives
$$
 X=(1,1,0),\qquad
 Y=(s(1-r),-rs,r),\qquad Z=(1-r,-r,-s).
$$
At $s=0$, $Y$ is the pure last axis and $Z$ is its partner. These
are exactly the zero-component case in the reduction. The other pair
of bases still follows by quarter-turns because the projected sum
and difference axes are preserved by the conjugate swap before the
coordinate flip. No zero ray occurs in the physical parameter domain.

## The witness test

Refine Bob's conditional effects into positive rank-one terms and
whiten their vectors by $G^{-1/2}$. Multiply both leaf coordinates
of each whitened vector by $\sqrt2$ to obtain $v$. The zero test
for each represented Alice vector $u$ is $u^Tv=0$, and
$$
 \sum_v vv^\dagger = D=\operatorname{diag}(1,2,2)
$$
at each input. Refining preserves every original zero. If every
refined input has a compatible outcome for one word, the corresponding
original outcomes are compatible as well.

A Bob measurement excludes a word only when every $v$ lies in
at least one of its five perpendicular planes. For a real symmetric
form $W$ satisfying $\operatorname{tr}(DW)=0$, strict positivity on
these planes makes this impossible by summation. All tests also
work on complex vectors. If $\det W<0$, $W$ has two positive
eigenvalues because $D>0$ and the trace is zero. Each plane therefore
has a strict positive direction. The determinant of its restriction
times $\|u\|^2$ is
$$
 Q(u)=u^T\operatorname{adj}(W)u,
$$
so $Q(u)>0$ suffices.

For a pair of words to be excluded together, every $v$ must lie
in the intersection of one plane from each word. For different
rays $u,u'$ it suffices to check positivity on the cross product
$u\times u'$. For the same ray use the full plane test. This proves
incompatibility even if Bob uses arbitrarily many outcomes.

## A finite cover outside the central region

Every entry of a represented ray is bilinear or affine in $r,s$.
Hence on a closed rectangle the ray is a convex combination of
its four corner representatives. For a plane test we check all
bilinear products $u_i^T\operatorname{adj}(W)u_j>0$ between corners,
including the diagonals. Any fixed positive scaling of a ray on a
rectangle is harmless.

The [checker](verify.py) starts with the unit square, splitting both
axes at midpoints until a box is

* strictly outside $s^2\le r$,
* covered by one of the 35 one-word witnesses in [the archive](witnesses.json), or
* inside the central region $9/20\le a\le11/20$, $41/50\le c\le91/100$.

All comparisons use integers, with $a=r/(1-r)$ and $c=s/(1-r)$.
There are 14 outside, 82 witness and 7 central leaves. The words
used outside the central region are $02222,00221,12101,12121$.

## The central region except one point

Throughout, $b\ge c>a>0$. Set $T=\sqrt{a^2+c^2}$.

**If $T<1$**, use $00221$, with rays
$$
 E_0,\quad X,\quad (1,c,-a),\quad (1,a,c),\quad (1,b,a).
$$
Set $u=(a+c)/(2T)$, $v=(c-a)/(2T)$, so $u^2+v^2=1/2$.
Use the trace-zero form in the scaled coordinates
$$
 W=\begin{pmatrix}-1&-u&-v\\-u&v^2&-uv\\-v&-uv&u^2\end{pmatrix},
 \qquad
 2Q(x,y,z)=2x(uy+vz)-y^2-z^2 .
$$
The determinant is $-1/4$. The restriction to $E_0^\perp$ is
nonnegative. On the remaining four rays $2Q$ equals, respectively,
$2u-1>0$, $T-T^2>0$, $T-T^2>0$ and
$$
 \frac{(a+c)b+(c-a)a}{T}-a^2-b^2
 > a(1+b+c-a)-b^2>0.
$$
Here $bc=a(a+1)$ and
$$
 1+b+c-a\ge1+2(41/50)-11/20
 > (11/20)((31/20)/(41/50))^2\ge b^2/a.
$$
An excluding input would therefore consist entirely of vectors in
$E_0^\perp$, contradicting the full rank of $D$.

**If $T\ge1$**, then $1\le a^2+c^2\le 2a^2+a$, so $a\ge1/2$.
Equality forces $b=c=\sqrt3/2$. For $a>1/2$ use $12121$, with
$E_+$ and rays $(1,\pm a,\pm c),(1,\pm b,\pm a)$, each pair of
signs taken together. Put $d=(b+c)/(2a)>1$ and
$$
 W=\begin{pmatrix}4&0&0\\0&-1&-d\\0&-d&-1\end{pmatrix}.
$$
It has weighted trace zero and negative determinant. The form $Q$
is $8(d-1)$ on $E_+$ and $1-d^2-4a^2+4bc=1+4a-d^2$ on each
other ray. Since $c\le\sqrt{a(1+a)}$, the function
$c+a(1+a)/c$ is decreasing up to this endpoint. Using
$c\ge\sqrt{1-a^2}$ gives
$$
 d^2\le\frac{1+a}{4a^2(1-a)}<3<1+4a .
$$
The strict inequality follows from
$12a^2(1-a)-(1+a)=(2a-1)(1+3a-6a^2)>0$ in the stated range.
Thus the second word also survives every measurement.

## The remaining point

At $a=1/2,\ b=c=\sqrt3/2$ the marginal is scalar and the twelve
signed rays have azimuths at multiples of $30^\circ$. The following
fourteen words are pairwise incompatible for exclusion at one input.

```text
00021  00211  00221  02110  02210  10021  10121
10221  11021  12020  12021  12101  12120  12121
```

The replay verifies 91 separate forms. It even uses the closed bracket
$r=1/3$, $1732050\le 3000000s\le1732051$, containing $s=1/\sqrt3$.
For each pair and its 25 choices of rays it checks either the plane
test or strict positivity of all bilinear products under $W$ between
cross products of endpoint vectors. The actual cross product is a
convex combination of these endpoint products, by bilinearity.
The totals are 207 plane tests and 2,068 line tests.

Each Bob input can exclude at most one of these fourteen words.
With at most thirteen Bob inputs a classical response always exists.
This bound is attained even with the five anchors retained.

### Matching fourteen-input construction

Take the pure maximally entangled state in the chart coordinates.
Normalize Alice's rays after restoring the leaf factors $\sqrt2$.
For each weighted vector $(w,v)$ below Bob uses the effect
$wD^{-1/2}vv^TD^{-1/2}$. The construction is real. Thus a zero
occurs exactly when the represented Alice ray is perpendicular to
$v$, and completeness is equivalent to $\sum w vv^T=D$.

* For $\theta=0^\circ,120^\circ,240^\circ$, write
  $u=(\cos\theta,\sin\theta)$ and let $J$ be the quarter-turn on
  the leaf coordinates. Use $(1,0,0),(0,u),(0,Ju)$ with weights
  $1,2,2$.
* For $\theta=15^\circ,45^\circ,\ldots,165^\circ$, put
  $u=\sqrt2(\cos\theta,\sin\theta)$. Use $(0,u),(1,\pm Ju)$ with
  weights $1,1/2,1/2$.
* Use the four rays $(1,\pm2,0),(1,0,\pm2)$ with weights $1/4$.
* Use the following four rays and their three successive quarter-turns
  to obtain the last four measurements.

| Vector | Weight |
|---|---:|
| $(1,-1,2+\sqrt3)$ | $7-4\sqrt3$ |
| $(1,-1,-2-\sqrt3)$ | $7-4\sqrt3$ |
| $(1,2/\sqrt3,0)$ | $9\sqrt3-15$ |
| $(1,-2,0)$ | $2-\sqrt3$ |

The checker works in $\mathbb Z[\sqrt3]$ by doubling the represented
Alice vectors, multiplying Bob vectors by six and multiplying the
weights by four. It tests positivity, all fourteen matrix sums,
all 243 words, and the five required anchor masks. The first three
measurements retain the complete group on the common coordinate pair.
The $45^\circ$ and $135^\circ$ measurements supply the other two anchors.
Thus the minimum at this point is **exactly fourteen** for the given
Alice geometry and marginal with arbitrary finite Bob POVMs.
The resulting question product is 70.

## Exact replay

Run `python3 -B verify.py` with Python 3.9 or later. Each matrix
record $(b,c,d,e,f)$ in the archive represents the symmetric matrix
with diagonal $(-2(b+c),b,c)$ and entries $W_{12}=d,W_{02}=e,W_{01}=f$
in zero-based indices. The pair records are in lexicographic order
of index pairs in the word list. The verifier uses only integer
and rational arithmetic. Discovery used numerical semidefinite
optimization for proposed forms, followed by integer rounding.
The proof relies on the strict checks of the rounded forms.
For the preceding reductions see [Round 46](../../round46/anchors/README.md)
and its [verifier](../../round46/anchors/verify.py).
