# A joint barrier for the four Hesse measurements

Fix Bob to the four Hesse orthonormal bases and let $D=I/3$.
The [known exact result](../../review/verify_mub_state.py) for
these bases requires at least twelve measurements on the other
side. A natural shortcut would represent a four-input strategy
by a distribution over blocked Alice words with tensor moment
$D^{\otimes4}$. Independent Born choices at the four Alice
inputs would have this moment.

**This relaxation admits a false positive.** The distribution
below has exactly this tensor moment and every word is blocked by
at least one of the four Bob inputs. Within every sampled word
all four rays are distinct and their squared overlaps are at most
$1/2$. Thus even a test adapted jointly to these four Bob bases
cannot exclude the instance from that moment and these pointwise
conditions alone.

The distribution is correlated. It does not supply independent
Alice measurements. In a real game each possible answer at one
input has to combine with **every** possible answer at the others.
For example, the [Round 51 maximum-word argument](../../round51/geometry/PROOF.md)
makes essential use of replacing individual answers.

## The distribution

Use $\omega^2+\omega+1=0$, $\omega\ne1$, and projectors onto
the following vectors, with coordinates indexed from zero.

* Rays 0–2 are the coordinate axes.
* Ray $3+3k+j$ is $(1,\omega^j,\omega^{k-j})$ for $0\le k,j<3$.
  The first twelve rays in consecutive triples are Bob's four bases.
* Ray $12+3a+b$ is $(0,1,-\omega^b)$ cyclically shifted right by
  $a$ for $0\le a,b<3$. These nine rays form a symmetric
  informationally complete set (SIC). Write $S_{3a+b}$ for the
  corresponding trace-one projector.

Choose one seed with the displayed weight divided by 2,997.

| Ray labels | Weight |
|---|---:|
| 0 1 18 19 | 154 |
| 0 3 13 15 | 192 |
| 0 12 13 14 | 172 |
| 0 1 3 19 | 657 |
| 0 3 6 14 | 546 |
| 0 15 16 18 | 1,104 |
| 0 1 12 15 | 172 |

Choose a uniform invertible affine map of the nine pairs $(a,b)$
over $\mathbb F_3$. Apply it to SIC labels. Map each of Bob's
rays by the induced permutation on its triple of perpendicular
SIC labels. The [verifier](hesse.py) checks that this is well
defined for each of the 432 maps. It tests blocking directly
on every transformed word, so no physical implementation of the
permutations is required. Finally permute the four positions
uniformly.

## A conditional test detects the issue

Consider the seed beginning with $0,3,6$. These three choices
leave exactly their own rays in the first three Bob bases and all
three rays of the fourth basis. A single extra Alice ray cannot
annihilate a spanning basis. For **every** fourth answer to give
a blocked word, Alice's fourth measurement would therefore have
to exclude the three rays $0,3,6$. Their squared overlaps are all
$1/3$, which violates the [three-ray necessary inequality](../../round51/lower/PROOF.md#planar-hits-and-repetitions)
since $1+2/(3\sqrt3)>1$. Thus conditioning on particular
answers and requiring a complete remaining measurement detects
a defect invisible to the tensor identity.

## Exact verification

The SIC projectors have diagonal Gram entries one and all
off-diagonal entries $1/4$. They are therefore a basis of the
real Hermitian matrices. Taking inner products with them gives
the expansion of every trace-one projector
$$
 P=\sum_{j=0}^8\frac{4\operatorname{tr}(P S_j)-1}{3}S_j,
 \qquad D=\frac19\sum_{j=0}^8 S_j .
$$
The formula for $D$ follows by the same inner products. For each
of the first twelve rays, the coefficients of $P$ are $-1/3$
on perpendicular SIC labels and $1/3$ on the others.

Run `python3 -B hesse.py` here. The standard-library verifier
computes the overlaps using integer pairs in $\mathbb Z[\omega]$,
checks all 3,024 seed and map combinations and expands each
tensor in the SIC basis with integer coefficients scaled by
$3^4$. Position symmetry reduces 6,561 entries to 495 multisets.
For each multiset of multiplicity $m$ among ordered tuples,
the sum before dividing by $2997\cdot432\cdot3^4$ is checked
against $m\cdot2997\cdot432\cdot3^4/9^4$. This proves
$$
  \mathbb E[P_1\otimes P_2\otimes P_3\otimes P_4]=D^{\otimes4}.
$$
In particular if a signed multilinear score $f$ has
$f(D,D,D,D)=1$ and four multilinear costs sum to at least $f$
on all these blocked words, the costs at $(D,D,D,D)$ sum to
at least one. This conclusion needs neither symmetry of the
score nor a separate majorant for each blocking input.
