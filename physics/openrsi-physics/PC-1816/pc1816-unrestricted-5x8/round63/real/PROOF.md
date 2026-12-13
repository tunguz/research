# How many blocks must carry complex phases?

Work at 4×4 with four distinct nonzero directions per input on each side. Assume there is no deterministic response. Use [one amplitude matrix](../joint/PROOF.md) in Schmidt coordinates with Alice conjugated. Write $S=\sqrt G$ for the common positive Schmidt matrix. [Round 62](../../round62/geometry/MOMENT.md) forces the original state to be pure and $S$ invertible. A hit means a zero amplitude. A forced reply means three hits in a row or column of an input pair.

Fix any conjugation $C$ commuting with $G$, meaning complex conjugation in some orthonormal basis in which $G$ is real. A real ray here is one fixed projectively by $C$, so it has a real unit representative in that basis. A real input has all four physical rays real. The [moment obstruction](../../round62/geometry/MOMENT.md) allows at most three real inputs on each side.

**Theorem.** Let $m,n$ be the numbers of real inputs on Alice and Bob for the same $C$.

* Even with forced replies, $m=n=3$ is impossible.
* Without forced replies, if $m,n>0$ then $m+n\le3$.
* In **any simultaneous choice of answer phases**, at most eight blocks can have all their nonzero entries equal in phase modulo sign. Without forced replies this maximum drops to five.
* If all 32 physical effect traces are strictly below one, **at least eleven of the sixteen complex amplitude blocks cannot be made real by any row and column phases**, even allowing independent choices at each block. At most two pairs of blocks sharing an input can attain the [13-hit bound](../local/PROOF.md#the-13-hit-count). If there are two, their underlying triples of inputs are disjoint.

## How simultaneous Gram equality enters

Call a block real up to phases if multiplying its rows and columns by individual unit complex numbers makes every entry real. This is equivalent to its two inputs being real for some common $C$ commuting with $G$.

Indeed write the block after these phase choices as $A S B^*$ for $4\times3$ isometries $A,B$ with the rephased weighted physical rows. A real block has a real thin singular value decomposition $U S V^T$, using the same ordered singular values by isometry. The column spaces imply $A=U W$ and $B=V Z$ for unitaries $W,Z$. Now $W S Z^*=S$. Taking the product with its adjoint gives $W G W^*=G$, so $W$ commutes with $S$ and $Z=W$. This is a common real basis change preserving $G$, even at repeated singular values. Conversely real representatives in such a basis make the block real.

First hold the global answer phases fixed. If a block has all entries real up to one scalar phase, the singular value argument above makes the weighted rows of each of its inputs real up to **one scalar per input**. Such an input determines a unique conjugation class, even if some effect has trace one. Indeed after adjusting the scalar of the conjugation, it must fix every vector representative exactly, which determines it on a spanning set. Every block with this phase property therefore joins two inputs of the same class. For a class with $a,b$ inputs on the two sides, at most $ab$ such blocks occur. By the moment bound and the first assertion, a mixed class has $1\le a,b\le3$ and $a+b\le5$. Without forced replies one has $a+b\le3$. The [integer check](../joint/verify.py) maximizes the sum of $ab$ over these class sizes with at most four inputs on each side. It tries each permitted mixed class, subtracts its sizes from the budgets, and allows all unused inputs to be left over. The maxima are eight and five, respectively.

For an input without a unit effect the conjugation fixing the input is unique up to scalar. The frame Gram is $I-dd^*$ after rephasing, with $d_i=\sqrt{1-t_i}>0$. Thus no two rays are perpendicular. A product of two fixing conjugations is a unitary with the four spanning rays as eigenrays, hence scalar. Also, three rays of such an input cannot lie in a plane because the unique relation uses all four. Thus no forced reply can point into this input.

If all traces are below one, group inputs admitting such conjugations by their unique class. The real blocks up to phases form complete bipartite graphs inside the mixed classes. By the second assertion each group that uses both parties has at most three vertices, so contributes at most two thirds as many edges as vertices. There are at most five such blocks among the sixteen. The [local argument](../local/PROOF.md) forces each 13-hit pair into one mixed class of three inputs. That class supports just one such pair. These deductions require the same $S$ on every block.

## Separating real and nonreal answers

Both $S$ and $S^{-1}$ are real in the fixed basis. A nonreal answer can hit at most **one real answer over the entire opposite side**. Indeed two distinct real directions determine a unique perpendicular line with a real representative, and the Schmidt map reflects reality. No direction repeats by [Round 60](../../round60/four/PROOF.md). Likewise two answers can never have two distinct common hits, even across several inputs.

An input that is not real has two, three or four nonreal answers. One is impossible by taking imaginary parts of the positive resolution of identity. If there are exactly two, write their vectors as $u+iv$ and $w+iz$ with real coordinates. Their imaginary outer products are nonzero, proportional skew matrices with opposite signs by positive completeness. Their ranges are the same two-dimensional real plane. The two complex rays span its complexification since they are distinct. A real opposing answer hitting one hits both. An opposite nonreal answer cannot hit both. If there are three nonreal answers no opposite nonreal answer hits all three, since the fourth is real and a triple hit forces the steered ray onto this fourth direction. Four hits are always impossible.

Choose compatible nonreal answers at all inputs that are not real, if possible. They remove at most $4-n$ real answers from the $m$ wholly real Alice inputs, and at most $4-m$ from the $n$ wholly real Bob inputs. Any response on the remaining lists completes a response on the full table.

For $m=3$, choose a nonreal Alice answer at the only remaining Alice input. Each nonreal Bob input has a compatible nonreal answer by the preceding paragraph. For $m=n=2$ the possible nonreal lists are handled below. The following are the smallest remaining real lists after sorting, dropping extra answers if fewer were removed and exchanging parties when needed.

| $(m,n)$ | Alice real lists | Bob real lists | Maximum hits per row or column in a block |
|---|---|---|---:|
| $(3,3)$ | 344 | 344 | 3 |
| $(3,2)$ | 244 or 334 | 34 | 2 |
| $(3,1)$ | 144, 234 or 333 | 3 | 2 |
| $(2,2)$ | 24 or 33 | 24 or 33 | 2 |

The finite tests below prove every listed problem admits a deterministic response. They include only the common-hit restriction and the last column. Thus only failure to choose compatible nonreal answers at $m=n=2$ remains.

## The two-against-two nonreal lists

On each side the two list sizes are between two and four. A nonreal answer cannot hit all members of any opposite nonreal list. Of the 21 size profiles up to ordering and exchange, [the finite tests](cases.py) rule out failure in all 20 except 22 against 22, even allowing three hits. In that case the hits in each two-by-two block form a partial matching. Failure requires four full matchings with inconsistent parity. Indeed compatibility contains a full matching in each block. Removing one edge of the four-input cycle leaves a path, on which either starting label extends along the matchings. If a block has an extra compatible pair, either the cycle already closes or that extra pair closes it for one starting label. Therefore in a failure we can relabel the two answers per input so three hit matchings are diagonal and the fourth is off diagonal.

Each pair of nonreal answers has the same possible hit among **all** real answers. Remove these hits from the two wholly real inputs per player, retaining six, seven or eight ordinary slots per player. Among the four real answers on the other two inputs per player, at least two are also untouched. Call two of these extra slots.

If any response on the ordinary slots is compatible with even one extra slot, take that slot on its input and complete the other three nonreal choices along the remaining path. The extra slot and the ordinary choices are untouched by every such choice. Consequently each extendible pair of ordinary choices must hit both opposite extra slots. If at least one party has seven or more ordinary slots, retain seven on that side and at most seven on the other, discarding only ordinary slots. Any response on the reduced lists is still a response on the ordinary inputs. The three tests with lists 34 against 24, 33 or 34 and two extra slots per party refute this requirement.

This leaves exactly six ordinary slots on each side. Both nonreal pairs on each side now hit distinct ordinary slots of the original full inputs. Their targets can be labeled $(0,1)$ or $(0,4)$ in zero-based order, according as the two targets are on the same input or different inputs. The three combinations up to exchange of parties are checked on the full sixteen-by-sixteen support, including the parity pattern above. None blocks every word.

## Exact replay

Run `sh verify.sh` here. [cases.py](cases.py) generates 35 Boolean formulas. A true entry means a hit. Every rectangle forbids four hits. Degree caps forbid a subset of one more hit than permitted. For every word some blocking input must be flagged, requiring every slot there to be hit by a choice in the word. The extra-slot tests instead require that each ordinary pair either blocks an opposite ordinary input or hits each extra slot. All checks apply in both orientations.

The formulas can require the rows and columns within interchangeable lists to be sorted, and likewise interchangeable input groups as strips in row-major order. The least row-major hit table in a relabeling orbit satisfies all these conditions. In the final parity cases only two real slots of a mixed input or free slots of a full input away from named targets are sorted. The prefix variables impose comparisons only while all earlier entries agree.

The archived [proofs](proofs.gz) contain 160,236 added clauses, ending each case with the empty clause. The standalone C++17 [checker](rup.cpp) negates each proposed clause and requires unit propagation to yield a conflict before adding it. It retains all earlier clauses. No SAT solver or timeout is used in verification. Optional regeneration uses Python with the python-sat package and Glucose 4 via `python3 -B cases.py --generate`. Proof order and size can change with the solver version.
