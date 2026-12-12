# Two projective exclusions on each of the ten incidence types

Alice and Bob measure orthonormal qutrit bases. At maximal entanglement, every listed type requires at least the number of Bob bases in the first column below on an open dense, full-measure set of its complex realizations. The second column applies to **every** fixed realization of that type and **every** prescribed nonmaximal full-rank Schmidt spectrum, on an open dense, full-measure set of orientations of its Schmidt eigenspaces. The shared state in the second statement is pure. In particular, a perfect projective 5×8 game on that spectrum must obey an additional exact equation in its marginal. Here full measure refers to smooth volume on the respective incidence parameter spaces or unitary orbits.

| Type | Generic Alice bases at maximal entanglement | Generic Schmidt orientations at any fixed nonmaximal spectrum |
|---:|---:|---:|
| 1 | 21 | 21 |
| 2 | 17 | 19 |
| 3 | 19 | 19 |
| 4 | 17 | 17 |
| 5 | 13 | 19 |
| 6 | 14 | 17 |
| 7 | 17 | 17 |
| 8 | 15 | 17 |
| 13 | 13 | 16 |
| 19 | 12 | 16 |

These are necessary setting counts. The first column includes all ten integer witnesses in the certificate file as explicit instances. [Exact verifier](verify.py) · [Integer witnesses and word weights](certificates.json)

## What one Bob basis can exclude

A word picks one Alice ray from each basis. With a pure full-rank state, let the steered rays in Bob coordinates be $Ta_i$, absorbing conjugation into the reference coordinates for Alice's rays $a_i$. The positive-definite Gram metric $G=T^*T$ specifies the Alice marginal in this convention. Changing the leading unitary of $T$ rotates all Bob rays together. A Bob basis kills a word if each of its three rays is perpendicular to at least one of the steered rays in the word.

Call a Bob ray determined when it is perpendicular to at least two distinct steered Alice rays. At maximal entanglement $T$ can be taken to be the identity up to scale. Every determined ray is then the Hermitian normal $c$ to a pair $a_i,a_j$. If the basis kills a word, its other two outcomes must also be perpendicular to selected rays. If either of these outcomes is perpendicular to a selected $a_r$ distinct from $c$, the entire Bob basis is determined. It is $(c,d,e)$ with $d$ normal to $c,a_r$ and $e$ normal to $c,d$. If each of the other two outcomes kills only the ray $c$, the word contains $c$ and a ray orthogonal to it. We include this latter mask for every Alice ray.

If no Bob ray is determined, each of its outcomes can hit at most one distinct Alice ray. When the three hits are all different, the setting kills only words containing that particular triple. If two hits coincide at $a_r$, the remaining Bob outcome equals $a_r$ and must kill a ray orthogonal to it. Three coincident hits are impossible. These cases give a finite upper bound on every possible kill mask. The classification uses the fixed-configuration special-line argument from the earlier search. Here it is evaluated exactly and transferred to analytic families. [Earlier evaluator](../../search/evaluator.py)

On a set of candidate masks, put nonnegative integer weights on the 243 words. A setting covers at most the maximum mask weight. Therefore the number of settings must be at least the total word weight divided by the maximum. The verifier recomputes both quantities. For type 19 the exact fraction in the first column is $35/3$, which rounds up to 12.

## Why the first column holds generically

For each labeled Alice type, the verifier checks an integer realization with exactly the prescribed ray identifications and all and only the orthogonalities given by its five bases. For each pair $i,j$ and each ray $a_r$ it constructs the candidate $(c,d,e)$ above. When $c$ coincides with $a_r$ at the witness, the verifier checks that the two pair rays are both prescribed orthogonal to $a_r$. This coincidence is therefore forced in every realization. All other constructed candidates are well defined at the witness.

Take the open set on which every pair, candidate and nonzero incidence inner product used at the witness stays nonzero. Include each nonzero Alice-Alice inner product as well. The incidence mask of each candidate there is a subset of the corresponding witness mask. The axis-coincidence cases discarded at the witness are identically singular and create no new column. Hence exactly the same weights give the claimed lower bounds throughout the open set.

For each of types 1–8 and 13, the archived ordering introduces each new Alice basis along at most one previously used ray. Each unconstrained new basis is a choice of ordered orthogonal rays, a connected complex flag space. Each basis through one prescribed ray is a choice in the projective line of its perpendicular plane. This gives a connected real-analytic iterated bundle, using the full incidence family before deleting accidental coincidences. For type 19 fix the first pair of orthogonal rays $0,1$. Choose ray 2 in $0^\perp$ and ray 3 in $1^\perp$. They coincide only when both equal the unique line perpendicular to $0,1$. Removing that point from the product of two projective lines leaves it connected. Ray 4 is the common normal to 2 and 3, and each remaining private ray completes its prescribed orthogonal pair. This also gives a connected real-analytic parameter space. In both constructions, the nonzero conditions used at the integer witness are nonvanishing tests of real-analytic functions (equivalently squared norms or absolute squares, insensitive to ray phases). Their nonvanishing locus is dense and its complement has measure zero. Restriction to the specified distinct-ray stratum preserves this conclusion.

## A necessary marginal equation for every fixed realization

Fix the Alice rays and a nonscalar positive spectrum for $G$. For every pair of distinct ray labels $i,j$, let $n$ be any unit normal to their span in Alice coordinates. After steering, their normal is $c\propto T^{-*}n$. Projecting the steered rays to $c^\perp$ gives the Gram form
$$
 F_n(G)=T^*(I-P_c)T=G-\frac{nn^*}{n^*G^{-1}n}.
$$
The exceptional set is the union of the following zero conditions, with the reference Alice rays written as $a,b$:

* $a^*G b=0$ for distinct Alice rays;
* $a^*F_n(G)b=0$ for any two Alice rays, allowing $a=b$, and any pair normal $n$ above.

These conditions are explicit real algebraic equations after clearing the strictly positive denominator. Indeed the second can be written as $(a^*G b)(n^*\operatorname{adj}(G)n)-(a^*n)(n^*b)\det G=0$.

Outside this exceptional set, no Bob basis containing a determined ray $c$ can kill a word. If the other two outcomes annihilated steered rays $Ta,Tb$, their projections onto $c^\perp$ would be orthogonal, since they are perpendicular to the two different axes of the same qubit basis. This would give $a^*F_n(G)b=0$, including when either projection vanishes. Nor can a basis with two coinciding hits kill a word, since that would require $a^*G b=0$ for two distinct reference rays. Only the triple masks remain. They depend just on the input incidence lists. The second set of archived weights is certified against every triple.

### Every displayed equation is proper on the prescribed orbit

For a two-dimensional space and any two nonzero vectors $u,v$, one can orient a positive operator with two prescribed distinct eigenvalues so that $u^*Hv\ne0$. If $u^*v\ne0$, averaging $H$ with the operator obtained by swapping its eigenvalues gives a positive scalar times the identity. If $u,v$ are orthogonal, take the normalized sum and difference of their unit directions as eigenvectors. This proves properness for $a^*G b$ by using their span (or the positive norm when parallel).

For the projected equation, first suppose neither $a$ nor $b$ is parallel to $n$. Give $n$ an eigenvalue of $G$ for which the other two eigenvalues differ. This is possible also with a repeated eigenvalue in the full spectrum. Then $F_n(G)$ has zero action on $n$ and agrees with $G$ on $n^\perp$. Apply the preceding two-dimensional choice to the nonzero projections of $a,b$.

If $a$ is parallel to $n$, fix its phase and scale to take $a=n$; the case $b\parallel n$ follows by conjugation. Choose $e$ along the projection of $b$ onto $n^\perp$, using any unit $e$ there if $b\parallel n$. Give $\operatorname{span}(e,n)$ two different prescribed eigenvalues and mix their eigenvectors so its matrix in order $(e,n)$ is $[g,h;\bar h,k]$ with $h\ne0$. The remaining eigenvector is perpendicular to this plane. Writing $b=b_e e+b_n n$ gives
$$
 n^*F_n(G)b=\bar h b_e+|h|^2 b_n/g.
$$
If $b_e=0$ this is nonzero. If $b_e\ne0$ one can choose the phase of $h$ to avoid cancellation, keeping the eigenvalues fixed. This covers all pairs $a,b$. Each finite zero condition is thus proper on the connected real-analytic unitary orbit of the spectrum. Their union has measure zero and empty interior on that orbit.

The projective conclusions leave exceptional orientations and exceptional maximally entangled realizations open wherever a separate theorem does not exclude them. For mixed states a perfect strategy would have to be perfect on every pure vector in its support. The marginal calculation above applies directly to each full-rank pure component.

## Replay

Run `python3 -B verify.py` in this directory with Python 3.9 or later. The code reconstructs all masks and both sets of integer bounds from the pinned incidence census. No optimization solver is used in replay.

## Nine exceptional orthogonality graphs at maximal entanglement

Additional accidental orthogonalities put an Alice configuration on the exceptional set of the first argument. Fix the **complete internal orthogonality graph** of Alice's rays, including all such pairs. One realizable graph for type 6 and eight inequivalent realizable graphs for type 7 exclude eight Bob bases throughout their entire strata at maximal entanglement. This statement allows all higher-order coplanarities and all complex coordinates consistent with the specified graph. The integer real witnesses and full adjacency lists identify each stratum. Their exact fractional lower bounds range from 163/20 to 9. [Exact strata and weights](strata.json) · [Graph verifier](verify_strata.py)

To check the claim, fix an unknown Bob basis with three labeled outcomes. For each Alice ray record the three-bit mask of Bob outcomes perpendicular to it. On a single Alice basis, the zero entries form one of 25 patterns. Disjoint bases give zero or one zero entry: two zeros in the same row or column of a three-dimensional unitary matrix force a shared ray. Two in different rows and columns leave one potentially nonzero term in the inner product of the two rows, forcing another zero and then a shared ray. Bases sharing exactly one ray give a row with two zeros and two rows with a zero in the shared column. Identical bases give the six permuted diagonal complements.

The verifier assigns one of these patterns to each of the five bases and enforces consistency on shared rays. It uses three additional necessary conditions from the complete orthogonality graph.

1. A two-bit mask identifies the Alice ray with the remaining Bob ray. Every other Alice ray must have the corresponding bit precisely when it is adjacent to this Alice ray. Distinct Alice rays cannot have identical two-bit masks.
2. Two Alice rays having different singleton masks have only one coordinate of common support in the Bob basis. Their inner product is nonzero.
3. If a Bob outcome is orthogonal to two distinct graph neighbours of Alice ray $a$, the outcome and $a$ are both normals to the same plane and coincide. This forces the two-bit mask on $a$.

The resulting mask list can include assignments that have no geometric realization, and contains every geometric Bob column. The integer weight bounds therefore hold uniformly over the indicated strata. The checker verifies each listed integer realization, rules out duplicate graphs under allowed relabellings, and directly checks every mask weight. Run `python3 -B verify_strata.py` alongside the first verifier.
