# A finite winning pattern and its complex lifting obstruction

Take the five Alice basis IDs $[0,30,154,384,515]$ and the six Bob basis IDs $[5,2,59,266,188,155]$ in the lexicographically sorted $\mathbb F_{25}$ basis table. Within a basis use increasing ray IDs. There are 66 labelled zero joint amplitudes at the identity state. Every one of the $3^{11}=177147$ deterministic strategies chooses at least one zero. Even when one retains only enough of those 66 zeros to defeat all deterministic strategies, **every such set of required zeros is impossible for projective qutrit measurements at maximal entanglement over $\mathbb C$**. Additional zero amplitudes or coincidences are allowed in this obstruction. [Finite plane](../control25/verify.py) · [Zero-set and complex replay](verify.py)

## A positivity identity

Use the conjugated Alice rays and the original Bob rays, so every required zero becomes Hermitian orthogonality. Number the 33 outcome slots in order, three per basis, with Alice first. Call Alice's first basis $e_1,e_2,e_3$, and set $W=e_1^\perp$. Define the following unit rays by slot.

| Symbol | Slot | Finite ray ID |
|---|---:|---:|
| $A$ | 3 | 3 |
| $B$ | 6 | 16 |
| $C$ | 14 | 521 |
| $D$ | 11 | 508 |
| $C'$ | 16 | 511 |
| $D'$ | 20 | 516 |

The lemma uses just these hypotheses. $A,B\perp e_2$. The four rays $C,D,C',D'$ lie in $W$, with $C'\perp C$ and $D'\perp D$. The other two slots 4,5 in the basis of $A$ are respectively perpendicular to $D,C'$. The other two slots 7,8 in the basis of $B$ are perpendicular to $C,D'$.

Put $L_A=P_W(I-P_A)P_W$ on $W$. Expanding $I-P_A$ by means of slots 4,5 gives $\langle C',L_A D\rangle=0$. Thus $L_A D\in C$, including the possible zero vector. Similarly $L_B C\in D$. In the ordered basis $e_2,e_3$ these operators are $\operatorname{diag}(1,\alpha)$ and $\operatorname{diag}(1,\beta)$, with $\alpha=|\langle e_1,A\rangle|^2$ and $\beta=|\langle e_1,B\rangle|^2$ in $[0,1]$.

If $D$ has nonzero $e_2$ coefficient, so does $C$. Write them as lines through $(1,d)$ and $(1,c)$. Then $c=\alpha d$ and $d=\beta c$. Either $c=d=0$ or $\alpha\beta=1$, which forces $\alpha=\beta=1$ and $c=d$. The converse condition on the $e_2$ coefficient follows from $L_B C\in D$. When neither line has such a coefficient both equal $e_3$. In all cases, **$C=D$**. This implication uses positivity in the complex inner product.

For the full finite pattern, any Bob slot sharing a finite label with an Alice slot is forced equal to it in a complex realization by perpendicularity to the other two Alice outcomes in that basis. Once the lemma identifies 521 and 508, the following pairs of finite labels must also coincide. In each row both are perpendicular to the two rays in the right column, which are themselves perpendicular. Each pair therefore spans the same one-dimensional common perpendicular. Subsequent rows use the preceding identifications.

| Identified labels | Two perpendicular witnesses |
|---|---|
| 19 and 508 | 95, 98 |
| 19 and 505 | 0, 524 |
| 6 and 95 | 16, 19 |
| 6 and 19 | 57, 98 |

The last two rows force $19=95$, contradicting the orthogonality of these rays in Bob's fifth basis.

## Every cover-preserving weakening

For each classical strategy form the bit mask of the forbidden coincidences it selects. A set of required zeros defeats every strategy exactly when it hits every mask. Singleton masks force 26 zeros. After removing strategies already hit by those zeros, the remaining 40 optional zeros appear in 2,917 distinct masks. Removing inclusion-redundant masks leaves 88 clauses. The program enumerates their minimal hitting sets, adding one clause at a time. Each previously minimal set that misses a new clause is extended by one incidence in that clause. An extension is minimal precisely when each of its bits uniquely hits some processed clause. Including the mandatory bits gives the following complete list of cardinalities.

| Zeros in a minimal set | Distinct sets |
|---:|---:|
|46|880|
|47|4,060|
|48|7,068|
|49|6,024|
|50|3,534|
|51|1,584|
|52|438|
|53|96|
|54|21|

For each of these 23,705 sets the geometric replay starts with 33 separate rays, the within-basis orthogonalities and the required cross zeros. It propagates equalities when two rays share a pair of perpendicular neighbours, and applies the positivity identity whenever all its listed hypotheses hold. If two slots share two neighbours whose mutual relationship is unknown, it branches. Either the neighbours coincide or the original slots lie in their one-dimensional common perpendicular and coincide. Every equality preserves all known perpendicularities. Each branch ends with a nonzero ray forced perpendicular to itself. An unresolved branch makes the verifier fail. The largest proof tree has nine nodes. Since every covering subset contains a minimal one, the obstruction applies to every covering subset of these 66 incidences. [Inference checker](check_cores.cpp)

The result concerns this finite pattern and its covering subsets. Searching for a configuration that needs new cross-zero incidences to supply its classical obstruction is a different lifting question. The argument uses the maximally entangled projective qutrit model so that both parties supply ordinary orthonormal bases of the same complex three-space.

Run `python3 -B verify.py` from this directory using stock Python and a C++17 compiler with 64-bit bit-count operations.
