# Type 6 is excluded and the type 3 overlap interval shrinks

Every complex realization of the five Alice bases of type 6 has a surviving word for any finite collection of Bob POVMs at $I/3$, and throughout the closed marginal operator-norm ball of radius $1/6000$. At $I/3$ the same conclusion holds for any five bases within matched projector operator distance $1/12000$ of a type-6 realization, including perturbations that split repeated rays. Type 6 comprises 1,511,788 archived projective skeletons.

For types 3 and 6 let $u,v$ be rays occurring on disjoint pairs of settings. Write $p=|\langle u,v\rangle|^2$, and call the fifth basis $D$. The previous pair bound was $p\le1/5$ at $I/3$. The new necessary bound for type 3 is **$p<2/15$**. A short analytic argument first gives $p\le p_*$, where $p_*<3/20$ is the unique root on $[0,1/5]$ of
$$
16p(6-3p)=(1-3p)^2(7-3p)^2 .
$$
In type 6 the remaining incidence forces $p\ge1/6$, giving a contradiction. [Earlier free-basis tests](../../round18/transversals/PROOF.md) · [Incidence and exact arithmetic verifier](verify.py)

## Two word tests

Write $r_{ij}=|\langle i,j\rangle|$ for unit rays. A three-ray word excluded at $I/3$ requires
$$
r_{12}^2+r_{13}^2+r_{23}^2+2r_{12}r_{13}r_{23}\le 1.
$$
For four rays set $a=r_{12}r_{34}, b=r_{13}r_{24}, c=r_{14}r_{23}$. Exclusion requires $a^2+b^2+c^2+ab+bc+ca\le1$. Both inequalities allow arbitrary finite POVMs; the four-state test uses qutrit dimension. In particular, if every ray $x$ in an orthonormal basis extends a fixed triple to an excludable four-ray word, and the triple's squared overlaps are $U,V,W$, then
$$
U+V+W+3\sqrt{UVW}\le3.
$$
Sum the squared pairing products over $x$ using completeness. Each summed cross term is at least $\sqrt{UVW}$ by the triangle inequality and the same resolution of the identity. [Three-ray proof](../../round18/transversals/PROOF.md) · [Round 6 four-state theorem and exact certificate](../../round6/rigidity_c2/REPORT.md)

## The disjoint-pair bound for type 3

For $x\in D$ put $A=|\langle u,x\rangle|^2$, $B=|\langle v,x\rangle|^2$ and $m=\max(A,B),n=\min(A,B)$. The three-ray word $(u,v,x)$ requires
$$
m+n+2\sqrt{pmn}\le1-p. \tag{1}
$$
Summing and applying $\sum_{x\in D}\sqrt{AB}\ge\sqrt p$ recovers $5p\le1$.

For $A\ge B$, keep $u$ in both its bases, use $x$ in the fifth, and independently draw one of the two rays perpendicular to $v$ in each of its two bases. The Round 18 averaged four-state bound with $d=|\langle x,(I-P_v)u\rangle|$ is
$$
 2A+2(1-B)(1-p)+2\sqrt A\,d+d^2\le4 .
$$
The reverse triangle inequality gives $d\ge\sqrt A-\sqrt{pB}\ge0$. Substitution, or the same calculation with $u,v$ interchanged if $B>A$, gives
$$
5m+(3p-2)n-4\sqrt{pmn}\le2+2p . \tag{2}
$$

At least one $x\in D$ has $m+n\ge 2/3$ because their sum is two. Set $t=\sqrt{n/m}\in[0,1]$ for that outcome. Using $m\ge2/(3(1+t^2))$ in (1) and (2) gives
$$
4\sqrt p\,t\le(1-3p)(1+t^2),\qquad
2-3p\le5t^2+4\sqrt p\,t .
$$
The coefficient $5+(3p-2)t^2-4\sqrt p\,t$ in (2) is positive since $p\le1/5$. Combining the bounds gives $(6-3p)t^2\ge1$. The function $t/(1+t^2)$ increases on $[0,1]$, yielding the claimed inequality after squaring nonnegative quantities. Its left side increases and its right side decreases on $[0,1/5]$. At $p=0$ the left is smaller, and at $p=3/20$ the left exceeds the right by $54719/160000$.

## Enforcing the signed imbalances of all three free outcomes

The gap from $2/15$ to $3/20$ is excluded by a finite rational calculation. For each fifth-basis outcome write $h=m+n$, $d=m-n$, and $\rho=\sqrt p$. Equations (1) and (2) become
$$
 h+\rho\sqrt{h^2-d^2}\le1-p,\qquad
 (3+3p)h+(7-3p)d-4\rho\sqrt{h^2-d^2}\le4+4p.
$$
The three energies $h$ sum to two. The three signed differences $A-B$ sum to zero, so one of their absolute values equals the sum of the other two. This holds also when one or all differences vanish.

Divide $[2/15,3/20]$ into eight equal closed intervals $[p_0,p_1]$ and $[0,1]$ into bins of width $1/128$ for each imbalance. On a bin $d_l\le d\le d_h$ truncate $d_h$ to $1-p_0$ since $d\le h\le1-p_0$. The first inequality at $p_0$ gives
$$
h\le1-\sqrt{p_0(1-d_h^2/(1-p_0))},
$$
by squaring its nonnegative sides. The second inequality gives twenty linear tests. For $t=i/20$, $1\le i\le20$, take $c=(1/t+t)/2$ and $s=(1/t-t)/2$. Then $\sqrt{h^2-d^2}\le ch-sd$ since $ch-sd\ge0$, $c^2-s^2=1$, and the difference of their squares is $(sh-cd)^2$. Using rational outer bounds $\rho_l\le\sqrt{p_0}\le\sqrt{p_1}\le\rho_h$ gives
$$
 (3+3p_0-4\rho_h c)h+(7-3p_1+4\rho_l s)d_l\le4+4p_1 .
$$
Only positive coefficients on $h$ are used for upper bounds. The verifier keeps the minimum of these bounds and the first test, drops impossible bins where $h<d_l$, and rounds the others up to integer millionths. All square-root enclosures use integer square roots.

For two smaller imbalance bins with lower indices $i,j$, the bin of the largest has lower index between $i+j$ and $i+j+2$ in a closed-cell convention. Enumerating these choices gives a total energy upper bound $1{,}996{,}915/1{,}000{,}000<2$ throughout the full parameter range. This proves $p<2/15$; its optimal feasible value under all word constraints remains undetermined. [Rational envelope calculation](verify.py)

## The additional incidence in type 6

The first two bases are $(s,u,\cdot)$ and $(s,v,w)$ in census labels $(0,1,3)$ and $(0,2,4)$. Thus $u,v,w\in s^\perp$ and $|\langle u,w\rangle|^2=k^2=1-p$. The other basis through $v$ has a qubit pair in $(w,s)$. Choose its ray $h$ with $y=|\langle w,h\rangle|^2\ge1/2$. Select $u$ twice, $w$ in the second basis, this $h$, and each $x\in D$. The fixed triple $u,w,h$ has squared overlaps $k^2,y,k^2y$. The summed four-state inequality requires
$$
 k^2+y+4k^2y\le3 .
$$
It follows that $3k^2+1/2\le3$, hence $p\ge1/6$. This contradicts the type 3 bound, which used only the two disjoint repeated pairs.

## Quantitative version

Suppose each of the fifteen actual projectors is within $\delta$ in operator norm of its matched ideal type-6 projector. Take any trace-one Alice marginal $G$ and set
$$
 e=6\|G-I/3\|_{\rm op}+12\delta .
$$
We prove the exclusion for $e\le1/1000$. For a word with nominal rays $r_i$ and actual rays $r'_i$, an excluding measurement would give a positive decomposition $G=\sum_i X_i$ with $X_i r'_i=0$. This necessity applies to mixed states on Alice and Bob by grouping the conditional Alice operators. Put $Q_i=I-P_{r_i}$ and $G_w=\sum_i Q_iX_iQ_i$. Then $\|X_i-Q_iX_iQ_i\|_{\rm op}\le2\delta\|X_i\|_{\rm op}$ by expanding the difference as $P_{r_i}X_i+Q_iX_iP_{r_i}$ and using $P_{r'_i}X_i=0$. Thus $\|G_w-G\|_{\rm op}\le2\delta$ by summing traces. These new summands give an exact decomposition for the nominal word after grouping its repeated rays. This step also handles different perturbations of the two copies of a shared ray.

The positive matrix $T=3G_w$ satisfies $\|T-I\|_{\rm op}\le e/2$. Normalizing the grouped summands by $G_w^{-1/2}$ gives a qutrit POVM excluding the rays proportional to $T^{1/2} r_i$. For any unit pair, $|\langle r_i,Tr_j\rangle|$ differs from $r_{ij}$ by at most $e/2$, and its normalization denominator lies in $[1-e/2,1+e/2]$. Since the normalized overlap is at most one, it differs from $r_{ij}$ by at most $e$. All comparisons are on individual words; $T$ can vary with the word. Each factor has magnitude at most one. Telescoping the three-state and four-state polynomials shows that the original overlaps satisfy their bounds with respective additive errors $f=12e$ and $q=24e$.

For a complete contradiction with margin, abbreviate $S=\sum_{x\in D}\sqrt{AB}$ and $L=\sum_{x\in D}|A-B|$. Summing the three-state test gives
$$
2\sqrt p\,S\le1+3f-3p,\qquad p\le(1+3f)/5 .
$$
The fixed-triple calculation above gives $p\ge1/6-q$. To constrain $L$, for each $x$ first assume $A\ge B$. For the two possible choices of $h$, write $t_h=|\langle w,h\rangle|$, $H=|\langle w,x\rangle|$, $C=|\langle s,x\rangle|^2$. The three pairing products in the four-ray test are $k|\langle h,x\rangle|,kt_hH,t_h\sqrt A$. Sum both four-state tests, using $\sum_h t_h^2=1$ and $\sum_h t_h|\langle h,x\rangle|\ge H$. This gives
$$
 k^2(3H^2+C)+A+2kH\sqrt A\le2+2q .
$$
Now $H^2+C=1-B$ and $kH\ge\sqrt A-\sqrt{pB}\ge0$. Substitution gives $5A+(3p-1)B-6\sqrt{pAB}\le1+p+2q$. If $B>A$, exchange the labels $u,v$ and the roles of their settings. Summing over $x$, using $\sum m=1+L/2$, $\sum n=1-L/2$, yields
$$
1+(3-3p/2)L\le6\sqrt p\,S+6q\le3(1+3f-3p)+6q .
$$
At $e\le1/1000$ the overlap bounds give $107/750\le p\le259/1250$ and $\sqrt p>3/8$. Consequently $S\le304/375$ and $L\le2420/6723$. But $S\ge\sum n=1-L/2$ forces $L\ge142/375>2420/6723$. The contradiction establishes the stated uniform neighbourhood.
