# Type 3 when the fifth basis is unbiased to the adapted axes

Let $u,v$ be the two repeated rays on disjoint pairs of Alice settings. The following result allows every relative angle and every complex rotation of the four companion pairs. Take the three orthogonal axes $v$, the direction in $\operatorname{span}(u,v)$ perpendicular to $v$, and the normal to this plane. If the fifth basis is unbiased to these axes, arbitrary finite Bob POVMs fail. The same result holds with $u$ and $v$ exchanged. The closed robustness bound is **$\|G-I/3\|_{\rm op}+2\delta\le1/1440$**, where $\delta$ bounds the displacement of each actual projector from its matched nominal one. Mixed states with these marginals and independently split repeated rays are covered. Coincident anchors have already been excluded by the three-ray bound below.

As in the [general disjoint-pair proof](PROOF.md), take $e=6\|G-I/3\|_{\rm op}+12\delta\le1/240$. For any nominal shortened word the three-ray inequality has additive slack $f=12/240$, and the four-ray inequality has slack $24/240=1/10$. Sum the three-ray tests for $(u,v,x)$ over the complete fifth basis. With $p=|\langle u,v\rangle|^2$ this forces $p\le(1+3f)/5<1/2$.

Order the axes as $(\widehat{(I-P_v)u},z,v)$, where $z$ is the normal. By rephasing axes and rays and reordering outcomes, every unbiased basis has columns $(1,\omega^j,\omega^{-j})/\sqrt3$, $0\le j<3$, for a primitive cube root of unity $\omega$. Indeed one can make the first row and column constant; two unit complex numbers with sum $-1$ must be $\omega,\omega^2$, and the third row is then fixed by orthogonality. Write $u=(1,0,\bar s)/\sqrt{1+|s|^2}$, so $p=|s|^2/(1+|s|^2)$. Cycling the free columns by a diagonal change of coordinates rotates $s$ by $\omega$, and conjugation reflects its phase. We may assume $\operatorname{Re}s,\operatorname{Im}s\ge0$.

For each free outcome $x$, $B=|\langle v,x\rangle|^2=1/3$. The three values of $A=|\langle u,x\rangle|^2$ include one at least $(1+\sqrt{p(1-p)})/3$, because one of three equally spaced phase cosines is at least $1/2$. If $1/9\le p<1/2$, this gives $A\ge13/30$. Then $p+A+B+2\sqrt{pAB}>1+f$, contradicting the nominal three-ray test. Hence $p<1/9$ and $|s|^2<1/8$.

In the plane perpendicular to $v$ describe the two companion bases by complex slopes $H,K$ with $|H|\le|K|\le1$, as in the general proof. For $w=\omega^j$ put
$$
 T=(|1+\bar H K|,|H-K|),\quad U_H=(1,|H|),\quad X_H=(|1+\bar H w|,|w-H|),
$$
and similarly for $K$. For the nominal word choosing $u$ twice, outcomes $i,l$ in the two companion bases through $v$, and the free ray indexed by $j$, the three opposite-pair products have numerators
$$
 |1+s\bar w| T_{i\mathbin{\rm xor}l},\qquad (U_H)_i(X_K)_l,\qquad (X_H)_i(U_K)_l .
$$
Their common denominator is $N=\sqrt{3(1+|s|^2)(1+|H|^2)(1+|K|^2)}$. If these numerators are $a,b,c$, it suffices to show $10(a^2+b^2+c^2+ab+bc+ca)>11N^2$ for at least one of the twelve words.

The verifier bisects six real coordinates over the closed product $[-1,1]^4\times[0,36/100]^2$ with its upper endpoint rounded outwards. It uses unsigned lower bounds on all complex moduli, an upper bound on the denominator squared, and encloses $\sqrt3/2$ by integer square root. Boxes disjoint from the slope and $|s|^2$ constraints are discarded. On every other accepted box it checks a single word with strict margin. All **1,751,202** closed leaves pass at depth at most 39. The remaining two companion rotations do not enter the calculation: their settings both select the shared $u$. [Integer verifier](qubit_boxes.cpp) · [Replay including the high-$p$ reduction](verify.py)
