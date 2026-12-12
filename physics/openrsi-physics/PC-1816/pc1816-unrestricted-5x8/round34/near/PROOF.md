# Near the common perpendicular

Use the [Round 34 notation](../README.md). We exclude $0\le k\le2/25$, where $k=10-G_{ww}$ and $G=21\rho_A$. The proof uses a subset of the [Round 32 two-plane certificates](../../round32/joint/PROOF.md).

In the equal-weight frame, write $s=1-C$, $Z=|b_w|^2=s\theta$, and $d=\big||b_u|^2-|b_v|^2\big|/2$. We have $k=5s-Z\ge4s$, so $C\ge49/50$ on this band. Let $h_-,h_+$ be the smaller and larger magnitudes of $G_{uw},G_{vw}$. For $k>0$ set $y=Z/k\in[0,1/4]$. Then
$$
 h_\pm^2=\frac{k}{2}(5-4y-k\pm2d).
$$
Indeed, $\|(G-10I)w\|^2=25s-9Z$, so the sum of the two squares is $5k-4Z-k^2$. To find their difference, use $a^*b=0$ and $a_u=a_v=\sqrt{s/2}$. This gives
$$
 2\sqrt{s/2}\,\Re((b_u-b_v)\overline b_w)
 = -\frac{s}{\sqrt C}(|b_u|^2-|b_v|^2).
$$
Expanding $|5\sqrt{sC/2}+b_i\overline b_w|^2$ now shows that the larger diagonal of $bb^*$ has the **smaller** coupling, and $h_+^2-h_-^2=2kd$.

Since $2d\le1$,
$$
 h_+^2\le3k\le6/25<1/4,\qquad
 \frac{h_-^2}{h_+^2}\ge\frac{4-2/25-1}{4-2/25+1}
 =\frac{73}{123}>\frac9{16}.
$$
If $k=0$ both couplings vanish. Thus the closed sector
$$
 0\le h_1,h_2\le1/2,\qquad 3h_1\le4h_2,\quad 3h_2\le4h_1
$$
suffices in either order. Round 32 orders the repeated rays by the smaller diagonal share $p$ in the Schur complement of $G-5I$. We allow the entire interval $0\le p\le1/2$.

The [verifier](verify.py) selects the 415 boxes in the [earlier archive](../../round32/joint/cells.txt) that can intersect this sector. It divides both coupling axes at all box endpoints, then merges the $p$ intervals above each elementary rectangle that could meet the interior of the sector. The finite union of boxes is closed and the sector is the closure of its interior, so this includes all boundaries and the origin. Each selected box is checked again by the [integer Schur verifier](../../round32/joint/verify.cpp), including the complete cross product of the two lists of local forms. The replay covers 21,047,787 pairs of closed axis patches and 10,181,061 joint forms.

Run `python3 -B round34/near/verify.py` from the project directory.
