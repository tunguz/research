# Physical marginals with unequal top weights

Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. Write
$$
 G=21\rho_A=5I+5aa^*+bb^*,\qquad \|a\|=\|b\|=1,\qquad a^*b=0 .
$$
The coordinates below describe **all** marginal eigenbases at the spectrum $(5,6,10)/21$. The identities themselves do not exclude a game. They supply admissibility tests and uniform bounds for the companion-plane verifiers.

## Physical domain in eigenvector coordinates

Use
$$
 k=10-G_{ww},\quad Z=|b_w|^2=ko,\quad
 d=(G_{uu}-G_{vv})/2,\quad q=(|a_u|^2-|a_v|^2)/2 .
$$
Swapping $u,v$ changes both $d,q$ to their negatives. One may require $d\ge0$, with either sign of $q$ allowed. Set
$$
 s=(k+Z)/5,\quad C=1-s=|a_w|^2,\quad
 X=(11+k)/2,\quad x=X+d,\quad y=X-d,\quad W=10-k .
$$
Thus $x,y,W$ are the diagonal entries of $G$. For $k=0$ the exact conditions are $q=0$, $|d|\le1/2$. Here $a=w$, $b$ is arbitrary in the repeated plane, and $o$ may be set to zero.

**For $k>0$ the following conditions are necessary and sufficient.** Require $0\le o\le1/4$, $s\le1$, and put
$$
 t=Z/s=5o/(1+o),\quad r=2q/s,\quad
 A=(k-1+2t)/2,\quad B=Ct(1-t).
$$
Then require
$$
 |r|\le1,\qquad F=B(1-r^2)-(d-Ar)^2\ge0.\tag{1}
$$
Indeed $Z\le s$ by orthonormality. After choosing phases let $l_\pm=\sqrt{(1\pm r)/2}$. We can write
$$
 a=(\sqrt{s}\,l_+,\sqrt{s}\,l_-,\sqrt C),\qquad
 b=\sqrt t(\sqrt C\,l_+,\sqrt C\,l_-,-\sqrt s)
     +e^{i\phi}\sqrt{1-t}(l_-,-l_+,0).
$$
The two indicated vectors spanning $a^\perp$ are orthonormal. Substitution gives
$d=Ar+\sqrt{B(1-r^2)}\cos\phi$, exactly (1). When the square root is zero, every phase gives the required value. An alternative form uses
$$
 D=A^2+B=(1-k)^2/4+4ko,\qquad
 DF=B(D-d^2)-(Dr-Ad)^2 .
$$
The undivided test (1) also works at $D=0$.

## Entries and cofactors

Rephase $u,v$ independently so
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\h&g&W\end{pmatrix},\qquad h,g\ge0.
$$
Use $i=u,v$ with sign $\epsilon_i=+1,-1$, respectively. Put $h_u=h$, $h_v=g$, $H_i=h_i^2$ and
$$
 z=20q,\quad L=5-4o-k,\quad M=kL/2,\quad E=z-kd,\quad j=15+4o .
$$
Then
$$
\begin{aligned}
 |c|^2&=D-d^2, & H_i&=M+\epsilon_i E,\\
 (G^2)_{ww}&=100-jk,&
 (G^2)_{ii}&=(61+jk)/2+\epsilon_i(11d+z),\\
 |(G^2)_{uv}|^2&=(11-jk)^2/4+704ko-(11d+z)^2,\\
 J_i:=|(G^2)_{iw}|^2
 &=\frac k2\left[1125-404o-j(jk+22\epsilon_i d)\right]+\epsilon_i(240-jk)z .
\end{aligned}
$$
For the other repeated index $i'$ two useful alternatives are
$$
 (G^2)_{ii}=X^2+D+H_i+\epsilon_i(11+k)d
 =\frac{61+20k-k^2}{2}-H_{i'}+\epsilon_i(11+k)d .
$$
To derive these, compute the diagonal of $G^p$ from the three eigenvalues and the weights
$|a_i|^2=s/2+\epsilon_i q$, $|b_i|^2=(1-Z)/2+\epsilon_i(d-5q)$. The $ww$ cofactor of $G^p$ comes from the same weights with eigenvalues $60^p,50^p,30^p$ in place of $5^p,6^p,10^p$. It determines the squared $uv$ modulus. Subtracting that modulus and the squared $ii$ entry from $(G^{2p})_{ii}$ determines the squared $iw$ modulus.

Let $N=\operatorname{adj}G=60I-30aa^*-10bb^*$, $\beta=3-2o$, $\eta=10d-z$. With the $u$ plane retained, the [same-outcome elimination](../../round34/moment/PROOF.md#same-outcome-bounds) uses
$$
 \Delta=xW-h^2=N_{vv},\qquad
 m=hg-Wc=N_{uv},\qquad n=xg-\bar c h=-N_{vw}.
$$
Because $\operatorname{adj}N=300G$,
$$
\begin{aligned}
 N_{ii}&=55-k\beta-\epsilon_i\eta, &N_{ww}&=30+2k\beta,\\
 |m|^2&=(5-k\beta)^2+200ko-\eta^2,\\
 |n|^2&=10k[9-16o-k\beta^2/5+2\beta d]-(30+2k\beta)z.
\end{aligned}
$$
The other orientation follows by changing the signs of $d,z$. In particular $50-5k\le N_{ii}\le60$, since $|a_i|^2\le s\le k/4$ and $|b_i|^2\le1-|a_i|^2$. For $0\le k\le1$, $|m|\le5+5k/2$ follows from $(5-5k/2)^2+50k=(5+5k/2)^2$.

## Phase and coupling circles

The determinant fixes
$$
 \tau=\Re(G_{uv}G_{vw}G_{wu})=
 (300-xyW+xH_v+yH_u+W|c|^2)/2 .
$$
Writing $P_i=\Re(\overline{G_{iw}}(G^2)_{iw})$ gives
$$
\begin{aligned}
 P_i&=(G_{ii}+W)H_i+\tau
     =11H_i+10kC+\epsilon_i\left((9-k)z/2-10sd\right),\\
 H_iJ_i-P_i^2&=|c|^2 H_u H_v-\tau^2=100s^2 F .
\end{aligned}
$$
For the second line at $k>0$, $G^2=11G-30I+20aa^*$ and the eigenvector parametrization show that the squared imaginary part of $\overline{G_{iw}}(G^2)_{iw}$ is $100s^2F$. Equivalently $s^2 F=4T_u T_v-(T_w-T_u-T_v)^2$ for $T_i=|a_i|^2|b_i|^2$, by the triangle formed by the three summands of $a^*b=0$. The signs of the two imaginary products are opposite. For $h_i>0$, division by $h_i$ gives the actual real and imaginary components. The next representation avoids division by either coupling.

Assume $M>0$ and put
$$
 e=E/M=\frac{h^2-g^2}{h^2+g^2},\quad
 p=\frac{4o(4-k)}{L},\quad \nu=\frac{k-1}{2}+p,\quad
 \mu=15+p,\quad R=\sqrt{D-\nu^2}.
$$
Then $\tau=M(\nu-de)$ and $L^2R^2=80Co(1-4o)$. Given $k,o$ as above, **the exact admissible domain in $(e,d)$** is
$$
 |e|\le1,\qquad R^2(1-e^2)-(d-\nu e)^2\ge0.\tag{2}
$$
For necessity rotate the repeated plane to the orthonormal pair
$(h,g)/\sqrt{2M},(g,-h)/\sqrt{2M}$. The first diagonal in that basis is
$X+de+\tau/M=X+\nu$, so the rotated matrix takes the form
$$
 \begin{pmatrix}
 X+\nu & R\bar\omega & \sqrt{2M}\\
 R\omega & X-\nu & 0\\
 \sqrt{2M}&0&W
 \end{pmatrix},\qquad |\omega|=1.
$$
Its off-diagonal magnitude follows from the $ww$ cofactor. Conversely for every unit $\omega$ this matrix has trace $21$, sum of principal minors $140$ and determinant $300$, hence spectrum $(5,6,10)$. Its $ww$ entries in powers one and two determine $C,Z$ uniquely. Rotating back gives
$$
\begin{aligned}
 d&=\nu e+R\sqrt{1-e^2}\Re\omega,\qquad
 c=\nu\sqrt{1-e^2}-eR\Re\omega+iR\Im\omega,\\
 (G^2)_{uw}&=\mu h+Rg\omega,\qquad
 (G^2)_{vw}=\mu g-Rh\omega .
\end{aligned}\tag{3}
$$
Every point in (2) has such a phase. The top imbalance is recovered as $q=(Me+kd)/20$. The formulas include $e=\pm1$ with an arbitrary choice of phase for the coordinate having zero coupling. If $M=0$, both couplings vanish and $w$ is an eigenray. The test (1) or the separate $k=0$ rule still applies.

### Bounds independent of the middle weight

For $k<4$, $0\le p\le1$ and
$$
 L=\frac{(5-k)(4-k)}{4-k+p},\qquad
 R^2=p(1-p)\frac{4+p}{4-k+p}\le a_0p(1-p),\qquad a_0=\frac4{4-k}.
$$
By (3) and Cauchy–Schwarz,
$$
 \left|(G^2)_{iw}-\frac{31}{2}h_i\right|
 \le |p-1/2|h_i+\sqrt{a_0p(1-p)}h_{i'}
 \le\frac12\sqrt{H_i+a_0 H_{i'}} .
$$
Here $(p-1/2)^2+p(1-p)=1/4$. Also $|\Im(G^2)_{iw}|\le \sqrt{a_0}\,h_{i'}/2$. Intersect these bounds with the disk of center $(G_{ii}+W)h_i$ and radius $|c|h_{i'}$ from direct multiplication. Since $N=G^2-21G+140I$, the first disk translated by $-21h_i$ bounds $N_{iw}$ around $-11h_i/2$. These bounds remain valid at $k=0$, where their two sides vanish.

## Sharp ranges from one compression

There is a second way to eliminate $o$. Fix $k<4$, $d$ and $h\ge0$ and compress $G$ to $\left(\begin{smallmatrix}x&h\\h&W\end{smallmatrix}\right)$. Put $S=x+W$ and
$$
 A_5=(x-5)(W-5)-h^2,\quad A_6=h^2-(x-6)(W-6),\quad
 A_{10}=(10-x)k-h^2 .
$$
For $0\le k<4$ the exact feasibility test is $A_5,A_6,A_{10}\ge0$. Indeed $W>6$ so these signs are equivalent to the two compression eigenvalues satisfying $5\le\lambda_-\le6\le\lambda_+\le10$. Interlacing is necessary. For sufficiency, in that eigenbasis a bordering column with squared moduli
$$
 b_-^2=\frac{P(\lambda_-)}{\lambda_+-\lambda_-},\qquad
 b_+^2=\frac{-P(\lambda_+)}{\lambda_+-\lambda_-},\qquad
 P(t)=(t-5)(t-6)(t-10)
$$
exists by the signs. The bordered matrix with last diagonal $y$ has characteristic polynomial $P$ because the leading two coefficients agree and the evaluations agree at both distinct compression eigenvalues.

Put $\Gamma=(W-x)^2+4h^2$, $U=\Delta+yS-140$, $B_*=-P(\lambda_-)-P(\lambda_+)$ and $R_*^2=A_5A_6A_{10}/\Gamma$. These equal $\Gamma=(\lambda_+-\lambda_-)^2$, $U=b_-^2+b_+^2$, $B_*=\sqrt\Gamma(b_+^2-b_-^2)$ and $R_*^2=b_-^2 b_+^2$. To evaluate them directly use
$$
 U=(1-k)^2/4-d^2+k(5-k)-h^2,\quad
 B_*=(W-x)U+2(x-5)(x-6)(10-x)-4dh^2 .
$$
In the original basis the squared moduli and product of the bordering entries obey
$$
\begin{aligned}
 c_0&=\frac12\left(U-\frac{(W-x)B_*}{\Gamma}\right),\qquad g_0=U-c_0,\qquad t_*=R_*\cos\psi/\sqrt\Gamma,\\
 |c|^2&=c_0+2h t_*,\qquad g^2=g_0-2h t_*,\\
 \Re(cg)&=hB_*/\Gamma+(W-x)t_*,\qquad \Im(cg)=R_*\sin\psi.
\end{aligned}
$$
To see this, use compression eigenvectors $(\cos\alpha,-\sin\alpha),(\sin\alpha,\cos\alpha)$ with $\cos(2\alpha)=(W-x)/\sqrt\Gamma$, $\sin(2\alpha)=2h/\sqrt\Gamma$. Rotate the column $(b_-e^{i\psi},b_+)$ back and use a common phase to make the second component real nonnegative. Thus the indicated ranges are attained, including cases where $R_*=0$. Adding $(x+W)h$ gives the real and imaginary parts of $(G^2)_{uw}$. The cofactor moduli $|m|^2,|n|^2$ vary by $+2h\Delta t_*,-2h\Delta t_*$ from their respective values at $t_*=0$.

## Exact replay

Run `python3 -B round35/identities/verify.py` from the project directory. The [checker](verify.py) uses the standard library and expands polynomials with rational coefficients. It derives the matrix entries independently from spectral diagonals and cofactors. Every claimed polynomial equality in the checks requires an empty coefficient dictionary after subtraction. The main checks use independent variables $k,o,d,q$, clearing denominators before comparing the ellipse and circle formulas. The interlacing checks use independent variables $k,d,h,t_*$. No feasibility decision is inferred by sampling parameters.
