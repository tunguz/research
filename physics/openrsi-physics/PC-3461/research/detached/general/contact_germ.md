# A moving angular constant at the affine double end

This lemma supplies the **finite cut** for a small-curvature exclusion.
It extends [the polar estimate](../../../POLAR_STABLE.md) in two ways.
The cut now moves arbitrarily far down the nearly affine segment as
the initial curvature decreases, and the variation may change \(K\).
All estimates below concern the actual regular shot through the cut.
An infinite-time transversality estimate for varying \(K\) is a separate
step. [A companion script](contact_germ.py) checks algebra and selected
numerical margins.

## Data at the cut

Take a stable half-line, \(Q_x(0)=1,\ g=G(0),\ v=G_x(0)\),
\(\lambda=G_{xx}(0)=-S\). Write
\[
 K=8m^3(1-m)^2(1-2m),\quad 1/256\le a=3m-1<1/2,\qquad
 |\lambda|=\epsilon^{100},\qquad 0<\epsilon\le10^{-50}.
\]
Assume
\[
     |g-(1-2m)|,\ |v-a^2|\le\epsilon^9 .                       \tag{1}
\]
Use the variables of [the uniform tests](../../../ADS_UNIFORM_BLOCKS.md),
except that \(a=3m-1,\ z=1-ax\) retain their meanings here.
Set \(dt=\sqrt{a/Q}\,dx,\ t(0)=0\), and take the base time \(i\)
at \(z=\epsilon\). Let \(\delta\) denote variation at fixed \(x\)
and \(\Delta\) at fixed \(t\). In particular, the varied endpoint
is evaluated at the **same time \(i\)** even if \(a\) varies.

Use either of the following directions or any convex combination.

* \(a^2X\) in [the slope coordinates](slope_contact.md), so
  \((\delta g,\delta v,\delta\lambda)=(0,a^2,0)\).
* The fixed-\((K,c)\) direction from
  [the polar estimate, §1](../../../POLAR_STABLE.md#1-a-direction-in-the-axis-plane)
  normalized by \(\delta v+3a\delta g=a^2\).

**Lemma.** The state and field satisfy every inequality in (3) of
the uniform tests, with \(\delta\) there interpreted as \(\Delta\).
More precisely,
\[
\begin{aligned}
 |R_i+1|&\le2\epsilon,& |u_i|&\le40\epsilon,& |l_i|&\le5\epsilon,\\
 8\epsilon&\le p_i\le21\epsilon,&
 \epsilon&\le q_i=\sqrt{Q_i}\le17\epsilon,\\
 |\lambda|\epsilon^3&\le A_i\le10^8|\lambda|\epsilon^{-4},\\
 |\Delta m|&\le50a,&
 \Delta R_i&\ge0.49/\epsilon^2,\\
 |\Delta\alpha_i|&\le0.51 A_i/\epsilon^2,&
 |\Delta p_i|&\le6p_i/\epsilon^2 .
\end{aligned}                                                   \tag{2}
\]
In particular \(|\Delta m|<10^7\). The estimates for \(A_i\) are
uniform even for arbitrarily small \(\epsilon\).

## Volume-coordinate estimates

With \(P=v+2g(1-g)\) the axis equation is
\(K=2gP[\lambda+2(1-g)(P-g)]\). On (1), §1 of the polar estimate
applies since \(\epsilon^9<10^{-260}\). Thus \(1<K_v/g<20\).
For \(a^2 X\),
\[
 \delta m=-\frac{a^2K_v}{8m^2(1-m)a(3-4m)} .
\]
Since \(g<1,\ m\ge1/3\), this gives \(|\delta m|\le50a\).
In the second direction \(\delta m=0\). By linearity and the bounds
in that section, all permitted fields satisfy
\[
 \left|\beta\right|=\left|\delta a/a\right|\le150,\qquad
 1\le d=\delta v/a^2\le6,\quad |\delta g|\le20g,\quad
 |\delta\lambda|\le10^{10}|\lambda|,\quad \delta v+3a\delta g=a^2 .
\]
Consequently the affine variations \(g_1,Q_1\) are exactly (2) of
the polar estimate. In particular \(Q_1/\bar Q=(1-z)(1-dz)/z^2\)
where \(\bar Q=xz^2,\ \bar G=m-az\).

We use (3) of the polar estimate for
\(Y=G_{xx}/\lambda,\ W=G_{xxx}/(G\lambda),\
 Z=(Y,\sqrt{QG/10}\,W),\ D=(\delta Y,\sqrt{QG/10}\,\delta W)\).
The second and third rows of (4) there, including the stronger
\(|\delta Q-Q_1|\le10^{-10}a^2x^3 z\), still hold throughout
\(\epsilon\le z\le1\). Replace just the first row by
\[
               |Z|\le z^{-6},\qquad |D|\le10^5 z^{-9}.         \tag{3}
\]
Indeed bootstrap the stated second and third rows. Then the bounds
on \(b,\omega,B=\delta Q/Q,B_x,\delta G/G\) in §2 there are
unchanged. Use the propagator bound \((z(s)/z(x))^6\) from \(s\)
to \(x\), since \(b\ge-5.001a/z\). This gives the first estimate
in (3) and
\[
 |D(x)|\le z^{-6}\int_0^x(108/\sqrt{s}+180a)z(s)^{-3}\,ds
        \le10^5 z^{-9}.
\]
This avoids any fixed upper bound on \(z^{-0.001}\).
Integrating \(G_{xx}=\lambda Y\) and its variation gives, for \(x\le256\),
\[
 |G_x-a^2|\le2\epsilon^9,\quad |G-\bar G|\le10^3\epsilon^9,\quad
 |\delta G_x-\delta v|\le10^{13}\epsilon^{91}.
\]
The last bound is below \(10^{-10}a^2z\).
Now \(Q_{xx}=6G-2\) gives
\(|Q-\bar Q|\le3\cdot10^3 x^2\epsilon^9\),
\(|Q_x-\bar Q_x|\le6\cdot10^3 x\epsilon^9\).
Integrating its variation in the same way closes all bootstraps,
including the stronger estimate for \(\delta Q\).
Near zero the inequalities start by regularity and the initial jets.

## Angular mode and time variation

On \(\epsilon\le z\le1/2\) use (5), (6) and (9) of the polar
estimate. These identities and unvaried estimates follow with the
same bounds since \(Q|G_{xx}|/G\le10^{-10}az^2\) by (3).
In particular
\[
 \alpha=\frac{\lambda Q}{aG} M_0 Z,\qquad
 \|M_0\|,\|M_0^{-1}\|\le20,\qquad G\ge0.249 .
\]
The lower estimate in §3 there extends all the way to \(i\).
Indeed \(Y(1/10)\ge1/2\) by the integrated equation for \(W\),
then \(b\le2.51/x\) yields
\[
      |Z|\ge\tfrac12(10x)^{-2.51}\ge\tfrac12(2560)^{-2.51}
            >10^{-10}
\]
for \(1/10\le x\le x_i\). Using
\(Q_i=(1-\epsilon)\epsilon^2(1+r)/a,\ |r|\le10^{-12}\epsilon\)
gives both bounds for \(A_i\) in (2), along with those for \(q_i\).

The moving time scale changes the polar variation formulas to
\[
 \Delta=\delta+w\,d/dt,\qquad
 w=w_0-\beta t/2,\quad w_0=\tfrac12\int_0^t B\,dt,\qquad
 \Delta R=\frac{\delta Q_x}{2\sqrt{aQ}}-\tfrac R2(B+\beta)+w\dot R .
                                                               \tag{4}
\]
Here \(R=Q_x/(2\sqrt{aQ})\). In fact \(\delta t=-w\) by
differentiation of the time integral, and \(\Delta\) commutes
with the dot. As before \(|B|\le6(1-z)/z^2,\ |w_0|\le2/z^2\).
Integration from the axis gives \(t\le(1+10^{-10})\log(4/z)\le2/z\)
for \(z\le1/2\). Using \(|\dot R|\le8z\) and the estimate (7)
there for the terms independent of \(\beta\) gives
\[
 |w|\le(2+200z)/z^2,\qquad
 \left|\Delta R-\frac1{2z^2}\right|\le2000/z.                  \tag{5}
\]
This proves the sign and quantitative lower bound for \(\Delta R_i\).

For the initial relative norm at \(z=1/2\) we use
\[
             T=|\Delta\alpha|/A\le10^{22}.
\]
Indeed \(|\delta Z|\le |D|+17|Z|\) as in §3 there, since \(B\)
and \(\delta G/G\) retain the same bounds. Also
\[
 \delta H=H(B/2-\beta/2+\delta G_x/G_x-\delta G/G),
 \quad H=\sqrt{Q/a}\,G_x/G .
\]
At this cut \(|\delta R|\le200,\ |\delta H|\le200\).
Use \(|\delta k/k|\le75,\ |\delta\sigma/\sigma|\le50,\
|\delta D_0|\le50\) in the two triangular maps of (6) there,
where \(k=\sqrt{a/2},\ \sigma=\sqrt{3-4m},\ D_0=4-2m\).
The product rule gives \(\|\delta M_0\|\le10^8\).
Thus the relative error is at most
\[
 400(10^5\,2^9\,10^{10}+17)+20\cdot10^8+
       10^{10}+12+150+21+408\cdot40,
\]
using \(|\dot\alpha|\le40A\) for the time correction.

## Propagation of the relative norm

To vary the angular system in (9) of the polar estimate, first use
\[
\begin{gathered}
 |\Delta G|\le120a/z,\quad |\Delta G_x|\le7a^2,\quad
 |\Delta G_{xx}|\le a^2,\quad
 |\Delta Q/Q|\le(10+400z)/z^2,\\
 |\Delta H|\le10^3/z,\qquad |\Delta L|\le10^5a/z,\qquad
 |\Delta F_0|\le10^3/z .                                     \tag{6}
\end{gathered}
\]
For \(G\) use \(|\delta G|\le8a,\ |\dot G|\le1.01az\) and (5).
For \(G_x,G_{xx}\), apply (3), the bounds on \(\delta\lambda\),
and \(|\dot G_{xx}|\le\sqrt{10G/a}\,|\lambda||Z|\).
For \(Q\) use \(B+2Rw\). In detail,
\[
 |\Delta H/H|\le (5+200z)/z^2+83+500a/z.
\]
Together with \(|H|\le1.43z\) this proves the bound on \(\Delta H\).
In \(B_0=QG_{xx}/(aG)\) the differentiated \(G_{xx}\) costs
\(Qa/G\le5z^2\). The remaining terms cost at most
\(10^{-10}z^2(210/z^2+150+500a/z)\).
Substitute in \(L=2-2G+a(2RH+B_0-H^2)\) and differentiate
\(F_0=3(G-m)/a\) to get (6).

In the angular system retain \(\|\mathcal E\|\le7z\) and use
\[
 \|\Delta\mathcal E\|\le10^9/z,\qquad
                 |\Delta(\sigma/k)|\le10^5 .
\]
For example write \(r_0=2kR,\ e_0=(L-L_0)/(kD_0)\).
Then \(|r_0|\le1,\ |\Delta r_0|\le2000/z^2,\ |e_0|\le z,\)
\(|\Delta e_0|\le10^5/z\) by (5), (6) and \(a/k\le1\).
The row of \(g_0\) in (9) there is
\((-e_0,-(r_0 e_0+H)/\sigma)\), whose derivative has norm
at most \(3\cdot10^5/z\). The two rows of \(\mathcal E\) are
\((0,-2kF_0/\sigma)-r_0 g_0\) and \(\sigma g_0\).
Use \(|F_0|\le3.01z,\ \|g_0\|\le2.4z\).
The frequency estimate follows from \(\sigma/k\le30\).

Hence the symmetric-part estimate of §4 there yields
\[
             \dot T\le(1+14z)T+\frac1{2z^2}+\frac{10^{12}}z .
\]
With the integrating factor bound in that section,
\[
 \epsilon^2 T_i\le
 \tfrac12 10^{22}\epsilon(1+5\cdot10^6)
 +\epsilon\int_\epsilon^{1/2}(1+10^7z)(1+2z)
       \left(\frac1{2z^2}+\frac{10^{12}}z\right)\,dz<0.51 .
\]
For the logarithmic term use
\(\epsilon\log(1/\epsilon)\le116\cdot10^{-50}\), by monotonicity.

Finally the state conversion in §5 there gives the stated bounds
on \(u_i,l_i,p_i\), with
\(p=p_0+D_0y/(3Lk),\ p_0=(L+2)H/(Lk^2)\),
\(9\epsilon\le p_{0,i}\le20\epsilon,\ |p_i-p_{0,i}|\le40A_i\).
The relative variation of \(p_0\) is bounded at the cut by
\[
 (5+200\epsilon)/\epsilon^2+83+500a/\epsilon
                +2\cdot10^5a/\epsilon+150.
\]
For the other term use \(y=Y_a/\sigma\), with \(Y_a\) the
second component of \(\alpha\). Its contribution to \(|\Delta p_i|\)
is at most \(40A_i(0.51/\epsilon^2+2\cdot10^5a/\epsilon+200)\).
This proves the last bound in (2). In particular
\(|\Delta p_i|\le20p_i\Delta R_i\) and
\(|\Delta\alpha_i|\le10 A_i\Delta R_i\), as required.
