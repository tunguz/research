# Effective length, jet ratio and extreme slopes near the upper endpoint

Use the ordered negative-Λ normalization and the upper homogeneous
root \(m\) at \(K\), as in [the axis estimates](EFFECTIVE_AXIS.md).
Write
\[
 \gamma=\sqrt{3m-1},\quad \omega=\sqrt{25-35m}/2,\quad
 S=\int dx/\sqrt Q,\quad T=\gamma S,\quad
 A_n=\pi n\gamma/\omega,\qquad \mathfrak r=\log(a_R/a_L)
\]
where \(a_L,a_R\) are the positive inward slopes of \(Q\).
For an order-\(n\) profile let \(W=G'''/G\) in the volume coordinate
or use any nonzero regular divided mode at an affine resonance.
The two endpoint values \(W_L,W_R\) use the same volume scale.

**Theorem.** If \(0<\gamma\le10^{-320}\), every such profile satisfies
\[
 |T-A_n|<100\gamma,\qquad
 \left|\log|W_L/W_R|-\tfrac72\mathfrak r\right|<10^{-28}.           \tag{1}
\]
If \(n\gamma\ge1000\) then
\[
 \boxed{|\mathfrak r|<A_n-\log16+10^{-8}.}                          \tag{2}
\]
Orient so \(\mathfrak r\ge0\) and write
\(b=\sqrt{\max(0,1-2\mu_L/15)}\). There is also a bound retaining
the scaled height at the smaller-slope axis,
\[
             e^{\mathfrak r-A_n}<b(1+b)^2/64+2\cdot10^{-9}.       \tag{2a}
\]
For a non-affine profile with \(n\gamma\ge1000,\ \mathfrak r\ge150\),
at the larger-slope axis one has
\[
 |\nu_R|<10^{-29},\qquad |\mu_R-15/2|<10^{-75},                     \tag{3}
\]
where \(\nu=\log(G/m)/\gamma^{3/2}\) and
\(\mu=\log(2m^3(1-m)/(G^2P))/\gamma^2\). Reflect for the other sign.

In particular, under the hypotheses of [strip attachment](STRIP_ATTACHMENT.md)
and this bound on \(\gamma\), every detached profile would satisfy
\[
 A_n-2\cdot10^{14}-4000\log M<|\mathfrak r|<A_n-\log16+10^{-8},
 \qquad M=10^{220}\gamma^{-10},
\]
as well as (3) after orientation. The new upper bound is effective
even for the shorter range \(1000\le n\gamma<10^{14}\). It is
a one-sided quantitative version of [the long-profile asymptotic](EXTREMAL_SLOPES.md).
These tests restrict axis data and exclude the region above (2).
They do not rule out all detached components or control derivatives
with respect to shooting parameters.

## 1. An integrated potential estimate at arbitrary length

Use proper distance \(s\) from the left, \(t=\gamma s\),
\(q=\sqrt Q,\ r=2q_s/q,\ X=\log(G/m),\ h=\gamma^2\mu\).
A subscript \(s\) denotes a derivative. Use \(E,A,B_0\) from
[the axis proof](EFFECTIVE_AXIS.md), with
\(B_0=\kappa X+3h/2,\ \kappa=6m/(6-8m)\).
By its estimates, \(h\le10^8\gamma^2,\ |X|\le10^{10}\gamma^{3/2}\).
We first record
\[
           \int_0^T (|X|+h)\,dt <10^{26}\gamma^{3/2}.              \tag{4}
\]
For \(T\le10^{15}\) this follows immediately. Otherwise use
\(I=[10^{-4}/\gamma,S-10^{-4}/\gamma]\) in proper distance.
There \(|r|\le10^5\gamma\) by (10) of that proof. The
[mode potential](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\[
 {\cal V}=\tfrac{35}2 G-\tfrac52-\tfrac{35}{16}r^2,\qquad
 Y_{ss}+{\cal V}Y=0,\qquad Y=q^{7/2}W
\]
is greater than one there, so \(|I|\le\pi(n+1)\) and \(n\gamma\ge10^{14}\).

Apply [the uniform halving step](SCALED_CORE.md#3-a-uniform-halving-step).
The initial interval with \(h\le112\gamma^2\) loses less than
\(2\cdot10^{13}\) in \(t\) from either end. The earlier portion
with \(U<-100\) in that proof is absent since
\(U=\log(2m^3(1-m))-h\). On shaving \(1/4\) in \(t\) for each
pointwise estimate, the \(j\)-th step gives
\[
 h\le112\gamma^2 2^{-j},\qquad
 X^2/2\le A+Z\le202\cdot112\gamma^4 2^{-j}
\]
with \(Z\) the velocity quadratic of the axis proof. Iterate as long
as an interval remains, losing \(3\cdot10^7\) per end for each
halving. Stop when the interval has length at most \(6\cdot10^7+1\).
Thus the central contribution to (4) is bounded by
\((6\cdot10^7+1)400\gamma^2/(1-2^{-1/2})\), using nested intervals
after the pointwise shaves. The initial losses use the uniform
bounds above. This proves (4).

On \(I\), writing \(R=r/\gamma\), the Riccati identity gives
\[
 R_t=(4-R^2)/2+6(G-m)/\gamma^2 .
\]
Multiply by the sign of \(4-R^2\) and integrate. The primitive of
this sign in \(R\) is 1-Lipschitz, so the signed derivative costs
at most \(2\cdot10^5\). Since \(|G-m|\le|X|\), this gives
\[
 \int_I|4\gamma^2-r^2|\,ds\le
 4\cdot10^5\gamma+12\cdot10^{26}\sqrt\gamma .
\]
At \(G=m,\ r^2=4\gamma^2\) one has \({\cal V}=\omega^2\).
On the two complementary segments \(|r|\le3/s\) with \(s\)
measured from the respective axis by (6) of the axis proof.
Consequently
\[
 \int_b^{S-b}|{\cal V}-\omega^2|\,ds
       < 40/b+10^{29}\sqrt\gamma,\qquad 1\le b\le10^{32}.          \tag{5}
\]

The angle of \((Y_s,\omega Y)\) has derivative
\(\omega+({\cal V}-\omega^2)\sin^2\theta/\omega\).
Its increment on \([1,S-1]\) differs from \(n\pi\) by at most
\(4\pi\), since crossings of multiples of \(\pi\) are positive
and each omitted unit contains at most one zero. For the latter,
two zeros at distance at most one would violate the Dirichlet
Poincaré inequality since \({\cal V}<4\). This and (5) give the
length estimate in (1).

## 2. The amplitude comparison

Take \(b=10^{32}\) in (5). In the Euclidean norm of
\((Y_s,\omega Y)\) the absolute log change across \([b,S-b]\)
is at most the integral in (5) divided by \(\omega\), hence below
\(10^{-30}\). Compare the two omitted segments in their respective
inward orientations. Put \(Y_i=Y/((a_i/2)^{7/2}W_i)\), using the
value of the mode in a common orientation. This is well-defined by
regularity and uniqueness of the smooth mode. Thus \(Y_i/s^{7/2}\)
has limit one at either end.

There is a common reference potential on both segments,
\[
 {\cal V}_0=\omega^2-\frac{35}{4s^2},\qquad
 |{\cal V}-{\cal V}_0|<10^{-440}.
\]
Indeed the estimate \(|r/2-1/s|\le10^{11}\gamma^{3/2}s\) in
[the oscillator comparison](EFFECTIVE_AXIS.md#5-identifying-the-initial-velocity)
holds to \(\gamma^{-1/2}\), larger than \(b\).
For \(Z_i=Y_i/s^{7/2}\) on the first unit,
\[
 (s^7 Z_i')'=-s^7({\cal V}+35/(4s^2)) Z_i.
\]
Integration from the regular axis twice costs \(1/16\) in sup norm,
or \(1/8\) for the derivative. The coefficient has modulus below 4.
It follows that \(|Z_i|\le4/3,\ |Z_i-1|\le1/3,\ |Z_i'|\le2/3\).
Subtracting the two equations gives a difference below \(10^{-438}\)
in value and derivative at 1, since the forcing term has norm below
\(3\cdot10^{-440}\) and the same contraction factor is at most \(1/4\).

On \([1,b]\) both propagators and their inverses have norm below
\(e^{10}\) in the oscillator norm by integrating
\((35/(4s^2)+10^{-440})/\omega\). Their normalized initial norms
at 1 are between 1 and 10. Variation of constants with potential
difference at most \(2\cdot10^{-440}\) gives a difference of the
normalized final norms below \(10^{-390}\), each norm exceeding
\(e^{-10}\). Undoing the normalization and using (5) proves the
second assertion of (1).

## 3. Quantitative lower bound on the radial function near both ends

From here assume \(n\gamma\ge1000\), so \(T>1700\) by (1).
Make the increasing change of time
\[
 d\tau=e^{B_0/2}dt,\qquad y=\gamma q e^{B_0/2}/a_i
\]
inward from either axis. Write \(\mathcal T\) for the total
\(\tau\)-time. By (4), \(|\tau-t|<10^{-400}\) throughout.
We have \(y(0)=0,\ y'(0)=1/2\), and exactly
\[
 y''=C y,\qquad C=e^{-B_0}\left[1-
    \tfrac12(\kappa\alpha-3\gamma^2)\mu+E_1\right],
 \quad -3A/(4\gamma^2)\le E_1\le0,\quad \alpha=2(1-m).
\]
Indeed \(2a_i y'=Q_x+q(B_0)_s\), so this is the corrected flux
identity in §1 of the axis proof. The three exponential arguments
in \(A\) have modulus below \(4\cdot10^{10}\gamma^{3/2}\), giving
\(A\le10^{23}\gamma^3\) by Taylor. In particular
\[
 |C-(1-.4\mu)|<10^{-290},\qquad C\le1+2|B_0|.
\]
Variation of constants about \(y''=y\), positivity of \(y\) and
Gronwall applied to \(e^{-\tau}y\) give
\[
        y(\tau)\le \tfrac14 e^\tau \exp(10^{-390}).                \tag{6}
\]
Here \(\int |B_0|\,d\tau<10^{-390}\).

We need a small minimum of \(\mu\). Since its sublevel sets are
intervals, any part with \(\mu>4\) must be at an end, unless the
whole interval has that property. No such part can have length
5 in \(\tau\), by Sturm comparison since \(C<-.5\) there
and \(y>0\) in the interior. Hence \(\mu\le4\) on
\(6\le t\le T-6\). From [the energy estimate](EFFECTIVE_AXIS.md#4-a-length-independent-energy-comparison)
on the trimmed interval, in either orientation,
\[
 \dot\mu=-P_b+w,\qquad \dot P_b=-\mu+\mu^2/5+e,\qquad
 \int(|w|+|e|)\,dt\le10^{26}\sqrt\gamma .
\]
At \(t=T/2\) choose the orientation with \(-P_b\ge0\).
For the next 800 units compare the vector \((\mu,-P_b)\)
with the constant system \(u'=v,\ v'=.16u\).
The excess \(\mu-\mu^2/5-.16\mu\) is nonnegative. The first row
of the propagator is \((\cosh(.4 t),2.5\sinh(.4 t))\) in elapsed
time. Thus \(4\ge(\mu(T/2)-3\cdot10^{26}\sqrt\gamma)\cosh(320)\)
and \(\mu_c=\min\mu<10^{-132}\).

Let \(V(d)=d^2(1-2d/15)\), \(d_i=\min(7.5,\mu_i)\).
At \(t_0=\sqrt\gamma\) from the axis, (12) of the axis proof gives
\[
 |(p/\gamma^3)^2-V(\mu_i)|<2\cdot10^{-115},\qquad
 p/\gamma^3\ge-32\sqrt\gamma.
\]
The latter follows from its (6). Therefore
\(\mu_i-d_i<10^{-114}\) and
\(|P_b(t_0)-\sqrt{V(d_i)}|<10^{-56}\), using the bound for
\(w=P_b-p/\gamma^3\) there. On the omitted segment the height
changes by at most \(10^{23}\sqrt\gamma\).

Compare with \(D_i(t)=7.5\operatorname{sech}^2((t+t_i)/2)\)
where \(t_i\ge0\) makes \(D_i(0)=d_i\), allowing the zero solution.
It has \(D_i''=D_i-D_i^2/5,\ D_i'(0)=-\sqrt{V(d_i)}\).
Since \(\mu\) is at most the larger endpoint value, the polynomial
\(z-z^2/5\) has Lipschitz constant \(2.1\) on the needed range.
The norm \(1.5|\mu-D_i|+|P_b+D_i'|\) thus grows at rate at most
1.5 times itself plus \(1.5|w|+|e|\). Its initial value at
\(t_0\) is below \(2\cdot10^{-56}\). Through \(t=21\), Gronwall
gives an error below \(10^{-41}\). Including the first segment
and changing time by at most \(10^{-400}\) yields
\[
          \mu\le7.5\operatorname{sech}^2(\tau/2)+10^{-40}
                         \quad(0\le\tau\le20).                     \tag{7}
\]

For \(y_D=\tanh(\tau/2)\operatorname{sech}^2(\tau/2)\),
\(y_D''=(1-3\operatorname{sech}^2(\tau/2))y_D\), with the same
initial data as \(y\). Thus
\((y'y_D-y y_D')'\ge-10^{-39}y y_D\) up to 20.
On this interval \(y\le\tau e^\tau\) by comparison with \(y''=2y\)
on \([0,1]\) and (6) thereafter. Also
\(\tau e^{-\tau}/40\le y_D\le1\) by concavity of
\(\tanh(\tau/2)\) and \(\operatorname{sech}^2(\tau/2)\ge e^{-\tau}\).
Using these inequalities gives
\[
 (y/y_D)'\ge-800\cdot10^{-39}e^{3\tau},\qquad
              y(20)\ge(1-10^{-9})y_D(20).
\]
Here the ratio tends to one initially.

## 4. Exclusion and the larger-slope axis

Orient so \(\mathfrak r\ge0\). At the cut 20 from the right,
\(a_R y_R(20)=a_L y_L(\mathcal T-20)\). Therefore
\[
 e^{\mathfrak r}
 \le\frac{\exp(\mathcal T+10^{-390})}{16}
        \frac{(1+e^{-20})^3}{(1-10^{-9})(1-e^{-20})}.
\]
This proves (2) by (1) and \(\log(1+z)\le z\).

To see (2a), take \(D_L\) from §3 in the \(\tau\) coordinate.
Let \(Y_*''=(1-.4 D_L)Y_*\), \(Y_*(0)=0,\ Y_*'(0)=1/2\).
By Wronskian comparison \(y_D\le Y_*\le\sinh(\tau)/2\),
using \(0\le D_L\le7.5\operatorname{sech}^2(\tau/2)\).
On \([0,20]\), §3 gives \(|C-1+.4D_L|<10^{-39}\). Thus
\(|y_L-Y_*|+|y_L'-Y_*'|<10^{-20}\) there by integrating
\(10^{-39} e^u e^{2(20-u)}\), since the first-order system for
\(Y_*\) has 1-norm at most 2.

Write \(H=e^{-\tau}(Y_*+Y_*')/2\). Its derivative is
\(-.2D_L e^{-\tau}Y_*\), so it has a limit. For \(b<1\),
\(v=-D_L'\) solves the same equation as \(Y_*\), with
\(v(0)=7.5 b(1-b^2)\) and
\(e^\tau(v,v')\to30e^{-t_L}(1,-1)\). Since
\(vY_*'-v'Y_*=v(0)/2\) and \(b=\tanh(t_L/2)\),
\[
 H(\infty)=b(1+b)^2/16.
\]
This includes \(b=0\). For \(b=1\) use \(Y_*=\sinh(\tau)/2\).
The remaining integral gives \(H(20)\le H(\infty)+1.5e^{-20}\)
since \(D_L\le30e^{-\tau}\).

Let \(u=\mathcal T-20>1600\).
Variation of constants on \([20,u]\) with the positive forcing
bounded by \(2|B_0|y_L\) yields
\[
 e^{-u}y_L(u)\le H(20)+10^{-18}.
\]
Indeed the free growing coefficient differs from \(H(20)\) by
less than \(10^{-20}\). The decaying contribution is bounded by
\(e^{40-2u}10^{20}\), since the norm at 20 is below \(e^{40}+1\),
and the forcing costs at most \(\int |B_0|\,d\tau\) by (6).
Using the lower bound for \(y_R(20)\) as before gives (2a).
For example if \(\mu_L\ge1\), the factor \(b(1+b)^2/64\)
is below .055, a stricter exclusion than the height-free bound.

Finally let \(J_i=G_{xx}(0)\) in the inward unit-slope coordinate
at either axis of a non-affine profile. Then
\(|J_i|=3a_i^3|W_i|/10\) by the undifferentiated jet equation.
Writing \(g=G(0)\), the two flux equations at the axis give
\(X_x=H,\ -h_x=D\), with \(H=2g+L-2,\ L=\alpha e^{-3X-h}\)
and \(D=A-2\gamma^2h\). Differentiating \((QX_x)_x=H\) once yields
\[
 J_i=g\big[ H^2+((2-4g-3L)H+L D)/2\big],
 \qquad |J_i/\gamma^{3/2}-(50/27)\nu_i|<10^5\sqrt\gamma .
\]
Indeed \(|\nu_i|<4,\ \mu_i<8\) give
\(|H+(10/3)X|<30\gamma^2,\ |D|<10^4\gamma^3\) by Taylor,
and the prefactor of \(H\) differs from \(-5/9\) by less than
\(10^3\gamma^{3/2}\). By (1)
\[
 |J_R/J_L|\le\exp(-\mathfrak r/2+10^{-28}).
\]
If \(\mathfrak r\ge150\), then \(|\nu_R|<10^{-29}\).
By §5 of the axis proof,
\(|p/\gamma^3-C_0\nu_R^2|\le10^{40}\gamma^{1/4}\)
at \(t_0\), with \(C_0\le12\). Hence \(|V(\mu_R)|<10^{-78}\).
This gives either \(\mu_R<10^{-38}\) or \(|\mu_R-7.5|<10^{-75}\),
splitting at \(\mu_R=1\).
The first option is impossible. From the left cut at 20 to the
right axis one then has \(\mu<.01\) by (7) and convexity in volume.
So \(C>.9\) there, and \(y_R(\mathcal T-20)\ge(\mathcal T-20)/2\).
More sharply comparison gives
\(y_R(\mathcal T-20)\ge\sinh(.9(\mathcal T-20))/1.8\),
exceeding \(y_L(20)\) by (6), although \(a_R\ge a_L\).
This proves (3).

The [symbolic and scalar checks](axis_transfer.py) run with SymPy
and Python assertions enabled. See [the replay](axis_transfer_replay.txt).
The integral estimates, comparisons and counting argument are
external to Lean.
