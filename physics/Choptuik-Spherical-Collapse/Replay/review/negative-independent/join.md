# From the incoming estimates to the negative weak cut

[Exact budget checks](joins.py) · [Trace verifier](collect.py) · [Endpoint integration](face.py) · [Certificate](certificate.json)

The [transfer supplement](../../paper/stage4_transfer/stage4-transfer.tex) fixes the section normalization. We give a replacement calculation for the negative comparison estimates used in [the weak-cone argument](../../paper/stage4_dispersion/weak.tex). Write $Q=rh_r$, $q=h-\psi$ and $k=G/b-1$. On this page $W_1,Q_2$ denote the two initial wave profiles, distinct from these observables. Absolute errors in launch momentum are measured against the polygon $w_0$ by $\|f\|_w=\sup |f|/w_0$.

## 1. What is supplied before the sweeps

* The RT solution and identities, with joint weighted error at most $2^{-277}$, as in [the early trace](early.md). Use the base physical caps from the [continuous history estimate](../../paper/stage4_transfer/induction.tex), in particular $|w_*|\le13$, $|A_1w_*|\le3.84$, $G_*\le1.65$, the spatial and clock variation prices 134 and 168, and the crossing $\tau_*\in(.513,.513141)$. The RT half period $T$ itself is enclosed from the raw table.
* The [physical initial data and early induction](../../paper/stage4_transfer/induction.tex), with $\mu\in[m-5.5\cdot10^{-14},m+5.5\cdot10^{-14}]=[\mu_-,\mu_+]$, $m=100.15346556405219474910905$, $|\eta-1|\le1.12\cdot10^{-15}$. Use $\|P_0-f\|_\infty\le2\cdot10^{-39}$ and $\|W_1-V\|_w\le105(1.85\cdot10^{-17})$ for the background and growing direction. The [profile check](target_weights.py) gives $\|W_1\|_w<3.0824$, $\|Q_2\|_w<.192$.
* Put $\epsilon=.0000151$, $U=24\epsilon$, $t_j=\eta p\mu^j$ and $n=\min\{j\ge0:|t_j|\ge U\}$ for $-3.39\cdot10^{-90}\le p<0$. The exact inequalities $\mu_->1$ and $(1+1.12\cdot10^{-15})3.39\cdot10^{-90}\mu_+^{43}<U$ give $44\le n<\infty$. There is no iteration to a chosen numerical cutoff in $p$. The physical return data through $n-6$ are assumed within $8|t_j|$ of $f$ in weight units. At $n-5$ assume the bound $.015\,t_{n-5}^2$ against $f+t_{n-5}V+t_{n-5}^2 Q_2$. These are weakened consequences of the cited induction. The estimate through $n-6$ follows from the early bound through $n-21$ and the bound $h_k/r_k<3.083$ on the final sixteen steps.

These hypotheses locate the actual orbit. They are distinct from the interval inclusion of each flow. In particular, the calculation below does not independently prove the spectral projection or the early physical Taylor estimate. The base, linear and corrected sweeps supply comparison estimates for checking that argument. They use none of the resulting physical return data as computational input.

## 2. Early joint trace at matched radius

A [base sweep](sweep.md) with the zero-amplitude proposal, initial error $8.2\cdot10^{-38}w_0$ and its defect and jump charges gives a discrepancy $<10^{-17}$ in both state components. The base guard is at least $1.1\cdot10^{-9}$. Thus the full $10^{-9}$ neighborhood of the exact background is covered by its derivative enclosures. The input column bounds differences of two exact solutions by first contact in this neighborhood. In this use no common polynomial residual need be charged again. The calculated gain $g<32.86$ is a supremum over all strips including the faces. The unit source column has gain below 170.

For $r=U/\mu_-^4$ every launch through $n-5$ has weighted discrepancy from $f$ at most
$$
 h_*=\max\left\{8r/\mu_-,\ r[3.0824+1.95\cdot10^{-15}+r(.192+.015)]\right\}.
$$
This follows by $|t_{n-1}|<U$ and the input hypotheses. Put $\delta=g h_*$. The code verifies $\delta<10^{-9}$ and $\delta<.21(.516-.513141)$. The clock $S=\tau-\log E$ changes by at most $\delta$ at equal label time by positivity of the integral of $L$. On the RT trajectory $S_\tau\ge.21$, so each requested crossing is covered.

For the wave $w=EM/L^2$ the coefficient of $\Delta M$ is bounded using $E_*=\exp(\tau-S_*)$ and $L_*\ge\exp(-1.6 S_*)$ along a characteristic. Allow $\exp(3\delta)$ for the two density factors and $E$. Positivity of $L$ gives $|\partial_\theta X|\le2X(1-X)\delta$ along the state segment. Apply the supplied spatial and clock prices after changing normalized label and matching $S$. The resulting error, uniform through $(n-4)T$, is
$$
 D=\delta\{\exp(.516+2.2(1.723+\delta)+3\delta)+134+168\}
       +13(\exp(3\delta)-1).
$$
Consequently $|\Delta Q|\le D$ and $|\Delta q|\le D/2$ by $q(1)=A_1w(1)$. Since $\log G$ has derivative $2X(A_1 w)^2$, integrating the absolute difference bounds the oscillation of $\Delta\log G$ by $(3.84+D/4)D$. The ratio of two lapse averages is between the extremes of the pointwise ratio. Thus $|\Delta k|\le1.65[\exp((3.84+D/4)D)-1]$. For $x\le5$ the exponential upper bound in the code uses terms through 40 plus twice term 41 after rounding the nonnegative argument up. The remaining ratio is at most $5/42$. In order $k,q,Q$, the new prices are at most $(959684,75733,151466)10^{-12}$, below the three paddings of the [RT optical cover](early.json). This closes the early comparison conditionally on the listed inputs, including the physical derivative bounds.

## 3. Four predecessors and one signed cut

Take any of the fourteen closed groups containing $x_*=|t_{n-1}|/\epsilon$. The minimum possible $x_*$ is at least $24/\mu_+>15/64$. The group endpoints are
$$
 (15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536)/64.
$$
Write $x$ for its upper end and $v=x\epsilon$. Start at $n-5$ with nominal amplitude $t_{n-5}$ and caps
$$
 B_0=8.2\cdot10^{-38},\qquad
 r=v/\mu_-^4,\qquad h=B_0+105(1.85\cdot10^{-17})r+.015r^2 .
$$
The factor 41 in $B_0$ suffices because the minimum of $w_0$ exceeds $1/41$. The nominal target on a predecessor is $P_0+mtW_1+(mt)^2Q_2$. Denote its input, forced and clock gains in [the moving-section proof](section.md) by $A,F,H$. The [nominal wave calculation](nominal.md) gives $J_w(r)$ in weighted units. For the nominal clock use
$$
 z=r/.00075,\qquad J_c(r)=2\cdot10^{-66}+.0012\,z^{10}/(1-z).
$$
Indeed the ten low coefficients cost at most $10^{-66}$ each in powers of physical amplitude, and $r<3.63\cdot10^{-6}<1/2$. The clock proof bounds the omitted coefficients by the disk majorant. Update four times by
$$
 h\leftarrow A(h+B_0)+F(r^2+2\cdot10^{-25})+J_w(r)+H J_c(r),
 \qquad r\leftarrow mr .
$$
The [sweeps](sweep.md) use $h+B_0<10^{-11}$ and $r<3.63\cdot10^{-6}$ at each input. The extra $B_0$ accommodates either convention for the base profile. The proposal stays at least $10^{-7}$ inside the physical time window. The clock error $J_c(r)+10^{-9}$ is less than $3.30\cdot10^{-7}$ there, so the section lemma applies. Use the full terminal arrays, including all sixteen strips of the last slab. The actual parameter follows $\mu$ while the four nominal returns use $m$. At the end add
$$
 B_0+v\max\{(m/\mu_-)^4-1,\ 1-(m/\mu_+)^4\}
           [3.084+.192(r+v)] .
$$
This follows by subtracting the two quadratic profiles and factoring the difference of squares. The sum is below $10^{-11}$. Only four approximate multipliers are used, uniformly in $n$.

On the signed cut the clock margin is $9\cdot10^{-6}$ in label time, with speed $>3.30$. The clock and state error $1.43\cdot10^{-20}+10^{-9}$ fits this margin. For the section gains $C,N,A_c,H_c$ of the constant, normalized, input and clock terms, the price is
$$
 C+(x/24)N+h A_c+J_{w,c}+1.43\cdot10^{-20}H_c+41\cdot10^{-14}.
$$
Here $J_{w,c}$ is already weighted. We retain the extra uniform $10^{-14}$ wave reserve of the transfer argument. The interpolant of the reflected cut templates is exactly the nominal input to the next comparison. Every expression increases with the upper cap. Exact arithmetic on all groups gives a largest ratio at most $.508866449193$ against the single budget formula $6\cdot10^{-12}(1+x+x^2)$. This proves admissibility of the launches without reading a table of launch allowances.

## 4. Joint inequalities and terminal face

All comparisons use closed time and radius cells. On the last spatial cell use
$$
 k\in (G/b-1)\cap (R d/b),\qquad q=RN,\qquad Q=R M/L^2 ,
$$
with $R=yK$ in the label chart. These follow from the constraint identities in [the sweep proof](sweep.md). Both representations of $k$ contain the same value. The code enforces every rule whose closed $k$ interval meets the enclosure, including both at a knot. The lower price on $|q|$ is zero whenever the signed interval straddles zero. The native tests round the incidence condition out and each asserted inequality in the unfavorable direction. A second scan widens all six endpoints to multiples of $10^{-12}$ using integer division of the exact binary64 fractions, then repeats every joint test and checks strict guard use and regularity.

The optical history overlaps the first of the four predecessors. The latter cover the successive crossings from $n-5$ to $n-1$, and the signed crossing reaches $n$. Each physical restart follows the same incoming ray. Any common scalar sign flip preserves all absolute bounds. The prefix at group zero covers $[3/16,3/8]$, containing the required $[15/64,5/16]$. Only actual phases need satisfy the initial error. The other prefixes cover the respective groups, and the eight closed suffix bins partition each group. [The seam calculation](defects.md) restricts the prefix polynomial to each actual group. The propagated envelope is copied with its original labels and elapsed attenuation. These facts establish the trace for all phases, with no assumption of continuity in the integer exit index.

At the last face put $\tau=(120+4N_s)/500$, with $N_s$ the group's suffix length. The full last strip bounds $|Q|$ on the whole core, $|M/L^2|$ and the interval of $e^{-\tau}E$ at the edge. To sharpen this last interval, integrate the final density proposal at $z=1$. Apply the weights $1/(1-j^2)$ to even radial modes and zero to odd ones. The nine resulting values determine the exact phase polynomial on the group. On tile $b$ substitute the global node coordinate $b+u/(1+u)$ for $u\ge0$ in its cardinal expansion. After multiplication by $(1+u)^8$ the coefficients divided by $\binom8j$ are the Bernstein ordinates, enclosing the whole tile by their extrema $l,h$. The limit $u\to\infty$ includes the right endpoint.

For the accepted final log error $\delta<1$ this gives $l(1-\delta)\le E\le h/(1-\delta)$. The Taylor polynomials of degrees 29 and 30 for $\exp(-\tau)$ give positive lower and upper bounds $a,b'$ by the remainder formula. Intersect $[a l(1-\delta),b'h/(1-\delta)]$ with the strip enclosure to get $[R_-,R_+]$ for $R_w/R_c$. Multiply $\min(h/(1-\delta),R_+/a)$ by the strip cap for $|M/L^2|$ to bound $R_w\sup |h_r|$. This use of the face follows the final comparison without another reset. The [112 sets of bounds](certificate.json) imply
$$
 .010593538386\le R_w/R_c\le .048634126781,\qquad
 \sup_{\rm core}|Q|\le .108687509388,\qquad R_w\sup_{\rm core}|h_r|\le .793060992868 .
$$
Only the small-core upper bound and positivity of the radius are needed in the subsequent exterior argument. The comparison supplies the trace and the weak core. The barrier sign, continuation to infinity, spacelike identification and completeness require separate arguments.
