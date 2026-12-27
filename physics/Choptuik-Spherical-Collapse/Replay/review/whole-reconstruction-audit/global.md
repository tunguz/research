# Global audit of Theorem 1.1

I checked the joins from the prescribed cone and signed returns to the three global outcomes in `paper/four_stage_review/paper.tex:202–249`. I found no counterexample or missing global implication under the hypotheses below. This is a hand audit plus exact checks on supplied enclosures. It does not certify their producers, prove the upstream spectral and nonlinear estimates, or replace mathematical peer review.

## Dependency boundary and changes needed in the review packet

* The second sentence of H4 in `paper/four_stage_review/paper.tex:293–296` should move out of the hypotheses. It is proved separately in `paper/global_cauchy/`. [Ringström’s notes, Definition 2.1, Theorems 2.3–2.4, Definition 2.5 and Corollary 10.2](https://people.kth.se/~hansr/mghd.pdf) supply the smooth Cauchy development and universal marked embedding. I checked the normalization with zero potential, \(n=3\), field \(2\psi=\sqrt{2}\phi\), and \(\bar k=-K\) for \(K(X,Y)=g(N,\nabla_XY)\). The constraint factors in `global-cauchy.tex:111–142` agree. No general spherical quotient, collapse conjecture or extension theorem at a singular boundary is used.
* `paper/global_cauchy/check_bounds.py:16–27` still reads the older edge and axis files. The final check below uses six newer records directly. A green run of the older script alone would leave this cross-check outstanding. The global text also gives different sets of mass constants, one from the earlier calculation and one using improved trapping. The strongest pair below uses the new exterior proof too.
* Essential inputs are the same physical profile, gauge direction, lapse normalization, half-period and incoming generator in all branches, with the scalar shift fixed at the original cone. The parameter is the prescribed coefficient of the projected direction. Transversality of this direction to the local graph belongs to the return proof. Arbitrarily long signed induction for small nonzero \(p\) belongs to the transfer proof. No uniform bound on all spacetime derivatives as \(p\to0\), nor a quantitative graph radius containing the stated interval, is needed for the outcome argument.
* Clarify “equal physical time” in `review/turn-reconstruction/boundary/README.md:17–21` as equal log-radius clock \(s=\log(R_0/R_b)\). The comparison in `review/turn-reconstruction/proof.md:335–356` pays for this clock change. The two central proper times need not agree. Also distinguish the legacy first-moment charge (`paper/stage4_mass/exterior.tex:120–125`) from the new second-moment charge (`review/turn-reconstruction/boundary/edges.py:179–200`). The latter is valid by linear interpolation between adjacent clock endpoints, with error at most \(\sup|u''|(\Delta s)^2/8\). Do not attribute the new numerical padding to the old formula.
* Preserve the distinction between early and late edge tests. `review/positive-reconstruction/cylinder/proof.md:79–148` uses \(k\le k_b\) where \(k_b>.26958\). Some late negative enclosures reach below .245. The correct later estimate is \(k\le\max(k_b,.245)\), as used in `paper/stage4_dispersion/weak.tex`. The joint contact proof covers the smaller values of \(k_b\). Extending the stronger early inequality to the entire negative trace would be unjustified.

## From the cone to the maximal Cauchy development

References here are relative to `paper/global_cauchy/`.

1. **Axis and closed pasts.** In `regular.tex:43–143`, diagonalizing with \(U_r=-1/b\) and taking the first possible odd coefficient \(j\) of the wave equation gives \(j(j+1)\psi_j=0\). The angular and remaining radial equations give \(j(D_0)_j=2P_j\) and \((j+1)P_j=0\). This proves smooth Cartesian extension including the coefficient \((e^{2P}-1)/r^2\). The converse uses a normal frame with \(r=\rho e(\tau,\rho^2)\), so the incoming labels stay regular at the center. The cap and annular arguments in `regular.tex:150–337` only require positive radius off the cap, a nondegenerate metric and negative incoming derivative. The annular ODE propagates both constraints and matches transverse jets without dividing by the outgoing derivative. This is crucial at a marginal sphere.
2. **Earlier collar and end.** The analytic majorant in `regular.tex:342–416` is needed near the vertex for backward evolution. It applies to \(f+pZ\) there since \(Z\) is polynomial plus analytic gauge terms. The taper farther out need only be smooth. The earlier quadrant in `end.tex:26–202` uses trace length chosen with \(\ell(1+L_b)^2<2^{-24}\). For \(S=s+v\), the \(S^{-2}\) mixed source and \(v^{-2}\) wave and mass bounds give displacement \(695/25992<.027\) and Lipschitz constant \(189125/1111158<.171\) in a ball of radius \(1/4\). Positivity of \(m\) then gives \(a,\lambda\ge1\). On the end \(B'=\lambda/a\), so \(N r=0\) and the radial metric is \(d^{-1}dr^2\). The all-orders estimates in `end.tex:205–431` accommodate the logarithmic drift in the parameter derivative of the graph by the extra inverse power from differentiating the fields. The finite ADM excess in `end.tex:433–514` lies on earlier cuts only. Adding even a tiny fixed error to the later mass estimate would destroy the claimed scaling.
3. **Forward inclusion.** In `development.tex:14–184` each past causal curve lies in a compact triangle until it hits the cone, then in a bounded part of the earlier region by monotonicity of \(v,s\). At positive radius the angular variation is finite. At zero radius the sphere collapses. The slice is crossed once. Gluing an existing development's past half to this future is legitimate since the Gaussian evolution equations determine every normal jet at each point of the slice. No uniform collar on the noncompact slice is assumed. The resulting two-sided development embeds by the universal property.
4. **Reverse inclusion.** In `maximal.tex:13–272` the first-jet uniqueness argument gives a smooth rotation action. The complete invariant timelike flow produces the signed radial plane. It need not be a temporal coordinate system. The two null slopes are ordered everywhere, even if the coefficient of \(dy^2\) changes sign. A null arc missing the slice would yield a timelike one by the decaying flow displacement. Opposite null graphs intersect at most once because the derivative of their difference is positive at every zero. Following the two past arcs in order fills the closed triangle of possible feet. Its inverse image is compact by continuity of the inverse chart. For axis points the first triangle can be degenerate at the upper corner, which is why enlargement at lines 224–228 matters. Incoming focusing preserves \(r_t<0\). The recovered past therefore lies in the union of regular pasts. The other outgoing rays from the slice are already exhausted because their radius tends to infinity. These arguments establish equality for smooth points of the maximal globally hyperbolic development. They make no assertion about further extensions.

## Propagation and outcomes

**Common exterior.** Each nonzero member requires a finite number of restarts. The change to \(\xi=r(t_c,v)/B\) is made where \(r_v>0\), before the trapping calculation. Its derivative remains positive at the cut by the exponential variational equation. `branches.tex:18–142` then joins the triangles on the same physical past. The divided first-contact polynomial in `paper/stage4_dispersion/weak.tex` and `review/positive-reconstruction/cylinder/proof.md:79–148` tests independently varied \(K_i,X_j\) by separate affinity. At the edge \(z\to1\), \((1-z)/(1-z^{10})\to1/10\). Substituting the contact value in the numerator costs \(O((1-z)|A-C|)\), where \(A\) is the divided value and \(C\) its barrier, since \(1-X=O(1-z)\). Thus the strict sign survives division at the edge. Both incident boxes must be checked at a knot. The resulting \(|Q|,|q|\le.35\) gives growth \(g\le C_p(1+r)^{.245}\) on every fixed core time interval, sufficient for exhaustion by finite truncations.

**Negative.** The 112 terminal paths in `review/negative-independent/join.md` and `branches.tex:201–270` put the core well below .35, with positive terminal radius. The weak cone inherits the exterior .35 bound. In `paper/stage4_dispersion/barrier.tex:28–96`, at a prefix maximum \(V=|Q|\) one has \(|q|\le V,\ k\le2V^2\). The worst opposite-sign term reduces to \(2-3v+v^3=(1-v)^2(2+v)\) for \(v=|q|/V\). Hence \(1+(r/b)D\log|Q|\le8V^2\). The strict barrier with \(\lambda=1/16,\kappa=129/16\) has squared headroom \(8/65-.35^2=3/5200\). The positive radial shift excludes first contact at the axis. Bounded incoming speed gives all finite times. In `decay.tex:10–137` the tail starts from compact \(h\) on the **original** cone. Radial integration twice improves the initially bounded \(q\) to \(O(r^{-1})\), then \(w=O(r^{-3})\). The half-time split improves the decay exponent from \(1\) to \(7/3\) to \(3\), giving \(M_B=O((1+t-t_w)^{-3})\) and integrable time derivatives of the lapse. The energy in `geodesics.tex:24–97` uses the \(C^1\) vector \(\partial_U|_r\) despite the optical function being only Lipschitz at the axis. The energy inequality holds almost everywhere even at repeated crossings. Bounded coordinate speeds imply continuation at a finite affine endpoint. `end.tex:516–550` handles rays remaining in the added region, including unbounded \(v\) by an integrable upper bound on \(d(\dot v^2)/dv\). The displacement argument in `branches.tex:242–270` also covers null geodesics starting to the past of the slice.

**Critical.** By `branches.tex:272–329`, each bounded interval of the echo clock has \(R>0\). Since \(dt/ds=R/b_b\le e^{-s}\), central time is finite. The rising-turn derivative makes \(R\psi_r\) nonzero at some phase. Repetition with sign reversal and \(-R^2\mathrm{Scal}=4(R\psi_r)^2\) then precludes regular passage of the axis through the limit. The quantitative central window is stronger than necessary. The edge bound and mass sign give \(g_\infty/b_b\le1.51e^{3.02M_0}R^{-.245}\), integrable in \(R\). Earlier cones escape. This does not establish extension or visibility of the limiting vertex.

**Positive.** The annular solver uses the positive radius and incoming derivative bounds through its own stopping face, with \(J_z=-e^\ell/4<0\) on the selected ray. The new 992-leaf cover satisfies even the geometric thresholds printed for the older cover in `branches.tex:346–388`. The first zero is followed by strictly negative expansion. The correlated product in `paper/stage4_trapping/stage4-trapping.tex:446–501` must keep each phase endpoint with its own radius. The first zero has \(r_A/R_n>.00411136\) and \(m_A/(R_0p^\gamma)>.03010450\). The latter is not deduced from the separate global radius minimum.

* The two flux signs on the exterior rectangle in `paper/stage4_mass/escape.tex:30–158` give \(m(u,v_0)\ge m_A/R\) up to the first zero and monotone radial mass. The system extends on each finite rectangle since \(x\ge x_A>0\) and the integrated equation for \(\log\kappa\) controls its floor even at vanishing expansion. An escaping cut reaching \(x>2M_0\) has a common extension time for all larger finite labels by the logarithmic \(\kappa\) estimate. Restarting at a later cut sharpens the obstruction to \(x(u_H,v)\le2m_f\). Incoming monotonicity and inclusion of the complete past rule out any later unbounded section, placing the trapped sphere in the black-hole region.
* The improved row in `review/positive-reconstruction/periodic/proof.md` uses the earlier exterior through \((n-4)T\), with \(n-4\ge40\). Its launch values fit all four enhanced inputs of `review/positive-reconstruction/cylinder/proof.md:150–464`. The wedge integrates a nonnegative divergence with the lower mass on the moving inner edge. The early square-root energy estimate and late Cauchy–Schwarz estimate use separate time ranges. The latter uses \(\alpha=.004e^{-4T}/3000\), permitted by the independent crossing bound. The improved energy is below .005898 within the bootstrap .006. The mass coefficient uses the unrounded energy.
* The divergence of the cylinder clock precedes the conclusion of completeness. If the clock stayed bounded, a sufficiently distant finite ray with speed \(<4\) would violate the horizon obstruction. `paper/stage4_mass/infinity.tex:11–193` obtains affine divergence on individual outgoing rays, on the conformal generators, and for the normalized transverse lengths by Fatou on compact escaping intervals. The uniform mass tail \(0\le\mathcal M(u)-m(u,B)\le C_p/B\) uses compact support on the original cone at fixed \(p\). At each fixed \(B\ge1\) the wedge gives bounded variation in time and an integrable nonnegative difference from the cylinder at 1. Their limits agree. Only then does \(B\to\infty\) identify that limit with \(m_f\) (lines 195–246). No exchange with \(p\to0\) is needed.
* Under the matched numerical and analytical inputs this yields
  \[
  .03010450\,p^\gamma < M_f/R_0 < 345755\,p^\gamma .
  \]
  Here \(R=3000e^{4T}R_n\) and \(\eta p\mu^n\ge.0003322\). This implies the printed weaker bounds. It leaves the behavior of the normalized coefficient as a function of phase open.

## Exact interface check

I separately recomputed the mass conversion from the unrounded energy using rational log and exponential remainders. The coefficient bound rounds upward to 345754.600062. For the printed exponent I used the full spectral endpoints in `paper/four_stage_review/spectrum.tex:794–795`. They leave more than \(2.26\cdot10^{-25}\) at the lower end and \(1.99\cdot10^{-25}\) at the upper end. The relaxed multiplier tolerance \(5.5\cdot10^{-14}\) suffices for the mass coefficient but would fail to establish either printed exponent endpoint.

Run this block from the repository root with ordinary Python 3 and assertions enabled. It passed during this audit. It reads only six newer records and compares exact rational endpoints. It does not validate cell coverage from the raw streams or the definitions of the encoded quantities.

```python
import json
from fractions import Fraction as F
from pathlib import Path

def load(path):
    return json.loads((Path("review") / (path + ".json")).read_text())

b = load("turn-reconstruction/boundary/certificate")
a = load("return-reconstruction/axis/certificate")
c = load("positive-reconstruction/cylinder/certificate")
w = load("positive-reconstruction/periodic/certificate")
r = load("positive-reconstruction/crossing")
n = load("negative-independent/certificate")
d = b["scalar_denominator"]
t, e = b["taper"], b["edge"]
assert b["inputs"]["rt"] == a["inputs"]["rt"]
assert w["inputs"]["periodic"] == b["inputs"]["periodic"]
assert w["inputs"]["trial"] == c["trial_sha256"]
for name in ("T", "nu"):
    mid, rad = w[name+"_320"]
    low, high = a["parameters"][name]
    assert 0 < low*2**320 <= (mid-rad)*a["units"] <= (mid+rad)*a["units"] <= high*2**320
assert b["mesh"]["upper"][0] < F("3.84")*2**34
assert all(y < F("2e-14")*d for x,y in e["mismatch"])
assert all(F(x) < -F(".0078") for x in c["contact"]["upper_by_strip"][:5])
assert F("68.887") < 40*F(w["T_320"][0]-w["T_320"][1], 2**320)
assert 4*F("1.40438")**2 > F("7.88")
assert F(28**2,3*1024**3) < (F(".001")-F(1,4096))**2
u, q, k, _ = e["edge"]
for pair, low, high in ((u, "-.183093429", "-.183093428"),
                      (t["jets"]["cone_fy"], ".659035442", ".659035443"),
                      (q, ".087619201", ".087619202"),
                      (k, ".430966162", ".430966163"),
                      (e["k"], ".26958", ".50332")):
    assert F(low)*d < pair[0] <= pair[1] < F(high)*d
for j in ("core", "collar"):
    assert 0 <= t[j][0] < 10**4*d and 0 <= t[j][1] < 10**36*d
for j, cap in (("mass",".1522"), ("scalar",".035"), ("duration","6.34"),
               ("divided_difference",".0077")):
    assert 0 <= t["upper"][j] < F(cap)*d
delta = F("4e-86")
shift = 2*(F("3.84")+delta/4)*delta
# exp(-shift) >= 1-shift in (1+k_actual)/(1+k_background)
kl = (1+F(k[0],d))*(1-shift)-1
assert kl/(2*(1+kl)) > F(".1505")
assert a["windows"]["interior"] > F("1.405277")*a["units"]
assert e["n_upper"] < F(".340")*d
assert c["contact"]["knots"] == [0,470,490,500,510,520,525,530,536]
rules = c["contact"]["limits"]
assert rules == [[0,202],[124,178],[150,169],[165,162],[180,155],
                 [197,144],[208,137],[221,128]]
assert all(F(x) < -F(".001") for x in c["contact"]["upper_by_strip"])
for bins, unit, prices in ((e["contacts"], d, rules),
                           (n["physical_joint"], 10**12, rules[:5])):
    assert len(bins) == len(prices)
    for row, (lo,hi) in zip(bins,prices):
        if row[0]:
            assert 1000*row[1] >= lo*unit and 1000*row[2] <= hi*unit
assert max(v["k"][1] for v in n["scans"].values()) <= 518262422546
assert max(v["abs_q"] for v in n["scans"].values()) < 340000000000
assert len(n["paths"]) == 112
assert min(v[0] for v in n["paths"].values()) >= 10593538386
assert max(v[2] for v in n["paths"].values()) <= 108687509388
assert r["leaves"] == 992
for j, low in (("min_s",".002121"), ("min_h",".04633"),
               ("r_A_over_R_n",".00411136"), ("mass_coefficient",".03010450")):
    assert F(r["lower"][j][0]) > F(low)
for j, high in (("max_q","7.187"), ("j_high","-1e-6"), ("z_stop","13737/256000")):
    assert F(r["upper"][j][0]) < F(high)
for j, name in (("Q_abs","Q"), ("incident_defect","defect"),
                ("harmonic","harmonic"), ("energy","energy")):
    assert w["narrow"]["launch"][j] < F(c["inputs"]["launch"]["enhanced"][name])*w["denominator"]
for j, cap in (("coefficient","345754.601"), ("energy",".005898")):
    assert c["enhanced"]["current"][j][1] < F(cap)*c["units"]
assert F(c["end"]["contraction"]) == F(189125,1111158) < F(".171")
assert F(c["end"]["displacement"]) == F(695,25992) < F(".027")
# Independently recover the last conversion from energy to mass.
# Scale base by 2^j, then sum 2*atanh((x-1)/(x+1)) on 1 <= x <= 2.
def unit_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(35))
    return lo, lo + 2*z**71/(71*(1-z*z))

def log_bounds(x,j):
    base, shift = unit_log(x/2**j), unit_log(F(2))
    return [v+j*b for v,b in zip(base, shift)]

def exp_hi(x):
    assert 0 < x < 16
    total = term = F(1)
    for i in range(1,51):
        term *= x/i
        total += term
    return total + term*x/51/(1-x/52)

mu, err, eta = map(F, ("100.15346556405219474910905","5.5e-14","1.12e-15"))
tm, tr = w["T_320"]
lo, hi = F(tm-tr,2**320), F(tm+tr,2**320)
gp = hi/log_bounds(mu-err,6)[0]
gm = lo/log_bounds(mu+err,6)[1]
assert F(43,115) < gm < gp < F(".374")
# Use the full spectral endpoints only for the printed exponent.
mlo = F("100.153465564052157888522280")
mhi = F("100.153465564052231609695820")
assert mu-err < mlo <= mhi < mu+err
glo, ghi = lo/log_bounds(mhi,6)[1], hi/log_bounds(mlo,6)[0]
assert gm < F(".373960716012574048787209") < glo
assert glo < ghi < F(".373960716012574108540519") < gp
arg = 4*hi+gp*log_bounds((1+eta)/F(".0003322"),11)[1]
arg = F(-((-arg * 2**120)//1),2**120)
x = 2*F(c["enhanced"]["current"]["energy"][1], c["units"])
assert 0 < x < 1
# Degree five upper bounds 1-exp(-x) for positive x.
mass_price = 1500*(x-x**2/2+x**3/6-x**4/24+x**5/120)*exp_hi(arg)
assert mass_price < F("345754.601")
assert mass_price < F('345754.600062')
assert glo-F('.373960716012574048787209') > F('2.26e-25')
assert F('.373960716012574108540519')-ghi > F('1.99e-25')
print("Global scalar interfaces agree")
```
