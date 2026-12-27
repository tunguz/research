# Stage 3 audit of retention, the first return and the joins

**Assessment on the stated inputs** — I found no counterexample, missing implication in G1–G6 or failed return margin. This is a human-readable conditional check. It does not independently prove existence of the RT background, the Stage 2 contour bounds or the full Stage 4 dynamics.

I compared the [referee's questions](../four-stage-independent-2026-12-17/referees/stage3-retention/FINDINGS.md), [illustrated manuscript](../../paper/four_stage_review/graph.tex), [graph supplement](../../paper/stage3_graph/stage3-graph.tex), [new return proof](../return-reconstruction/README.md) and [induction](../../paper/stage4_transfer/induction.tex). Below, short TeX filenames in the G1–G6 discussion refer to the graph supplement. All source paths in the executable checks are relative to the repository root.

## Findings for the proof package

1. **Quantifier (F1).** The literal statement to carry forward is [the supplement's theorem, lines 99–126](../../paper/stage3_graph/stage3-graph.tex#L99). For each fixed \(0<d\le10^{-50}\), choose a retention tolerance \(\delta_d\), then an initial neighborhood \(\mathcal V_d\). Membership is equivalent there to all iterates being defined and staying within that tolerance. The [main theorem, lines 214–219](../../paper/four_stage_review/paper.tex#L214) could state the dependence explicitly. The proof uses sufficient slack proportional to \(d\). Running out of slack in a *reserved part* of a collar does not by itself show that a larger domain of return is impossible. I would avoid any claim of optimal order. No uniform lower bound for a graph neighborhood follows.
2. **Scope of the computation (F3–F5).** The first-return estimate at \(4\cdot10^{-10}\) is an independent finite-time statement on the prescribed core. H2 in [the paper](../../paper/four_stage_review/paper.tex#L284) bundles more than the graph needs. Removing that estimate from the graph premises leaves the argument intact. The new return construction addresses F4 with a separate radial synthesis and interval calculation. Its two meshes share code. Its two time methods share the same radial and axis inputs. The axis code shares the trial phase locator and turn arithmetic. The historical [first-return manuscript](../../paper/choptuik_first_return_and_codim1_stability.tex) is present locally. Include it if retaining historical box comparisons in a standalone packet.
3. **Which checks actually connect the new proofs (F7).** [check_inputs.py](../../paper/stage3_graph/check_inputs.py) and the supplement's references still point to earlier independent reports. Their success alone says nothing about the new return data. Use the [new graph interface](../return-reconstruction/graph.py#L29) in addition. It checks the trial ray parameters including phase, whereas its direct Stage 2B scalar comparisons cover \(T,\nu,q_0\). The exact check below also compares the *displayed* 2B phase, period and scale intervals. Identity of the turn rests on the analytic rising-zero characterization, not interval overlap. Likewise the jet comparisons check consistency, while the defining functions and signs establish the shared quantity. The interface assumes valid Stage 2 proofs. In particular a rank count in a JSON file alone cannot exclude spectrum of the continuum complement.

## Re-derivation of the graph argument (F2)

**G1, analytic evolution.** In [flow.tex, lines 12–152](../../paper/stage3_graph/flow.tex#L12), the left boundary is a characteristic and the axis is outflow. With \(d_t=\Delta e^{\nu t}\), the affine foot is \(q\mapsto\lambda q\), \(\lambda=e^{-\nu(t-u)}(1+d_t)/(1+d_u)\le1\), \(\partial_t\lambda=-\nu\lambda/(1+d_t)\). Every radial average becomes a bounded integral through the axis after factoring \(Y=(1-x)\bar J\). On a bounded real path ball both the normalization and \(\bar J\) have positive lower bounds. Small complex tubes therefore admit bounded reciprocal derivatives and convergent local series. The transport part acts strongly continuously and contractively at each fixed spatial level. The integral operator costs the slab length, giving a holomorphic Picard solution by uniform convergence. This only requires strong continuity on fixed paths. Continuation uses the uniform lifespan on a ball. Uniform phase bounds use compactness of the reference circle.

**G2 and the optional event derivative.** [flow.tex, lines 157–505](../../paper/stage3_graph/flow.tex#L157) gives \(F=cb_y\), \(\int JF=c-\nu J(1)\), \(\mathcal T\log J=c-\nu-F\), \(\mathcal T Y=c(Y-b)\). Inverting the physical flow along incoming characteristics preserves order. The incoming label evaluated at the center is positive and strictly decreasing while the regular core solution exists, so its logarithm determines the increasing optical clock. Common initial labels thus give the same physical solution by G1. Coordinate inversion and moving the event consume one derivative. The \(C^3\) difference estimate for inverse charts splits off the perturbed-minus-reference chart at a common argument and moves only the smooth reference. In [spectral.tex, lines 301–322](../../paper/stage3_graph/spectral.tex#L301) the signed duration variation is \(+a\), hence the time shift is \(-g(0)/a(0)\). The scale variation subtracts \(v_b(P_tg)'(0)/(2f'(0))\). The differential into \(C^1\) on the core is \(P_sP_*R\). No iteration of a differentiated \(C^2\)-to-\(C^2\) event map is justified or needed.

**G3, fixed-duration operator and gauges.** Compare [spectral.tex, lines 13–298](../../paper/stage3_graph/spectral.tex#L13) with [the Stage 2 definition](../../paper/four_stage_review/spectrum.tex#L12). Varying the velocity moves \(+w_yB_1\) to the source. In \(p=J^2h(Y)\) the diagonal is \(c-2\nu\). Integrating with the spectral weight and final reversal therefore gives \(A=-q_\lambda E_\lambda(L,0)\) and free endpoint \(W=-q_0D_\rho\). The source derivative in the second executable check has no differentiated perturbation. Thus the remainder \(\mathcal K\) gains a radial derivative, including at the axis by continuity of the derivative formula. Since \(q_0<.676\), in the anchored resolvent on the separating circle the equation
\[
 p=(z-W)^{-1}(u+\mathcal K p)
\]
takes \(p\in H\hookrightarrow C^0\) first to \(C^1\), then to \(C^2\) for \(u\in C^2\). Injectivity follows from that on \(H\). The exterior projection restricts and its image is a dense linear subspace of a three-dimensional space, hence the whole space. The argument does not require \(H\hookrightarrow C^1\).

The duration identity \(s_e+\log(r_0/r(s_e))=T\) gives \(ds_e/dr_0=\rho^{-1}-1\) at \(r_0=1\), because the reference foot has derivative \(\rho\) and the generator is stationary. Therefore \(P_*a=a\), \(P_*v_b=\rho^{-1}v_b+(\rho^{-1}-1)a\). The two distinct gauge lines and the growing line exhaust rank three. In [split.tex, lines 67–164](../../paper/stage3_graph/split.tex#L67) quotienting by \(a\) absorbs the optical clock variation. In the kernel, the variable \(h'-h'(0)\) transforms by \(x\mapsto\rho x\), contracting the equivalent norm of positive-order derivatives by at least the factor \(\rho\). One neutral tangent survives. For each isolated exterior value the triangular resolvent has a rank-one diagonal residue and zero on the other diagonal. Idempotence forces the off-diagonal residue to factor through that rank-one space.

**G4, exterior labels.** In [collars.tex, lines 54–249](../../paper/stage3_graph/collars.tex#L54), perturbations vanishing on the entire core have zero jets through order two at its edge. On the outer strip \(Y\ge1\). Every nonlocal variation integrates only from the label to zero, since normalization and core values are unchanged. Nested Volterra kernels have uniformly bounded derivatives through order two by the product rule and differentiating the intermediate integration endpoints. Only the second component has a local multiplier. The moving lower endpoint contributes a first derivative times the diagonal kernel plus a value times two kernel derivatives. With \(N_h=\sup |v''|\), \(\sup|v'|\le hN_h\) and \(\sup|v|\le h^2N_h/2\), the kernel costs at most \(3M_1hN_h\). The full-step multiplier at zero is \(e^{T-2\nu L}=q_0<1\). Using the coarse Grönwall estimate only in the integral yields the one-step factor \(\rho^2(1+C\delta)\) from width \(\rho\delta\) to \(\delta\). Iterating at nested widths gives a prefactor at most \(e^{C\Delta/(1-\rho)}\), independent of the iterate. Thus the spectral radius is at most \(\rho^2\) for any finite such \(C\). A bounded Taylor extension triangularizes restriction, which is injective on the expanding plane.

**Graph construction.** In [graph.tex, lines 10–192](../../paper/stage3_graph/graph.tex#L10), the weighted sequence inverse costs at most \(40K\) and \(20K\) in its two sums. Differentiating the factored nonlinear difference leaves either a sequence entry or its variation supplying the required weight. The first expanding-cone exit has expanding displacement at least \(.9\epsilon\) and total displacement at most \((M+.1)\epsilon\). A curve point within \(\epsilon/4\) would have expanding displacement at least \(.65\epsilon\), contradicting quadratic contact and the chosen bound \(<.5\epsilon\). This proves capture by a tube around the *whole* fixed curve. The strong-to-weak compatibility uses injectivity only on the expanding plane. The weak launch equations have independent derivative columns by \([v_b]\ne0\) and \(\eta\ne0\). The two scalar implicit functions give the section graph and its tangent, with only continuity required for the strong launch.

**G5, forward returns.** [restart.tex, lines 11–192](../../paper/stage3_graph/restart.tex#L11) keeps each old slab past the cut. The uniform phase window and trace derivative determine exactly one event there even for opposite signs of successive sample offsets. With \(D=3\Delta/4\), \(11\Delta/16<-p(-D)<13\Delta/16\) and \(13/(16\cdot.99)<1\) ensure the chosen segment survives a cut. The chart change in [split.tex, lines 9–65](../../paper/stage3_graph/split.tex#L9) gives \(p(k_e)=e^{-\nu(t_{n+1}-t_n)}\) with positive denominator throughout the step. At arrival \(.99(2.87)11/16>1.95\) and \(1.01(2.88)13/16<4\). The lower radius exceeds \(1+(1.30-.001-.05)d>\lambda_{n+1}(1+d)\) after perturbation and the quadratic Taylor error. This verifies coverage of the entire reading and identifies it with the fresh launch by uniqueness.

**G6, converse.** In [converse.tex, lines 21–225](../../paper/stage3_graph/converse.tex#L21) the inverse-chart estimate of G2 gives \(B_n=B_*+O_d(\delta)\) in \(C^3\) without a perturbed fourth derivative. Since \(B_*'(1)=\rho<.4\), the sequence of backward feet contracts on a small closed interval around one in the sup metric. The resulting generator makes \(p_n(0)=0\) and \(p_n=\rho\,\mathrm{id}+O_d(\delta)\) in \(C^3\). The normalized log-derivative recursion has contraction factor at most \(\max(1/2,1/4+1/8)=1/2\). Thus the concatenating charts and inverses stay uniformly close. The identity \(p(k_n)=e^{-\nu\tau_n}\) matches the old clock and the selected label at the seam. Each interval starts anew within \(O_d(\delta)\) of the reference, has length at least \(L/2\), and needs only one finite-slab dependence estimate. This gives the tube for capture without summing timing errors or multiplying Lipschitz constants indefinitely.

## The first-turn comparison and Stage 4 interface

I checked the [algebra](../return-reconstruction/algebra/proof.md), [radial implementation](../return-reconstruction/bounds.hpp), [time comparison](../return-reconstruction/time/verify.py) and [axis proof](../return-reconstruction/axis/proof.md) against the stated inequalities. The primitive estimate uses the launch condition at zero, giving \(|\Delta w(y)|\le ey\) and initial standard deviation at most \(e/\sqrt{45}\). The first-cell lower triangle plus its reflection is a square, so a whole-row bound there safely overcounts. Symmetrization and removal of the constant direction cost \(H-(1-b_{\rm ax}^+)^2\) in the squared norm because the removed quadratic form is nonpositive. The signed covariance term must be retained before taking an upper endpoint. For the apparent singularity, \(|a-b|\le V-ab/V\) on \([-V,V]^2\) gives the factor \(1/2\) after triangular integration. The first radial cell cancels the singular term before division. The signed scalar branch in [interval.hpp](../return-reconstruction/interval.hpp#L45) reverses the endpoints for negative factors.

The slope bound needs the **chord** field in the \(-3w\) term. For curvature the derivatives \(m=n'\) and \(p=w'\) can be frozen when varying the lower-order factors since the remaining dependence is affine and the derivative changes can be restored at the perturbed endpoint. Time propagation uses the shorter guaranteed time for negative diagonal rates and the longer possible time for positive rates and edges. For a path with any edge, the waiting-time simplex bound also controls intermediate peaks. A pure decaying diagonal needs its starting value included in the peak. The strict bound \(W<.002\) up to possible first contact, plus the derivative bound and uniform local lifespan, gives continuation. The finest single-turn row leaves only about \(9.14\cdot10^{-8}\) of wave slack. Its radius does not enter the graph proof.

**F6.** In [positive.tex, lines 5–49](../../paper/four_stage_review/positive.tex#L5), the taper equals one on \(D_d\). Thus the actual curve is \(f+pZ\) there. Since \(W_1-Z\) is a linear combination of \(a,v_b\), \(\eta=\Lambda D_{\rm tr}\) with \(|\eta-1|\le\|\Lambda\|\|D_{\rm tr}-v\|<1.037\cdot10^{-15}\) using the new bounds. This proves transverse crossing at \(p=0\). The [fixed-duration induction](../../paper/stage4_transfer/induction.tex#L136) uses anchored spectral constants and no positive graph radius. The critical interior floor used in [global.tex](../../paper/four_stage_review/global.tex#L454) is also weaker than the new axis bound.

## Additional executable checks

I ran these checks from the repository root. The first uses exact rational arithmetic for all decisions. It reads the two saved, digest-checked slab and step traces of the reconstructed solver, not the older solver. It does not regenerate the radial slabs or re-prove the time recurrence. Both meshes passed all seven radii. The Stage 3 intervals lay within the printed Stage 2B balls for phase, scale and period, and eight section jet intervals intersected the corresponding Stage 4 intervals. The printed distances are diagnostic floats. A fresh reconstruction can supply the same directory layout by setting DIR to the directory containing full/ and check/.

~~~sh
DIR=${DIR:-tmp/return-reconstruction/isolation/output}
.venv/bin/python -E -B -S - "$DIR" <<'PY'
from fractions import Fraction as F
from pathlib import Path
import json, hashlib, sys
def load(p, pin=None):
    data = Path(p).read_bytes()
    if pin is not None:
        assert hashlib.sha256(data).hexdigest() == pin
    return json.loads(data)

r = Path("review")
rr = r / "return-reconstruction"
a = load(rr / "axis/certificate.json")
s = load(r / "spectral-reconstruction/rays/certificate.json")
t = load(r / "turn-reconstruction/boundary/certificate.json")
j = load(rr / "graph.json")
assert a["inputs"]["rt"] == s["table"] == t["inputs"]["rt"]
assert j["inputs"]["trial"] == t["inputs"]["trial_certificate"]
for i,k in (("phi","phase"),("nu","nu"),("T","period")):
    u,v = (F(x,a["rt_parameter_units"]) for x in a["rt_parameters"][i])
    m,h = map(F,s[k][1:-1].split(" +/- "))
    assert m-h <= u <= v <= m+h
    print(k, float(min(u-m+h,m+h-v)))
assert a["units"] == t["scalar_denominator"]
assert a["windows"]["interior"] > F("1.405277") * a["units"]
assert 4*F("1.40438")**2 > F("7.88")
assert a["collar"]["reserved_lower"] > F("1.439588") * a["units"]
for x,y in zip(("J0","J1","a0","a1","f1","f2","ca","cb"),
               ("J0","J1","axis_a","axis_ay","axis_fy","axis_fyy","alpha","beta")):
    u,v = a["section"][x]
    p,q = t["taper"]["jets"][y]
    assert max(u,p) <= min(v,q)
g = load(r / "gain-reconstruction/closure/certificate.json")["signed"]
c = g["growing"]
assert F(g["contour"]["interior"]) < 136000000
assert F(g["forward"]["operator"]) < 2010
assert 1+F(c["projector"]) < 3800
assert F(c["shift"]) < F("5.5e-14") and F(c["mu_lower"]) > F("100.15")
assert F(c["left"])*F(c["vector"]) == F(j["eta_error"]) < F("1.037e-15")
assert F(c["vector"]) < F("1.85e-17")
for mesh,pin in (("full","certificate.json"),("check","check.json")):
    d = Path(sys.argv[1]) / mesh
    out = load(rr / "time" / pin)
    z = load(d / "time/trace.json",out["sha256"]["trace"])
    grid = load(d / "slabs.json",out["sha256"]["slabs"])
    b = grid["units"]
    gain = out["units"]
    def peaks(keys):
        rows = [row for k in keys for row in z[k]]
        assert all(0 <= x <= y for row in rows for x,y in zip(row[1:6],row[6:]))
        v = [F(max(x),gain) for x in zip(*(row[6:] for row in rows))]
        dt = max(F((row[8]+row[9])*b*b + row[6]*grid["rows"][row[0]][8]*
                   grid["rows"][row[0]][9],2*b*b*gain) for row in rows)
        return v,dt
    (u,v,w,d1,d2),dt = peaks(["full","far"])
    wshort = peaks(["full","near"])[0][2]
    wins = {k:F(y,a["units"]) for k,y in a["windows"].items()}
    angle = 1 - F(max(row[-1] for row in grid["rows"]),b)
    assert angle == F(out["inward_lower"]) > F(".06324")
    assert set(out["enclosures"]) == {"2e-27","3.5e-11","1e-10","3e-10","4e-10","single","box"}
    if mesh == "full":
        assert angle > F(".06976755")
        assert F(out["enclosures"]["box"]["radius"]) == F("8.135e-10")
        assert F(out["enclosures"]["single"]["radius"]) == F("9.422e-10")
    for key,res in out["enclosures"].items():
        e = F(res["radius"] if "radius" in res else key)
        for val,k in zip((u,v,w,d1,d2),("primitive_L2","primitive_sup","W","D","D2")):
            assert val*e == F(res[k])
        assert wins["slope"] - e*dt >= F(res["slope"]) > 15
        assert min(wins[k] for k in ("interior","before","after")) > w*e/2
        assert wshort*e/(2*wins["tight"]) == F(res["time"]) < F(".0001")
        assert w*e < F(".002")
        if key=="4e-10":
            assert F(res["time"])<F(".000038768")
            assert w*e<F(".001977") and d1*e<F(".2921") and d2*e<F("27.030")
        if key=="box":
            assert d1*e < F(".25") and d2*e<25 and u*e < F(".00005")
    print(mesh,len(out["enclosures"]),"rows checked")
print("PASS")
PY
~~~

The second check uses SymPy to expand independent formal radial derivatives for \(y>0\). Here \(a,c\) denote the frozen reference wave and slope, \(p,k\) the current first and second wave derivatives, and \(d,B,V,U\) the variations of \(n,b,S,G\). It passed all coefficient identities. Extension to zero uses the average identities in G3 and the first-return proof.

~~~sh
.venv/bin/python -E -B - <<'PY'
from sympy import symbols, expand
y,n,G,S,w,p,k,m,a,c,h,d,B,V,U = symbols("y n G S w p k m a c h d B V U")
g = 2*y*n**2*G
s = (2*n**2*G-3*S)/y
n1 = (w-2*n)/y
rules = {y:1,n:n1,G:g,S:s,w:p,p:k,
         d:(h-2*d)/y,B:y*V,V:(4*n*G*d+2*n**2*U-3*V)/y,U:2*y*n**2*U+4*y*n*G*d}
D = lambda expr: expand(sum(expr.diff(key)*value for key,value in rules.items()))
b2 = 2*n**2*G-2*S
R = y*(2*n**3*G-3*S*n)
Z = 6*n**2*G-3*S
slope = D(R)+2*b2*a+3*y*S*c
target = (n**2*(6*w-16*n+4*y**2*n**3+4*a),
          (12*n*w-48*n**2+20*y**2*n**4+8*n*a)*G+12*S,
          3*y*c-4*a-3*w+12*n,Z)
for key,value in zip((G,n,S,w),target):
    assert expand(slope.diff(key)-value)==0
L = p*B+y*(2*w-3*n)*V+y*Z*d+2*y*n**3*U
assert expand(D(L)-k*B-sum(x*z for x,z in zip(target,(U,d,V,h))).subs({a:w,c:p}))==0
P = 16*n**2*p+(20*n*w-48*n**2+20*y**2*n**4)*m+20*y*n**4*w-24*y*n**5+8*y**3*n**7
Q = 12*m-13*p
H = 12*n-7*w
assert expand(5*b2*p+2*D(b2)*w+D(D(R))-(G*P+S*Q+s*H).subs(m,n1))==0
assert expand(P.diff(n)-(32*n*p+(20*w-96*n+80*y**2*n**3)*m+
                 80*y*n**3*w-120*y*n**4+56*y**3*n**6))==0
assert expand(P.diff(w)-20*n*m-20*y*n**4)==0
print("PASS slope source curvature")
PY
~~~
