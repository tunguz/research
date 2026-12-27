# Stage 1 and Stage 2 audit through the physical growing direction

**Verdict.** I found no failed implication in this part of the proof on the stated analytic and arithmetic assumptions. The strongest additional check here is a new integer proof of the finite contour inequalities and root count from the enclosed coefficients. It checks the downstream mathematics even if the earlier contour and winding programs are set aside. It assumes the upstream coefficient enclosures. This review examined derivations, interfaces and selected implementation paths. It did not rerun the large inverse products or establish the correctness of every native or library operation.

## Findings and qualifications

* **Two earlier computations are still essential.** The inverse reconstruction takes the polynomial residual from [rt-independent/residual](../rt-independent/residual/README.md) and the geometry from [rt-independent/geometry](../rt-independent/geometry/README.md). The chart reconstruction still needs the 129-slab [defects](../trial-independent/defects.md) and [transport](../trial-independent/transport.md). These dependencies should be included in any new verification packet. The graph check imports [transport_bridge.py](../turn-reconstruction/transport_bridge.py) from a directory named for Stage 4. Lines 13–58 need just the Stage 2A data and generic checks. There is no mathematical dependence on nonlinear evolution.
* **The precise residual matters.** The rounded terminal allowances with ordinary gains give about \(6.103124838796262\,10^{-16}\). This clears the \(6.104\,10^{-16}\) hypothesis used in [closure/certify.py](../gain-reconstruction/closure/certify.py) lines 11–17. It exceeds the more precise [paper bound](../../paper/four_stage_review/spectrum.tex) lines 274–279 by \(8.31\,10^{-23}\). Using the unrounded terminal row restores positive slack of \(9.58\,10^{-33}\). The combined primitive estimate with rounded allowances clears the long decimal by \(1.36\,10^{-19}\). Retain the 1,024-cell proof. A coarser pass or a generic PASS label alone fails to establish the required precision.
* **Scope of receipt checks.** [graph.py](../return-reconstruction/graph.py) lines 31–99 checks input identities, rank, caps and enclosures given the producers. It trusts assertions in their reports, including the residual, winding and growing-line bounds. Recompute the upstream outputs before using it, or compare against independently authenticated digests. A set of internally consistent receipts by itself cannot establish their mathematical claims.
* **Two apparent arithmetic hazards are harmless for this instance.** The division at [boxes.py](../trial-independent/boxes.py) lines 43–49 is exact because the recurrence starts at zero and adds multiples of four in integers. The minimum signed integer hazard found by the [interval review](../interval-independent/README.md) lines 101–108 is outside the bounded stencil inputs. The latter still deserves a range guard for future reuse. The high and finite spectral calculations retain shared FLINT/Arb arithmetic. Isolated reimplementation and arithmetic controls leave this trust assumption in place.

## Stage 1

The inverse and residual obligations separate at the coarse table. [Finite construction](../rt-reconstruction/finite/README.md) and [integer solver](../rt-reconstruction/finite/lines.cpp) use the same scalar replacement in the primary domain and no replacement in the sharp domain. I checked the signed frequency images, radial mirrors, zero-axis multiplicities, identity column exception, stride-two odd row and ordinary suffix difference. The lower recurrence has propagation factor bounded by \((4/5)^h\) for stride \(h\), so one Euclidean to component conversion after summing the geometric series costs less than eight. All 37,812 low inputs require the rectangular output. [certify.cpp](../rt-reconstruction/finite/certify.cpp) lines 67–117 charges discarded entries and matrix uncertainty, and bounds the sum of absolute dot terms before the signed lift modulo \(2^{64}\). LAPACK supplies candidates only.

For the [exterior proof](../rt-reconstruction/exterior/README.md) the 6,454 primary and 2,446 sharp rectangles cover the high inputs within the finite rectangle. I checked the separate omitted division and unbounded complement arguments. The individual maxima are upper bounds, since opposite time images can cancel. The sharp low total degree cap 102 is conservative since the largest admissible even time index is 24 and the radial index is at most 77.

Write \(D=I-UV\). A strict weighted column defect makes \(UV\) invertible. Hence \(V\) is injective and, being a square low block plus the identity, is also onto. Thus \(U\) is invertible. For candidate column norms \(m_i\), range weights \(H_i\) and normalized defects \(d_i\), the inverse norm from the weighted range is bounded by \(\max_i m_i/[H_i(1-d_i)]\). Applying the affine bound a second time gives the ordinary component costs used in [join/check.py](../rt-reconstruction/join/check.py) lines 55–118. The two different norms here are intentional.

The [joint argument](../rt-reconstruction/join/README.md) gives Lipschitz constant below .000656 at \(2^{-277}\). The total and split residual premises yield correction below \(2^{-285}\) and \(2^{-286}\), respectively. The [residual comparison](../rt-reconstruction/join/compare_residual.py) verifies the numerical hypotheses against the separate residual. To recover both omitted equations, every normalized absolute matrix entry scales by an integer power of the common width factor. Convexity on positive widths and summation of nonnegative entries justify the chord estimate. The reduced-width sharp defect is below .794852. This suffices for differentiated residuals, without the optional endpoint argument. The geometric identities still need the parity, commutator and reflected sharp equations in [echo.tex](../../paper/four_stage_review/echo.tex) and the tensor calculation. The common joint correction bounds the error of the period mean times \(2\pi\) with just one allowance. The signs at the generator persist by retaining a strictly positive compact part of the radial integral before taking the limit.

## Stage 2A and the continuum interface

I checked the rising turn convention, optical Jacobian orientation, physical duration correction and integrated derivative in [the chart proof](../trial-reconstruction/proof.md). The phase is the selected decreasing axial root plus \(\log(2)/\nu\). The independent axis, trial, spectral and geometry enclosures for \(\nu,T,\phi,\rho\) have common intersections wherever supplied. This is a consistency test. Identification comes from the same normalized reference, root isolation and the common physical clock. The terminal primitive has derivative \(V\eta_x\), so the local derivative coefficient is \(\beta_x+\sigma\eta_x\). At the anchor the two primitive errors agree. Splitting at \(\eta\) and using Cauchy–Schwarz gives the combined estimate. The replay below also uses the ordinary estimate without this improvement.

For [high inputs](../spectral-reconstruction/high/README.md), the derivative has zero moments through degree 79, hence both values at the endpoints vanish. This justifies the signed integration by parts. The first cell needs the separate Hardy bounds. The derivative coefficient of the local term is \(-JZ\), and the derivative of that coefficient cancels at half weight after taking real parts. The [low columns](../spectral-reconstruction/space/README.md) include omitted output, and the [time approximation](../spectral-reconstruction/time/README.md) distinguishes the finite reference strip from the small correction disk. Extending the actual correction over the wide reference strip would require additional regularity.

The new [finite gains](../gain-reconstruction/proof.md) consume the new [Gram blocks](../spectral-reconstruction/gram/README.md) directly. In the optional old-block comparison, 6,941 trace-control entries fail direct interval inclusion. The [transfer proof](../spectral-reconstruction/transfer.md) constructs one simultaneous positive semidefinite increment per block via symmetric diagonal dominance. This is sufficient because monotonicity of \(\mathrm{tr}(OACA^*)\) is applied to whole rectangles before distributing signed cross terms. Entrywise containment of the true Gram in all older boxes would overstate this result.

For the [continuum closure](../gain-reconstruction/closure/README.md), the derivative coordinate \(\sqrt{\nu x}\,u_x\), \(x=e^{-\nu r}\), evolves freely by damped translation. Its outgoing time trace is bounded in \(L^2\), so approximation passes the integrated equations to rough data. The projection of dilation onto low modes contributes a boundary trace even though low input does not drive high modes by dilation. The signed energy estimate and the weaker unsigned backup both give feedback below one. The fixed endpoint is free dilation plus a compact operator by the gain of one derivative and the compact embedding of the anchored space into continuous functions. Outside the free disk, the Fredholm alternative gives invertibility from injectivity. Subtracting the free resolvent makes the exterior projection compact. Norm continuity along the homotopy preserves its finite rank. At the finite end the quotient is compressed dilation, so the exterior rank equals the three counted below. Bootstrapping with the free resolvent identifies generalized eigenvectors at all finite smoothness levels.

The gauge variations in [section_proof.md](../../output/verification/reduced/section_proof.md) lines 28–114 give eigenvectors \(a,v_b+a\) of multipliers \(1,\rho^{-1}\). Differentiating the fixed rescaled duration contributes \((\rho^{-1}-1)a\) to the second identity. Their section determinant is \(2a(0)f'(0)>0\). Together with the constructed simple growing line these exhaust rank three. The left functional annihilates both gauge directions, so projecting the trial into the section leaves its overlap unchanged. The bound \(57.577(1.800\,10^{-17})<1.037\,10^{-15}\) establishes transversality. The graph theorem still needs its moving-label and collar arguments.

## Additional exact finite proof

Use only the coefficient enclosures in [polys.json](../gain-reconstruction/polys.json). Let \(n=81\), \(D=|p|^2\) and \(Y\) be a squared-gain numerator. For
\[
 F(x)=D(x)-D(1)\quad\text{or}\quad
 F(x)=Y(1)D(x)-D(1)Y(x)
\]
we know \(F(1)=0\). Enclose its Chebyshev coefficients of index \(j>0\) by centers \(m_j\) and radii \(e_j\). Bound from below by
\[
 \sum_{j>0} m_j(T_j(x)-1)-(1-x)\sum_{j>0}j^2e_j .
\]
This uses \(0\le1-T_j(x)\le j^2(1-x)\) and enforces the cancellation exactly. Put \(x=(1-t)/(1+t)\), \(t\ge0\), and multiply by \((1+t)^n\). The coefficient of \(t^k\) from \(T_j\) is
\[
 W_{kj}=\sum_i(-1)^i {2j\choose 2i}{n-j\choose k-i},
\]
by taking the real part of \((1+i\sqrt t)^{2j}\). All 567 nonconstant lower coefficients, divided by \({81\choose k}\), exceed \(7.45\,10^{-5}\). The leading coefficient handles \(x=-1\) by continuity. Thus the determinant square has minimum above 1300.434826963502 and all six ratios have maxima at \(x=1\).

For the root count, moving from \(p\) to its coefficient midpoint \(p_c\) costs less than one on the unit circle. The determinant lower bound ensures zero-free homotopy there. Form \(f(s)=(1-s)^n p_c((1+s)/(1-s))\) up to a positive factor. The exterior maps to the right half-plane. The leading coefficient of \(f\) is nonzero and \(f(1)\ne0\) by the positive leading coefficient of \(p_c\). Write \(f(iw)=A(w)+iB(w)\). The signed remainder sequence starting with \(B,A\) ends at a nonzero constant. Interior sequence zeros preserve variations since their neighbors have opposite signs. At a zero of \(B\), the variation drops by one for a jump of \(A/B\) from negative to positive infinity, increases for the reverse jump and is unchanged without a sign change. Since \(A/B\to0\) at both ends, lifting \(\pi/2-\arctan(A/B)\) gives argument change \((78-3)\pi\) upwards along the imaginary axis. The positive right-half contour traverses this axis downwards and gains \(81\pi\) on its large semicircle in the limit. Hence the count is \((81-75)/2=3\) exterior, with multiplicity. Neither this calculation nor the rank argument identifies the continuum eigenvalues by the finite roots.

### Standalone replay

Run the following with ordinary Python 3 from the repository root, with assertions enabled. Floats are used only for displaying trial margins.

~~~python
from math import gcd, comb
from fractions import Fraction as Q
import json

def read(name):
    with open("review/"+name+".json") as stream:
        return json.load(stream)

trial = read("trial-reconstruction/chart")
bridge = read("return-reconstruction/graph")["bridge"]
for row in ("limits","unscaled"):
    for key in ("V","V_combined"):
        charge = sum(Q(v)*trial["gains"][key if k=="V" else k]
                     for k,v in bridge[row].items())
        total = (trial["nominal"][1]+charge)/2**320
        assert total < Q("6.104e-16")
        slack = Q("6.1031240077168128e-16")-total
        print(row,key,float(slack))
        if row=="unscaled" or key=="V_combined":
            assert slack > 0

p = read("gain-reconstruction/polys")
n, S = 81, 2**128
D = p["D"]
assert p["bits"]==128 and len(p["Y"])==6
def edge(r):
    assert len(r)==82 and all(a<=b for a,b in r)
    return tuple(map(sum,zip(*r)))
def prod(a,b):
    v = [x*y for x in a for y in b]
    return min(v),max(v)
d = edge(D)
assert d[0] > S*Q("1300.434826963502")
W = [[sum((-1)**i*comb(2*j,2*i)*comb(n-j,k-i)
          for i in range(min(j,k)+1)) for j in range(n+1)]
     for k in range(n+1)]
def positive(box):
    m = [a+b for a,b in box]
    m[0] = -sum(m[1:])
    fee = sum(j*j*(b-a) for j,(a,b) in enumerate(box))
    for k in range(1,n+1):
        t = sum(x*y for x,y in zip(m,W[k]))-2*fee*comb(n-1,k-1)
        assert t*10**7 > 745*2*S*S*comb(n,k)

positive([(a*S,b*S) for a,b in D])
for Y in p["Y"]:
    y = edge(Y)
    box = []
    for u,v in zip(D,Y):
        a,b = prod(y,u)
        c,e = prod(d,v)
        box.append((a-e,b-c))
    positive(box)

edge(p["p"])
assert p["p"][-1][0] > 0
assert sum(b-a for a,b in p["p"]) < 2*S
v = [a+b for a,b in p["p"]]
f = [sum(x*sum((-1)**(k-i)*comb(j,i)*comb(n-j,k-i)
               for i in range(k+1)) for j,x in enumerate(v))
     for k in range(n+1)]
assert f[-1] and f[-2]
A = [x*(-1)**(k//2) if k%2==0 else 0 for k,x in enumerate(f)][:-1]
B = [x*(-1)**(k//2) if k%2==1 else 0 for k,x in enumerate(f)]
seq = [B,A]
while len(seq[-1])>1:
    a,b = seq[-2:]
    while len(a)>=len(b):
        c = a[-1]*(-1 if b[-1]<0 else 1)
        a = [x*abs(b[-1])-c*y for x,y in zip(a,[0]*(len(a)-len(b))+b)]
        while a and not a[-1]:
            a.pop()
        assert a
        g = gcd(*a)
        a = [x//g for x in a]
    seq.append([-x for x in a])
def V(z):
    signs = [r[-1]*z**(len(r)-1)>0 for r in seq]
    return sum(x!=y for x,y in zip(signs,signs[1:]))
assert (len(seq),V(-1),V(1))==(82,78,3)
~~~
