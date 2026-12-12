"""Collect the K2 verification results into results.json (no Markdown report by rule)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, "results")


def load(name):
    p = os.path.join(R, name)
    return json.load(open(p)) if os.path.exists(p) else None


out = {
    "claim": "K2 (track K, round 2): every pseudo-telepathy game has s1 < m s3 (m=|X|+|Y|); at threshold 1/2 "
             "with the common ray uniform on H the per-input bad set has mu_H <= s3/s1, attained by "
             "E = {(sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0)} whose bad set is {0<=n_z<=s3/s1}.",
    "verdict": "not refuted; proof re-derived independently and found complete (exact); numerics agree",
    "labels": {
        "independent_derivation": "exact (hand proof, algebra checked by sym_check.py with sympy)",
        "sym_check": "exact (sympy)",
        "adv_search, adv_search2, adv_search3": "numerical (own latitude-circle integrator, Nelder-Mead/DE, own seeds)",
        "relaxed_set": "numerical (grid), side check of the 'factor 2 lost in the relaxation' remark",
    },
    "independent_derivation": [
        "Frame model (A1, re-checked numerically in validate.py): each input gives v_i=(w_i,g_i) with "
        "sum v_i v_i^dag = D=diag(s1,s2,s3); p_i=|w_i|^2, q_i=|g_i|^2, P_i=p_i h_i the Bloch vector of w_i.",
        "Overlap with e(n)=(c(n),0): |e^dag v_i|^2=(p_i+n.P_i)/2 (S1-S3). Moments: sum p_i=S=s1+s2, "
        "sum P_i=Delta z, Delta=s1-s2 (S4); sum q_i = s3.",
        "Bad at threshold 1/2: r_i<=1/2 <=> q_i-n.P_i>=0 (S5); for p_i>0 the slack d_i=q_i/p_i-n.h_i>=0 on B, "
        "and sum_{p_i>0} p_i d_i = sum_{p_i>0} q_i - Delta n_z <= s3 - Delta n_z exactly (S6).",
        "Bathtub: f=alpha-kappa n.k>=0 on B, area A: area{n in B: f<=sigma} <= area{alpha-sigma<=kappa n.k<=alpha} "
        "<= 2 pi sigma/kappa (Archimedes, S7), so int_B f = int_0^inf area{f>sigma} dsigma >= kappa A^2/(4pi) (S8). "
        "Equality iff B = band {alpha-kappa A/2pi <= kappa n.k <= alpha} a.e. with the band inside [-1,1] (S9).",
        "Apply to each d_i (kappa=1, k=h_i) and to n_z on H (alpha=0, k=-z): S A^2/4pi <= s3 A - Delta A^2/4pi, "
        "i.e. 2 s1 A/4pi <= s3, mu_H(B)=A/2pi <= s3/s1 (S10). Outcomes with p_i=0 have r=0 and only lower sum q.",
        "Union bound over all m inputs of both parties (same D, same e(n)): if m s3 < s1 some n in H is good for "
        "all inputs; picks with |<e,x>|^2>1/2 and |<e,y>|^2>1/2 are non-orthogonal (S11), giving a perfect "
        "deterministic strategy. Hence s1 <= m s3.",
        "Strictness (my own check of Step 6): at s1=m s3 a cover of H by the m closed bad sets forces each to have "
        "mu_H = 1/m and pairwise null overlaps. Delta>0: equality in the n_z bathtub forces B = {0<=n_z<=s3/s1} a.e. "
        "Delta=0: equality in every d_i bathtub forces B = band with axis h_i for every i with p_i>0; bands with "
        "non-parallel axes cannot coincide (the set would be SO(3)-invariant, but 0<A<4pi), so all h_i = +-h; "
        "sum p_i h_i = 0 forces both signs, so B = {-t_- <= n.h <= t_+} with t_+-, >= 0, i.e. it contains the great "
        "circle h-perp in its closure; B inside H then forces h=+-z and the band to be {0<=n_z<=s3/s1}. "
        "So all m bad sets coincide a.e. with a zone of measure 1/m>0: contradiction for m>=2 (every "
        "pseudo-telepathy game has |X|,|Y|>=2). Hence s1 < m s3.",
        "Sharpness: E resolves D, is D^{1/2} times an orthonormal basis (S12), r_1=r_2=s1(1+n_z)/(2(s1+s3)), "
        "r_3=(1-n_z)/2 (S13, from the vectors), bad set exactly {0<=n_z<=s3/s1} (S14), mu_H = s3/s1 (S15); every "
        "inequality of the chain is an equality for E (S16, S17). So a union bound built on a per-input bound "
        "cannot beat m s3/s1 < 1, i.e. constant 1.",
    ],
    "integrator_bug_found_and_fixed": "My first latitude integrator dropped the double root z=q/P_z of the "
        "tangency quadratic when rounding made its discriminant slightly negative (outcomes with P parallel to z, "
        "where L(z) jumps). It then reported ratio 1.000000125 for an E-like K=5 frame. Exact zone computation gives "
        "0.999999875 (top of zone min_i q_i/P_iz); after the fix (always add -b/2a) the integrator agrees. The "
        "spurious excess was my bug, not a counterexample; this shows that excesses of order 1e-7..1e-13 over 1 "
        "are integration artefacts near jumps/tangencies.",
    "sym_check": load("sym_check.json"),
    "validate": load("validate.json"),
    "adv_search_summary": load("adv_search_summary.json"),
    "adv2_summary": load("adv2_summary.json"),
    "adv3_summary": load("adv3_summary.json"),
    "adv3_partial": {t: load("adv3_%s.json" % t) for t in ("c099_001", "v5x8", "ss_010", "a085_020")},
    "relaxed_set": load("relaxed_set.json"),
    "track_symbolic_checks_copy": load("track_copy_symbolic_summary.json"),
    "caveats": [
        "Numerical searches: 8 spectra x K in {3,4,5,6,8} (E-seeded + random with threshold continuation + DE for "
        "K<=4), plus 6 more spectra with random starts only for K up to 10; local optimizers. Random starts with "
        "K>=8 mostly stalled on empty bad sets (flat objective), so coverage there rests on the E-seeded runs. "
        "Max ratio over all runs: 1 + 1.6e-15 (quad) / 1 + 2.7e-15 (Gauss-Legendre). Supports, does not prove.",
        "The claim's remark 'the factor 2 was lost in the relaxation sum (p_i n.h_i)^+ <= s3' is an attribution, "
        "not a theorem; see relaxed_set (the relaxed set can reach about 2 s3/s1 at s3/s1 ~ 1/2 but for E-type "
        "frames it equals B). A1's chain integrates the pooled, folded inequality, which is tight only on the "
        "boundary of B; the new chain integrates an exact identity of per-outcome slacks.",
        "'The constant in (ii) is 1' means (ii) holds with constant 1 (proved) and A1's union-bound method cannot "
        "give less (shown by E); it does not mean 1 is optimal for actual games.",
        "Evidence wording: equality is reached not only by E but by E with split outcomes and diagonal phases "
        "(and, at s1=s2, other frames with the same zone bad set); this does not affect the claim.",
    ],
}
json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1)
print("wrote results.json")
