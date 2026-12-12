"""Collects the K1 verification outputs into results.json (machine-readable summary)."""
import os, json
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')


def load(name):
    p = os.path.join(R, name)
    return json.load(open(p)) if os.path.exists(p) else None


sym = load('sym_verify.json')
adv = load('adv_search.json')
adv2 = load('adv_search2.json')
pre = load('precise_recheck.json')
step = load('step_check.json')
multi = load('multi_input.json')
reg = load('region_scan.json')
art = load('artifact_check.json')

summary = {
    'claim': 'K1: T5  s1(2s1+s3) < k(s1-s2+s3)(s1+s2+s3) for k=|X| and k=|Y|; with (i): s3/s1 > 2/(4k-1)',
    'verdict': {'refuted': False, 'overstated': False, 'confidence': 'high'},
    'independent_derivation': [
        'A1 frame picture: v=D^{1/2}conj(alpha) (Alice), D^{1/2}beta (Bob), sum v v^dag = D=diag(s), p(a,b) >= |v_b^dag v_a|^2.',
        'Averaging: sum_i |v_i|^2 r_i(n) = e^dag D e = (S+Delta n_z)/2, sum |v_i|^2 = T, so max_i r_i >= a(n) for every frame of either party.',
        'Two-vector lemma: r_P > 1-a, r_Q >= a  =>  r_P + r_Q > 1  =>  non-orthogonal picks; Q inputs never enter.',
        'Bad set of one P input: B={n: r_i <= 1-a(n) for all i}; slacks d_i = tau_i - n.h_i >= 0 on B, tau_i = 2(1-a)(1+t_i)-1.',
        'Budget: sum_{p_i>0} p_i d_i = (2-(S+Delta n_z)/T)(S+Q\') - S - Delta n_z <= 2 s3 - 2 Delta n_z (Q\'<=s3, coefficient >= 0).',
        'd_i = alpha_i - n.(h_i+beta_i z), beta_i = Delta(1+t_i)/T >= 0; kappa_i=|h_i+beta_i z| >= 1+beta_i h_iz; sum p_i kappa_i >= S + (Delta/T)(Delta - s3).',
        'Bathtub (Archimedes + layer cake): int_B (alpha - kappa n.k) >= kappa A^2/(4pi) when the integrand is >= 0 on B; and int_B n_z >= A^2/(4pi) - A.',
        'Chain: (sum p kappa + 2 Delta) A/(4pi) <= 2(s3+Delta); sum p kappa + 2 Delta >= Q = 2 s1(2 s1+s3)/T, so mu(B) <= b5 = (s1-s2+s3)T/(s1(2s1+s3)).',
        'Union bound over the k inputs of P: k b5 < 1 gives a classical perfect strategy; equality case excluded (Delta>0: every B is the same south cap a.e.; Delta=0: zones containing great circles in their interiors since tau >= s3/T > 0; s3=0 has b5=0 at Delta=0).',
        'With (i) Delta < s3: F(Delta)=k(Delta+y)-(2+y)/(2-Delta+y) increasing on [0,y] (k>=2), so admissible iff F(y)>0 limit, i.e. y > 2/(4k-1) strictly (holds even with non-strict T5).',
        'T5 => T4 (T <= 2s1+s3) => T3 (2k <= m); T2 (s1 < 2k s3) needs T5 together with (i) [2/(4k-1) > 1/(2k)] (or the separate rule 4b): T5 alone allows s=(1,0,0) at k=3.',
    ],
    'checks': {
        'sym_verify (exact, sympy)': None if sym is None else {'n_pass': sym['n_pass'], 'n_total': sym['n_total']},
        'adv_search (numerical, Nelder-Mead, 10 spectra x K in {3,4,5,6,8}, 8 starts each)': None if adv is None else adv.get('summary'),
        'precise_recheck (adaptive quadrature of best frames)': None if pre is None else pre.get('summary'),
        'adv_search2 (numerical, Powell, random spectra)': None if adv2 is None else adv2.get('summary'),
        'step_check (numerical, each proof step on 302 frames)': None if step is None else step.get('summary'),
        'multi_input (numerical, 40 cases just outside T5)': None if multi is None else multi.get('summary'),
        'artifact_check (rotated E\' at Delta=0: ratio exactly 1 by quadrature)': None if art is None else {k: art[k] for k in ('max_ratio_quad', 'max_ratio_meridian_4000')},
        'region_scan (numerical)': reg,
        'track_symbolic_checks_reproduced': 'ran a scratch copy of the track symbolic_checks.py: all 33 checks passed (logs/track_symbolic_repro.log); reproducibility only, not used as evidence',
    },
    'notes': [
        'S4 lattice margins down to -8.4e-5 occur only for band-shaped bad sets where the slack bathtub is an equality; they are lattice (N=300000) discretization error. Final per-input ratios were re-evaluated with exact-in-z roots and adaptive quadrature in phi: max ratio - 1 = -3.6e-10 (Delta=0, tight case).',
        'Coarse phi grids (nphi=600-20000) produced ratios up to 1.0042 (optimizer exploiting the grid) and 1.00000025; adaptive quadrature shows these are artifacts.',
        'Numerical checks cannot prove the bound; the exact status rests on the analytic proof, which was re-derived step by step and whose algebra was re-checked symbolically.',
        'T5 is a necessary condition only; at Delta>0 it is not tight (best frames found reach 59% of b5 at the 5x8 vertex, 62.5% at 4x11, matching the track).',
    ],
}
json.dump(summary, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps(summary['checks'], indent=1)[:4000])
