"""Exact checks of the external edition against the saved records. Python 3.11+."""
import gzip
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVIEW = ROOT / 'review'
AUDIT = REVIEW / 'whole-reconstruction-audit'
sys.path[:0] = [str(HERE), str(AUDIT)]
import assemble
import joins

PIN = 'd5fe33f9886da85640bf08ece1548559a3372a2db94bb35a7d151e4b45d4450a'
T = ('1.7227262011139106749857559727881918622210', '1.7227262011139106749857559727881918622211')
GAMMA = ('.3739607160125740501777636897', '.3739607160125741071499643380')
MASS = ('.03010450', '345755')
LARGE_SHA = 'de1b796d08a95dc3e7ac226bc6b8274e6b790f06b221dff0eee608eb19881dc9'


def need(ok, field):
    if not ok:
        raise ValueError(field)


def logs(x, shift):
    def unit(t):
        need(1 <= t <= 2, 'log range')
        z = (t-1)/(t+1)
        partial = sum(2*z**i/i for i in range(1, 121, 2))
        return partial, partial+2*z**121/(121*(1-z*z))
    return tuple(a + shift*b for a, b in zip(unit(x / 2**shift), unit(F(2))))


def exponential_upper(x):
    # Round up once before taking powers to keep the rational sizes small.
    x = F(-((-x * 2**128)//1), 2**128)
    need(0 < x < 16, 'exp range')
    s = a = F(1)
    for i in range(1, 51):
        a *= x/i
        s += a
    return s + a*x/51/(1-x/52)


def numerical(chain):
    t0, t1 = map(F, T)
    axis = joins.scales()['T']
    need(t0 < axis[0] <= axis[1] < t1, 'dyadic clock')
    spectral = chain['spectrum']
    m0, m1 = map(F, spectral['mu'])
    g0, g1 = map(F, GAMMA)
    need(tuple(map(F, spectral['gamma'])) == (g0, g1), 'second exponent computation')
    need(g0 + F('4.22e-29') < t0/logs(m1,6)[1] < t1/logs(m0,6)[0]
         < g1 - F('9.31e-29'), 'printed exponent margins')
    # The opposite log endpoints witness actual failures for the wider input boxes.
    center, radius = F('100.15346556405219474910905'), F('3.5145e-14')
    need(center - radius < m0 < m1 < center + radius, 'rounded multiplier')
    need(axis[0]/logs(center+radius,6)[0] < g0 and
         axis[1]/logs(center-radius,6)[1] > g1, 'rounded multiplier warning')
    t, dt = F('1.72272620111391'), F('1e-14')
    need((t-dt)/logs(m1,6)[0] < g0 and (t+dt)/logs(m0,6)[1] > g1,
         'rounded duration warning')
    need(F('2.674040') < 1/g1 < 1/g0 < F('2.674115'), 'rate comparison')
    need(chain['background']['joint_error'] == '2^-286' and
         chain['background']['used'] == '2^-277', 'RT charge')
    combined = F('6.1031240077168128e-16') - F(chain['window']['trial_combined_slack'])
    need(0 < combined < F('6.101761e-16') < F('6.104e-16'), 'combined trial residual')
    trial = joins.read('trial-reconstruction/certificate')['conditional_on_transport']
    for name, gate, gap in (('ordinary', '6.103125e-16', '8.75e-20'),
                            ('combined', '6.101761e-16', '2.23e-19')):
        charge = F(trial[name+'_upper'])
        need(0 < charge < F(gate) and F('6.104e-16')-charge > F(gap), name+' trial')
    primary = joins.read('rt-reconstruction/join/certificate')['inverse']['primary']
    need(F('.457786') - F(primary['low_max']) > F('1.48e-7') and
         F('318.797') - F(primary['two_pass']) > F('4.14e-4'), 'primary margins')
    for sign, cap in (('positive', '.999995324'), ('negative', '.999191469')):
        row = chain['induction'][sign]
        need(0 < F(row['E_upper']) < F('.001629612') < F('.015') and
             0 < F(row['t43_fraction']) < F(cap) < 1, sign+' induction')
    err = F('1.12e-15')
    for threshold, outer, slack in [('.0003322','3.11e-90','1.55e-9'),
                                    ('.0003624','3.39e-90','2.93e-7')]:
        need(F(threshold)-(1+err)*F(outer)*m1**43 > F(slack), 'entry margin')
    need((1-err)*F('1e-90')*m0**44 > F('.0106'), 'outer index')
    need((1+err)*F('3.11e-90')*F('100.154')**43 >= F('.0003322'), 'rounded multiplier warning')
    need((F('1e-9')+F('1.43e-20'))/F('3.30462') < F('3.03e-10') <
         F('1e-9')/F('3.30'), 'reset margin')
    c = joins.read('positive-reconstruction/cylinder/certificate')
    numer = c['enhanced']['current']['energy'][1]
    y = F(numer, c['units'])
    need(c['units'] == 2**224 and 0 < y < F('.005897440977254'), 'energy')
    x = 2*y
    z = 4*t1 + g1*logs((1+F('1.12e-15'))/F('.0003322'),11)[1]
    price = 1500*(x-x**2/2+x**3/6-x**4/24+x**5/120)*exponential_upper(z)
    need(price < F('345754.600062') < F(MASS[1]), 'upper conversion')
    out = chain['outcomes']
    need(out['mass'] == list(MASS) and (out['cuts'],out['leaves'],out['paths']) ==
         (112,992,335), 'phase covers')
    return str(numer)


def covers():
    data = gzip.decompress((REVIEW/'trapping-independent/certificate-leaves.jsonl.gz').read_bytes())
    crossing = joins.read('positive-reconstruction/crossing')
    need(hashlib.sha256(data).hexdigest() == crossing['leaves_sha256'], 'crossing stream')
    atlas = joins.read('turn-reconstruction/handoff')
    spans = []
    for r in map(json.loads,data.splitlines()):
        a,b = map(F,atlas['positive']['groups'][r['g']]['x'])
        j,n = r['j'],r['d']
        need(0 <= j < n and a < b and a+(b-a)*(j+1)/n == F(r['phase_upper']), 'leaf')
        spans.append((a+(b-a)*j/n,F(r['phase_upper']),F(r['bounds'][3])))
    spans.sort()
    need(len(spans) == 992 and spans[0][0] == F(7,32) and spans[-1][1] == 22 and
         all(a[1] == b[0] for a,b in zip(spans,spans[1:])), 'seam')
    need(min(spans,key=lambda item:item[2]) ==
         (F('10.5625'),F('10.59375'),F('.03010450164')), 'positive figure')
    neg = joins.read('negative-independent/certificate')['paths']
    need(max((v[2],k) for k,v in neg.items()) == (108687509388,'g5b0'), 'negative figure')


def verify():
    need(joins.digest(AUDIT/'certificate.json') == PIN, 'audit receipt')
    cert = joins.read('whole-reconstruction-audit/certificate')
    need(cert['status'] == 'PASS_CONDITIONAL_RECONSTRUCTION_AUDIT', 'status')
    need(joins.source_scope() == cert['sources'], 'audited sources')
    need(len(cert['controls']['commands']) == 56 and len(cert['matches']) == 19, 'audit counts')
    for key, expected in cert['matches'].items():
        need(joins.digest(REVIEW/(key+'.json')) == expected, key)
    chain = joins.exact()
    need(chain == cert['joins'], 'reconstructed comparisons')
    energy = numerical(chain)
    covers()
    for key, name in assemble.SOURCES.items():
        need((HERE/'supplements'/(key+'.tex')).read_text() == assemble.assemble(key,name), key)
    for file, values in {'paper': (*GAMMA,*MASS,'3.39','3.11'),
                         'scope': (*T,*GAMMA,*chain['spectrum']['mu'],*MASS,
                                   '4.22', '9.31', r'\eqref{eq:spec-mu}'),
                         'audit': ('.457786','318.797','1.48','4.14','8.75','2.23','1.55','2.93'),
                         'spectrum': (*chain['spectrum']['mu'],'6.101761','6.104'),
                         'positive': (energy,*MASS,'.00411136','345754.600062'),
                         'global': ('.108708',),
                         'refs': (PIN, LARGE_SHA, 'choptuik-neon-latex.zip',
                                  'choptuik-neon-evidence.zip', 'CicortasKehle'),
                         'figures/mass': MASS}.items():
        text = (HERE/(file+'.tex')).read_text()
        for value in values:
            need(value in text, (file, value))
    print('PASS_CONDITIONAL saved records, printed endpoints, phase covers and six supplements')
    print('No solver rerun or certification of the analytical deductions.')


if __name__ == '__main__':
    verify()
