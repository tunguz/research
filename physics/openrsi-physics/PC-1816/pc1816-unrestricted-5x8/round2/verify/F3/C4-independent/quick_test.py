import os, sys, time, json
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c4lib as L
specs = L.load_specs()
tw = json.load(open(L.FAM + '/data/wclass.json'))
bad = 0
for nm, (n, spec) in specs.items():
    C = L.Conf(nm, n, spec)
    exps_from_name = nm.split(':')[1].split('|')
    if nm in tw and tw[nm]['m'] != C.m:
        print('m mismatch', nm, C.m, tw[nm]['m']); bad += 1
    if len(exps_from_name) + 1 != C.m:
        print('dedupe changed m', nm, C.m, len(exps_from_name)+1)
    # compare exponent encoding with name
    enc = ['%d%d%d' % e for e in C.exps[1:]]
    if enc != exps_from_name:
        print('name/exponent mismatch', nm, enc)
print('configs built', len(specs), 'bad', bad)
for nm in ['mubF6_s3:000|002|004', 'mubF6_s4:000|001|002|010']:
    n, spec = specs[nm]
    C = L.Conf(nm, n, spec)
    t0 = time.time(); P = L.Primal(C); D = L.Dual(C); print(nm, 'build %.1fs' % (time.time() - t0))
    for lab, M in L.gellmann()[6:]:
        t0 = time.time(); st = P.solve(L.vec_from_herm(M) * L.WT); G, res, miny, ming, tr = P.check()
        tp = time.time() - t0
        t0 = time.time(); st2 = D.solve(M); cert = D.certify(); td = time.time() - t0
        print(lab, st, 'primal Tr(MG)=%.3e res %.1e minY %.1e minG %.3f' % (np.trace(M @ G).real, res, miny, ming), '%.1fs' % tp,
              '| dual', st2, 't=%.3e' % D.t.value, 'cert bound %.3e repair %.1e' % (cert['bound'], cert['repair_total']), '%.1fs' % td)
