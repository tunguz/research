"""Run individual local checks, preserving failure information and separate logs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse,json,shlex,subprocess,sys

ROOT=Path(__file__).resolve().parents[2]
checks={
    'rt': '-S review/rt-reconstruction/verify.py --match',
    'rt_prior': '-S review/rt-independent/verify.py',
    'trial_tests':'-S review/trial-reconstruction/test_trial_reconstruction.py -v',
    'packet_tests':'-S -m unittest discover -s review/trial-reconstruction/packets -v',
    'arb_tests':'-m pytest -q -p no:cacheprovider review/trial-reconstruction/arbcheck',
    'spectral':'review/spectral-reconstruction/verify.py',
    'spectral_tests':'-m pytest -q -p no:cacheprovider review/spectral-reconstruction',
    'gain':'review/gain-reconstruction/verify.py --prior review/spectral-independent/finite.json',
    'gain_tests':'-m pytest -q -p no:cacheprovider review/gain-reconstruction',
    'turn_tests':'review/turn-reconstruction/test_turn.py -v',
    'boundary_tests':'-S review/turn-reconstruction/boundary/test_boundary.py -v',
    'window_tests':'-S review/turn-reconstruction/window/test_bracket.py -v',
    'template_tests':'-S review/turn-reconstruction/templates/test_templates.py -v',
    'records':'-S review/trapping-independent/review_records.py',
    'negative_join':'review/negative-independent/test_join.py -v',
    'negative_kernel':'-S review/negative-independent/test_kernel.py -v',
    'negative_early':'-S review/negative-independent/early_tests.py -v',
    'negative_section':'review/negative-independent/section_tests.py -v',
    'paper_claims':'-S paper/four_stage_review/check_claims.py',
    'release_replay':'-S review/chain-audit/replay.py',
    'raw_inventory':'-S paper/four_stage_review/bundle.py --verify-inputs',
    'periodic':'review/positive-reconstruction/periodic/test_periodic.py -v',
    'cylinder':'-S review/positive-reconstruction/cylinder/test_cylinder.py -v',
}
for name in ['terminal','restart','range','records']:
    checks['trap_'+name]='-S review/trapping-independent/test_'+name+'.py -v'
for sub,items in [
    ('stage3_graph','check_inputs test_controls'),
    ('stage4_transfer','check_bounds check_handoff check_guards test_controls'),
    ('stage4_mass','check_leaves check_contact check_periodic check_mass test_controls'),
    ('stage4_dispersion','check_cuts check_strips test_cuts check_identities'),
    ('global_cauchy','check_bounds test_controls check_identities')]:
    for item in items.split():
        flag='' if item in ('check_identities','check_periodic') else '-S '
        tail={'check_guards':' paper/stage4_transfer/strict-guards.csv.gz',
              'check_leaves':' --clock tmp/stage4-clock'}.get(item,'')
        checks[sub+'_'+item]=flag+'paper/'+sub+'/'+item+'.py'+tail


def commands(work):
    w=shlex.quote(str(work))
    graph=f'--gain {w}/gain --trial {w}/turn/trial --axis {w}/return/output/axis/certificate.json'
    return checks | {
        'rt_run':f'-S review/rt-reconstruction/verify.py --results {w}/rt/results --match',
        'positive_sweep':f'-S review/positive-reconstruction/test_sweep.py --work {w}/positive --turn {w}/turn',
        'positive_proposals':f'-S review/positive-reconstruction/test_proposals.py --work {w}/positive',
        'stage3_interface':f'-S review/return-reconstruction/test_graph.py {graph}',
        'turn_interface':f'-S review/turn-reconstruction/test_interfaces.py --out {w}/turn',
        'endpoints':f'-S review/turn-reconstruction/templates/endpoints.py --out {w}/turn/templates',
        'trial_rays':f'review/trial-reconstruction/rays/test.py --out {w}/turn/trial/rays',
        'notes':f'-S review/whole-reconstruction-audit/notes.py {w}',
        'joins':'-S review/whole-reconstruction-audit/test_joins.py -v',
        'signs':f'-S review/whole-reconstruction-audit/signs.py --out {w}/signs.json',
        'faces':f'-S review/whole-reconstruction-audit/faces.py --work {w} --out {w}/faces.json',
    }


def run(out,jobs,only,work):
    checks=commands(work)
    out=out.resolve()
    out.mkdir(exist_ok=False,parents=True)
    def launch(name):
        args=shlex.split(checks[name])
        log=out/(name+'.log')
        with log.open('wb') as f:
            r=subprocess.run([sys.executable,'-E','-B',*args],cwd=ROOT,
                             stdout=f,stderr=subprocess.STDOUT)
        print(name,r.returncode,flush=True)
        return name,dict(command=checks[name],code=r.returncode,sha256=sha256(log.read_bytes()).hexdigest())
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        data=dict(workers.map(launch,only or checks))
    (out/'checks.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    if any(r['code'] for r in data.values()):
        raise SystemExit('Nonzero exit. Inspect the failing logs.')


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--out',type=Path,required=True)
    a.add_argument('--jobs',type=int,default=3)
    a.add_argument('--work',type=Path,required=True)
    a.add_argument('only',nargs='*')
    run(**vars(a.parse_args()))
