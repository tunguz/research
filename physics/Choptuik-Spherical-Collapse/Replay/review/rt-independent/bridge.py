"""Optional one-way comparison with the earlier independent Stage 2–4 receipts."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse,json
from verify import HERE,assemble,require

def run():
    memo={}
    def read(n):
        key=n+'.json'
        data=(HERE.parent/key).read_bytes()
        memo[key]=sha256(data).hexdigest()
        return json.loads(data)
    record=read('rt-independent/certificate')
    require(record==assemble(),'recheck RT receipt')
    trial=read('trial-independent/certificate')
    chart=read('trial-independent/chart')
    phase=read('trial-independent/phase')
    spec=read('spectral-independent/certificate')
    axis=read('retention-independent/axis')
    retain=read('retention-independent/certificate')
    edge=read('escape-independent/boundary/edge')
    esc=read('escape-independent/certificate')
    require(record['reference']==chart['input_sha256']['RT']==axis['rt']==retain['rt']==edge['rt'],
            'joint reference')
    require(record['uniqueness_radius']==trial['rt_radius']=='2^-277' and chart['rt_error_exponent']==277
            and record['strict_joint_error_upper']=='2^-284','correction')
    require(trial['sha256']['phase.json']==memo['trial-independent/phase.json'] and
            trial['sha256']['chart.json']==memo['trial-independent/chart.json'] and
            spec['evidence']['trial/certificate.json']==memo['trial-independent/certificate.json'] and
            retain['sha256']['stage2']==memo['spectral-independent/certificate.json'] and
            retain['sha256']['axis']==memo['retention-independent/axis.json'] and
            esc['files']['boundary/edge.json']==memo['escape-independent/boundary/edge.json'] and
            all(memo[k]==h for k,h in esc['upstream'].items()),'downstream identity')
    tests={}
    for key,a,names in [('trial',phase,'nu T'),('spectral',spec,'nu T gauge'),
                        ('axis',axis,'nu T rho'),('retention',retain,'T'),('boundary',edge,'nu T')]:
        for name in names.split():
            lo,hi=map(F,a[name])
            x,y=map(F,record['geometry'][name])
            require(lo<=x<y<=hi,(key,name))
        tests[key]=names.split()
    return dict(result='PASS_RT_INPUT_CONTAINMENT',scope='Numerical RT premise only',
                contained=tests,records=memo)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    out=HERE/'bridge.json'
    payload=json.dumps(run(),indent=2)+'\n'
    if cli.parse_args().write:out.write_text(payload)
    require(out.read_text()==payload,'interface changed')
    print('PASS_RT_INPUT_CONTAINMENT')
