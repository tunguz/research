"""Independent conditional enclosures for the Stage 4 exterior."""
from pathlib import Path
import argparse
from hashlib import sha256
import json
from flint import arb as R, ctx
import contact
import spectral
import end
import mass

HERE=Path(__file__).resolve().parent
SPECTRAL=spectral.ROOT/'review/spectral-independent/certificate.json'
PREMISE='ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1'


def enclosure(pair):
    a,b=map(R,pair)
    spectral.check(0<a<b,'positive bracket')
    return a.union(b)


def run():
    raw=SPECTRAL.read_bytes()
    spectral.check(sha256(raw).hexdigest()==PREMISE,'spectral premise')
    prev=json.loads(raw)
    with ctx.workprec(160):
        T= enclosure(prev['T'])
        nu=enclosure(prev['nu'])
        gamma=enclosure(prev['dominant']['gamma'])
        reach=mass.flight(T,nu)
        work=spectral.run(T)
        launch=mass.launch(work)
        cyl=mass.cylinder(T,gamma)
        proof={k:[mass.upper(z) for z in v] if k!='mesh' else v for k,v in work.items()}
    return dict(status='PASS_CONDITIONAL_EXTERIOR',stage2=PREMISE,trial=spectral.SHA,
                assumptions=['RT-trial face discrepancies <2e-14 in Q,q,k,a',
                             'Prescribed initial taper and mass, compact h, regular core',
                             'n>=44, eta error <=2.32e-15, t_n >= .0003322 on positive branch',
                             'Positive edge errors <=(1.7e-7,8.5e-8,1.1e-6) in Q,q,k through i=n-4',
                             '.25 < trial k at edge, .25 < true edge k < .51 before launch',
                             'Both signs satisfy all intersected edge strips until launch or weak cut',
                             'Same positive generator reaches first marginal radius >=.0028 R_n',
                             'Negative weak cut on core has |Q|<=.35',
                             'Continuum transfer, matching, regularity and limiting arguments'],
                contact=contact.run(),spectral=proof,flight=reach,launch=launch,
                cylinder=cyl,end=end.run())


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    record=run()
    dest=HERE/'certificate.json'
    raw=json.dumps(record,indent=2)+'\n'
    if args.write:
        dest.write_text(raw)
    else:
        spectral.check(dest.read_bytes()==raw.encode(),'exterior record changed')
    print(raw,end='')
