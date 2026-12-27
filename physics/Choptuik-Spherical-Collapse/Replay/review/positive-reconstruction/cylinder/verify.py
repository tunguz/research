"""Check contact, both exterior barriers, projection, mass scales and spacelike end."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

import contact
from dyadic import D, check, segment
import end
import identities
from inequalities import CASES, LAUNCH, calculate

HERE=Path(__file__).resolve().parent


def parameter(file):
    data=file.read_bytes()
    t,r=json.loads(data)['T']
    check(type(t)==type(r)==int and 0<r<t,'trial interval')
    T=segment(F(t-r,1<<320),F(t+r,1<<320))
    return sha256(data).hexdigest(),T


def prove(trial):
    pin,T=parameter(trial)
    cases={}
    for case in CASES:
        raw=calculate(T,case)
        cases[case]={k:{label:value.pair() for label,value in row.items()} for k,row in raw.items()}
    ordered=('Q','harmonic','defect','energy')
    fields=('A','B','N','H','D2','Y','K','M','b','h','H_far','energy_gate','coefficient_gate')
    inputs=dict(launch={key:dict(zip(ordered,vals,strict=True)) for key,vals in LAUNCH.items()},
                edge=dict(k=['.26958','.50332'],q='.340',Q='.202',initial_divided='.0077',
                          joint_strips='see contact.knots and contact.limits, thousandths'),
                c='3000',V='2e17',Q_far='.35',mass_lower_coefficient='.030',
                radius_lower='.004',trial_multiplier='100.15346556405219474910905',
                multiplier_radius='5.5e-14',eta_radius='1.12e-15',departure='.0003322',
                initial_cone_mass='.1522',tail_constant='.035',trace_l2='1/4096')
    sources=['verify.py','end.py','identities.py','contact.py','dyadic.py','inequalities.py']
    return dict(status='PASS_CYLINDER_GIVEN_LAUNCH_AND_TRAPPING',units=D,
                trial_sha256=pin,inputs=inputs,
                parameters={key:dict(zip(fields,v,strict=True)) for key,v in CASES.items()},
                assumptions=['Uniform launch and trapping bounds for the same physical member',
                             'T, multiplier and normalization bounds in the signed return chart',
                             'Regular equations, characteristic continuation and matching',
                             'Fixed-member null-infinity and final mass arguments',
                             'Smooth short past trace and spacelike end gluing for end estimates'],
                identities=identities.prove(),end=end.prove(),contact=contact.solve(),
                source_sha256={k:sha256((HERE/k).read_bytes()).hexdigest() for k in sources},
                **cases)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--trial',type=Path,required=True)
    cli.add_argument('--out',type=Path,required=True)
    args=cli.parse_args()
    check(args.out.resolve()!=HERE,'use a separate build directory')
    result=prove(args.trial)
    args.out.mkdir(exist_ok=True,parents=True)
    (args.out/'certificate.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(result['status'],len(result['identities']),'identities',result['contact']['ordinates'],'ordinates')
    for case in CASES:
        r=result[case]['current']
        print(case,'coefficient below',-(-r['coefficient'][1]//D))
