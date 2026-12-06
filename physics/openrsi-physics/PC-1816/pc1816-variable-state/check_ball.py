"""Verify a variable-marginal impossibility ball by exact integer arithmetic."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys


def run(kit, certificate, radius_squared, open_ball=False):
    sys.path.insert(0,str(kit/'dual'))
    from check_private_bound import private_mask, all_intersections, good_duals_by_generator, verify
    from check_dual import Geometry
    if not __debug__:
        raise ValueError('Run with Python assertions enabled.')
    if radius_squared<=0:
        raise ValueError('Radius must be positive.')
    g=Geometry(kit/'projective',kit/'projective/control-game.json')
    raw=certificate.read_bytes()
    matrices=json.loads(raw)
    if not matrices:
        raise ValueError('Empty list of matrices')
    margins=[]
    for h in matrices:
        if not isinstance(h,list) or len(h)!=9 or any(type(x) is not int for x in h):
            raise ValueError('Wrong Hermitian encoding')
        trace=sum(h[:3])
        tr2=sum(x*x for x in h[:3])+2*sum(x*x+3*y*y for x,y in zip(h[3::2],h[4::2]))
        centered3=3*tr2-trace*trace
        # r*||H-tr(H)I/3||_F < -tr(H), squared with sign checked separately.
        if trace>=0 or 3*trace*trace*radius_squared.denominator < radius_squared.numerator*centered3 or (not open_ball and 3*trace*trace*radius_squared.denominator == radius_squared.numerator*centered3):
            raise ValueError('Invalid uniform separator margin')
        if centered3:
            margins.append(Fraction(3*trace*trace,centered3))
    masks=[private_mask(m,g.private_words) for m in g.special_masks+g.plane_masks]
    closures=all_intersections(masks,len(g.private_words),9)
    accepts=good_duals_by_generator(g,matrices)
    used=verify(g.private_words,masks,closures,accepts,len(matrices))
    if len(g.private_words)!=72 or len(closures)!=1026802:
        raise ValueError('Inconsistent geometry')
    print(json.dumps(dict(squared_radius_on_3G_minus_I=str(radius_squared),purity_bound=str((3+radius_squared)/9),bound_inclusive=not open_ball,
        smallest_squared_uniform_separator_margin=str(min(margins)),cert_sha256=sha256(raw).hexdigest(),
        closures=len(closures),supplied_matrices=len(matrices),distinct_first_match_matrices=len(used),
        private_words=72,max_private_per_measurement=8,Bob_settings_lower_bound=9,
        fixed_Alice='Cabello five settings',state_scope='every two-qutrit state with Alice marginal in the verified purity range'),indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kit',type=Path,help='the original pc1816-agent-kit directory')
    p.add_argument('certificate',type=Path)
    p.add_argument('radius_squared',type=Fraction,help='bound on squared Frobenius norm of 3G-I, e.g. 6/19')
    p.add_argument('--open',action='store_true',help='verify the open ball')
    a=p.parse_args()
    run(a.kit,a.certificate,a.radius_squared,a.open)
