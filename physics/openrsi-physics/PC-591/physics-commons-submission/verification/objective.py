"""Recompute the PC-591 certificate objective using Python's standard library."""
import argparse
import hashlib
import json
import struct
from fractions import Fraction
from pathlib import Path

COST_SCALE = 10**24
BASELINE_SHA256 = 'c1ea57af6a5406b43590e24a5c5b0c16f53ca9b371e8635b7c3437847ddcdacf'
PILOT_SHA256 = 'deb3f27c09eb50925cadf8d9e130c0c56362d1afbb50e4f257170b4e771b6198'


def rounded_up(q):
    return -((-q.numerator) // q.denominator)


def cube_ceiling(q, digits):
    # Find the smallest requested decimal whose cube dominates the rational.
    scale = 10**digits
    low, high = 0, scale
    while high**3 * q.denominator < q.numerator * scale**3:
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if middle**3 * q.denominator >= q.numerator * scale**3:
            high = middle
        else:
            low = middle
    return f'{high // scale}.{high % scale:0{digits}d}'


def binary64_cube_ceiling(cubed):
    """Find the least positive binary64 number whose exact cube covers cubed."""
    def decode(bits):
        return struct.unpack('>d', bits.to_bytes(8, 'big'))[0]

    low = 0
    high = 0x7fefffffffffffff
    if cubed <= 0 or Fraction(decode(high))**3 < cubed:
        raise ValueError('Expected a positive objective with a finite binary64 ceiling')
    while high - low > 1:
        middle = (low + high) // 2
        if Fraction(decode(middle))**3 >= cubed:
            high = middle
        else:
            low = middle
    return decode(high)


def pi_upper():
    def atan_sum(k, n):
        return sum(Fraction((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
    return 16 * atan_sum(5, 21) - 4 * atan_sum(239, 10)


def measure(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    radii, p = data['radii'], data['mu']
    q = data.get('nu', p)
    z = data.get('covariance_channels', [])
    e, g = data['edges'], data['allocation']
    cs, ms, gs = (data[s] for s in ('coordinate_scale','mass_scale','allocation_scale'))
    vectors = [radii, p, q, e, g, *z]
    if any(type(s) is not int or s <= 0 for s in (cs, ms, gs)):
        raise ValueError('Scales must be positive integers')
    if any(not isinstance(v, list) or not v or any(type(i) is not int for i in v) for v in vectors):
        raise ValueError('Expected nonempty integer arrays')
    if len(e) != len(g) or len(e) < 2 or any(len(v)!=len(radii) for v in [p,q,*z]):
        raise ValueError('Inconsistent array lengths')
    if e[0]<=0 or radii[0]<=0 or any(a>=b for a,b in zip(e,e[1:])) or any(a>=b for a,b in zip(radii,radii[1:])):
        raise ValueError('Radii and edges must be increasing and positive')
    if min(p)<0 or min(g)<0 or sum(p)!=ms or sum(q)!=ms or any(sum(v)!=0 for v in z):
        raise ValueError('Failed a mass, covariance or allocation check')
    positive = tail_sum = 0
    columns = list(zip(*z)) if z else [()] * len(radii)
    for i in range(len(radii)):
        for j, radius in enumerate(radii):
            weight = p[i]*q[j] + q[i]*p[j] - q[i]*q[j] - sum(a*b for a,b in zip(columns[i],columns[j]))
            if weight>0:
                positive += weight
                tail_sum += weight * radius**3
    previous = 0
    energy = Fraction()
    for mass, radius in zip(p, radii):
        energy += Fraction(cs * mass * (2*previous+mass), 2 * ms**2 * radius)
        previous += mass
    origin = Fraction(positive * e[0]**2, 2 * ms**2 * cs**2)
    tail = Fraction(27 * tail_sum, 128 * ms**2 * cs**2 * e[-1])
    cells = [Fraction((gi+gj) * cs * (b-a), 2 * gs * a*b)
             for a,b,gi,gj in zip(e,e[1:],g,g[1:])]
    middle_upper = Fraction(sum(rounded_up(cost * COST_SCALE) for cost in cells), COST_SCALE)
    product = energy**2 * (origin + middle_upper + tail)
    cubed = Fraction(27, 2) * pi_upper() * product
    binary64 = binary64_cube_ceiling(cubed)
    summary = dict(certificate_sha256=hashlib.sha256(raw).hexdigest(), shells=len(p),
                   channels=len(z), intervals=len(cells), energy_approx=float(energy),
                   origin_integral_approx=float(origin), middle_integral_approx=float(middle_upper),
                   tail_integral_approx=float(tail), objective_upward_15=cube_ceiling(cubed, 15),
                   objective_binary64=binary64, objective_binary64_hex=binary64.hex(),
                   exact_energy_squared_times_integral=str(product))
    return product, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, help='Path to the candidate certificate.json')
    parser.add_argument('--han', type=Path, help='Compare with the original Han certificate')
    parser.add_argument('--pilot', type=Path, help='Compare with the local pilot certificate')
    args = parser.parse_args()
    product, candidate = measure(args.certificate)
    audit = {'scope': 'Exact objective arithmetic. The official checker verifies continuum feasibility.',
             'candidate': candidate}
    references = {}
    for name, path, expected_hash in [('han', args.han, BASELINE_SHA256),
                                      ('pilot', args.pilot, PILOT_SHA256)]:
        if path is None:
            continue
        reference, summary = measure(path)
        if summary['certificate_sha256'] != expected_hash:
            parser.error(f'{name} certificate SHA-256 does not match the pinned reference')
        order = 'equal'
        if product < reference:
            order = 'lower'
        elif product > reference:
            order = 'higher'
        references[name] = {'candidate_exact_product_comparison': order, **summary}
    if references:
        audit['references'] = references
    print(json.dumps(audit, indent=2))


if __name__=='__main__':
    main()
