"""Independently check the purity cap and use a word-first search for a nine-private-word setting."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kit',type=Path)
    p.add_argument('certificate',type=Path)
    p.add_argument('purity',type=Fraction)
    args=p.parse_args()
    sys.path.insert(0,str(args.kit/'tools'))
    from transposed_audit import main as replay_word_first
    matrices=json.loads(args.certificate.read_text())
    p0=args.purity
    if not (Fraction(1,3)<p0<=1):
        raise ValueError('Choose a valid cap on the purity')
    for h in matrices:
        a,b,c,*off=h
        if len(off)!=6 or any(type(z) is not int for z in h) or a+b+c>=0:
            raise ValueError('invalid test operator')
        # ||H - Tr(H)I/3||² = sum of squared pairwise diagonal
        # differences divided by three, plus twice the off-diagonal norms.
        norm=(a-b)**2+(a-c)**2+(b-c)**2 + 6*sum(x*x+3*y*y for x,y in zip(off[::2],off[1::2]))
        if (a+b+c)**2 <= norm*(3*p0-1):
            raise ValueError('Not a strict separating bound on this closed purity interval')
    print(f'All {len(matrices)} forms have strictly negative pairing on Tr(G²) ≤ {p0}.', file=sys.stderr, flush=True)
    replay_word_first(args.kit/'projective/control-game.json',args.certificate)

if __name__=='__main__':
    main()
