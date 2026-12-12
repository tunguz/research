"""Replay the integer fifth-ray/axis cover for closed intervals in beta."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile

from bounds import SCALE, make_table


HERE = Path(__file__).resolve().parent
# Coordinates in hundredths, converted towards zero to the fixed integer scale.
DUALS = ((28,0,-51), (48,0,-52), (12,0,-52), (32,20,-60), (32,-20,-60),
         (34,0,-72), (20,35,-69), (20,-35,-69), (25,0,-35))


def normals():
    values = json.loads((HERE.parent/'axes'/'normals.json').read_text())
    if not values or any(len(n) != 3 or any(type(i) is not int for i in n)
                         or n[2] < 0 or not any(n) for n in values):
        raise ValueError('invalid directions for the summed test')
    return values


def summed_witnesses(directions, support):
    selected = []
    for direction in directions:
        x,y,z = (128*v for v in direction)
        # The axial endpoint t=|n| has zero determinant.
        upper = z - int(x == 0 and y == 0)
        if upper < 0 or support(x,y,z,upper)[0] != 1:
            continue
        lower = -1
        while upper-lower > 1:
            mid = (lower+upper)//2
            if support(x,y,z,mid)[0] == 1:
                upper = mid
            else:
                lower = mid
        # Bisection only chooses a witness. Its final value must itself pass.
        if support(x,y,z,upper)[0] != 1:
            raise ArithmeticError('invalid summed witness')
        selected.append((x,y,z,upper))
    return selected


def input_table(stream, L, H, K, units, fifth_side, max_depth, directions):
    support = make_table(L,H)

    def emit(*values):
        stream.write(' '.join(map(str,values))+'\n')

    emit(K,units,fifth_side,max_depth,L,H)
    summed = summed_witnesses(directions,support)
    emit(len(summed))
    for witness in summed:
        emit(*witness)
    emit(len(DUALS))
    for dual in DUALS:
        emit(*(v*SCALE//100 if v>=0 else -((-v)*SCALE//100) for v in dual))
    for x in range(-K,K+1):
        for y in range(-K,K+1):
            for z in range(K+1):
                if max(abs(x),abs(y),z) == K:
                    for t in range(z*units+1):
                        emit(*support(units*x,units*y,units*z,t))


def run(binary, directions, L, H, K, units, fifth_side, max_depth):
    with TemporaryFile(mode='w+t',encoding='ascii') as stream:
        input_table(stream,L,H,K,units,fifth_side,max_depth,directions)
        stream.seek(0)
        subprocess.run([str(binary)],stdin=stream,check=True)
    print(f'PASS closed tilt interval [{L}/10000, {H}/10000]',flush=True)


CUTS = (1270,1280,1390,1510,1640,1750)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('grid',nargs='*',type=int,
                        help='optional L H radius threshold_units fifth_side max_depth; beta endpoints in units of 1/10000')
    args = parser.parse_args()
    if args.grid and len(args.grid)!=6:
        parser.error('give all six grid parameters for a custom interval')
    bands = [args.grid] if args.grid else [(L,H,4,32,8,10) for L,H in zip(CUTS,CUTS[1:])]
    directions = normals()
    with TemporaryDirectory(prefix='pc1816-round30-') as tmp:
        binary = Path(tmp)/'cover'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'cover.cpp'),'-o',str(binary)],check=True)
        for band in bands:
            run(binary,directions,*band)


if __name__ == '__main__':
    main()
