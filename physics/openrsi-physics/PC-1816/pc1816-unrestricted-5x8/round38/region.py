"""Exact tests for proportional spectra, plus a plot of the spectral bounds."""
import argparse
from fractions import Fraction as F
from math import prod

# Each strict cut is a*lambda_1 + b*lambda_3 < c for the ordered spectrum.
CUTS = [(-25,0,-3,'smallest > 3/25'), (10,0,3,'smallest < 3/10'),
        (30,30,23,'middle > 7/30'), (-12,-12,-7,'middle < 5/12'),
        (0,-5,-2,'largest > 2/5'), (0,50,27,'largest < 27/50'),
        (-8,-4,-3,'first gap < 1/4'), (10,20,13,'second gap < 3/10')]
EARLIER = [(-20,0,-1,'smallest > 1/20'),(0,100,59,'largest < 59/100')]
TRIANGLE = [(F(0),F(1,2)),(F(1,3),F(1,3)),(F(0),F(1))]
BASE = (5,6,10)


def spectrum(weights):
    a = sorted(map(F,weights))
    if len(a)!=3 or a[0]<0 or sum(a)<=0:
        raise ValueError("expected three nonnegative weights with positive sum")
    return tuple(x/sum(a) for x in a)


def violations(p):
    return [label for a,b,c,label in CUTS if a*p[0]+b*p[2]>=c]


def round37(p):
    r = F(1,20)
    return all((k-r)**3*prod(p)<=300*x**3<=(k+r)**3*prod(p)
               for k,x in zip(BASE,p))


def polygon(cuts):
    poly = TRIANGLE
    for a,b,c,_ in cuts:
        new = []
        for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
            D,E = c-a*x-b*y, c-a*u-b*v
            if D>=0:
                new.append((x,y))
            if D*E<0:
                r = D/(D-E)
                new.append((x+r*(u-x),y+r*(v-y)))
        poly = new
    return poly


def area(p):
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1])))/2


def check():
    assert_cases = [((1,1,1),True,False),((5,6,10),False,True),
                    ((119,145,240),False,True),((20,30,50),False,False),
                    ((12,13,21),False,False),((25,35,40),True,False),
                    ((13,38,49),True,False),((22,24,54),True,False),
                    ((12,38,50),True,False),((17,29,54),True,False)]
    for values,cut,old in assert_cases:
        p = spectrum(reversed(values))
        if bool(violations(p))!=cut or round37(p)!=old:
            raise ArithmeticError(values)
    poly = polygon(CUTS)
    for x,y in poly:
        p = spectrum([x,1-x-y,y])
        if not violations(p) or any(a*x+b*y>c for a,b,c,_ in CUTS+EARLIER):
            raise ArithmeticError("invalid vertex")
    if (area(poly)/area(TRIANGLE)!=F(511,2500)
            or area(poly)/area(polygon(EARLIER))!=F(1022,2171)):
        raise ArithmeticError("incorrect spectral areas")
    if max(x*x+y*y+(1-x-y)**2 for x,y in poly)!=F(527,1250):
        raise ArithmeticError("incorrect purity bound")
    print("PASS exact spectral examples and", len(poly), "vertices")
    print("Polygon area relative to the ordered simplex",area(poly)/area(TRIANGLE))
    print("Polygon area relative to the two Round 28 bounds",area(poly)/area(polygon(EARLIER)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('weights',nargs='*')
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--svg',action='store_true')
    args=parser.parse_args()
    if args.check:
        check()
        return
    if args.svg:
        from plot import render
        render()
        return
    try:
        p=spectrum(args.weights)
    except (ValueError,ZeroDivisionError):
        parser.error('Supply three nonnegative rational weights of positive sum')
    print('Ordered spectrum', *p)
    failed=violations(p)
    if failed:
        print('Round 38 excludes this spectrum for every eigenbasis.')
        print('The following necessary conditions fail')
        for rule in failed:
            print(' -',rule)
    elif round37(p):
        print('Excluded by Round 37 for every eigenbasis.')
    else:
        print('No conclusion from the Round 38 spectral bounds or the Round 37 region.')


if __name__ == '__main__':
    main()
