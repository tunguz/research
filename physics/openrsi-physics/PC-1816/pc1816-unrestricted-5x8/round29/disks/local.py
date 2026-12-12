"""Low block-eigenvector angles at the exact (5,6,10)/21 spectrum."""
from fractions import Fraction as F
from verify import check_cell, sqrt_upper


def coordinates(p):
    # The marginal is divided by its w-population.
    w = 1-F(2,5)*p
    return (F(3,5)+F(2,5)*p)/w, F(1,2)/w


def main():
    end = F(33,5000)
    # Endpoints are fractions of the final upper angle parameter.
    cells = ((0,16,16,2), (16,24,48,8), (24,28,64,16), (28,30,64,16),
             (30,31,96,24), (31,32,96,24))
    last = 0
    for i,j,n,g in cells:
        if i!=last or not i<j:
            raise ArithmeticError('angular partition')
        last = j
        lo,hi = end*i/32,end*j/32
        x,y = coordinates(lo)
        X,Y = coordinates(hi)
        if X-x<Y-y:
            raise ArithmeticError('population interval')
        side_inverse = 1/(X-x)
        E = F(2,5)*sqrt_upper(hi*(1-hi))/(1-F(2,5)*hi)
        if not check_cell(x*side_inverse,y*side_inverse,side_inverse,n,g,E):
            raise ArithmeticError(('surviving angular interval',lo,hi))
    if last!=32:
        raise ArithmeticError('missing endpoint')
    print(f'PASS (5,6,10)/21, repeated eigenvalue 5/21, all 0<=p<={end}; {len(cells)} closed intervals')


if __name__=='__main__':
    main()
