"""Verify the cofactor identities for the type-5 real free-basis exclusion."""
from fractions import Fraction as F
from itertools import permutations, product
from verify import incidence, check


def endpoint(t):
    low, high = -t/2, 1/(2*t)
    return ((low, high/(high-low)), (high, -low/(high-low)))


def averaged_form(x,y,z):
    # x^2 times the mean real part of -adj K in the order (i,j,k).
    return (-x*x, -x*y/2, -x*z/2, (z*z+x*x)/4, -y*z/4, (y*y+x*x)/4)


def cofactor_controls():
    samples = (F(1,5), F(1,2), F(1), F(3,2), F(4))
    for t in samples:
        (low,p), (high,q) = endpoint(t)
        check(-t*t-2*t*low==0 and -1+2*t*high==0, "selected spoke outcomes")
        check(p+q==1 and p*low+q*high==0 and p*low*low+q*high*high==F(1,4), "endpoint moments")
    for x,y,z in ((F(1),F(-2),F(3)), (F(-2),F(0),F(5)), (F(1),F(3),F(0))):
        g,h = y/(2*x), z/(2*x)
        for t,u in product(samples,repeat=2):
            terms = []
            for (a,p),(b,q) in product(endpoint(t),endpoint(u)):
                # The adjugate of [[0,g+ia,h+ib],[g-ia,-1,0],[h-ib,0,-1]].
                re = (-F(1), -g, -h, h*h+b*b, -g*h-a*b, g*g+a*a)
                im = (-a, -b, a*h-g*b)  # upper entries 01,02,12
                check(2*x*(g*y+h*z)==y*y+z*z, "free ray expectation")
                terms.append((p*q,re,im))
            check(tuple(x*x*sum(p*r[i] for p,r,_ in terms) for i in range(6))==averaged_form(x,y,z),
                  "averaged real cofactor")
            check(all(sum(p*r[i] for p,_,r in terms)==0 for i in range(3)), "averaged imaginary cofactor")
            mixed = tuple(terms[0][1][i]-terms[1][1][i]-terms[2][1][i]+terms[3][1][i] for i in range(6))
            da = endpoint(t)[1][0]-endpoint(t)[0][0]
            first = [tuple((v-u)/da for u,v in zip(terms[0][j],terms[2][j])) for j in (1,2)]
            check(first[0][5]==endpoint(t)[0][0]+endpoint(t)[1][0]
                  and first[1]==(-1,0,h), "first difference for the imaginary marginal")
            check(all(mixed[i]==0 for i in (0,1,2,3,5)) and mixed[4]!=0, "mixed cofactor")
    # An exact orthogonal basis with zero coordinates tests the PSD limiting term.
    for basis in [((1,0,0),(0,1,0),(0,0,1)), ((F(3,5),F(4,5),0),(-F(4,5),F(3,5),0),(0,0,1))]:
        for i,j,k in permutations(range(3)):
            rows = [averaged_form(F(r[i]),F(r[j]),F(r[k])) for r in basis]
            check(tuple(map(sum,zip(*rows)))==(-1,0,0,F(1,2),0,F(1,2)), "basis mean")
            for r,row in zip(basis,rows):
                if not r[i]:
                    check(row[:3]==(0,0,0) and row[3]>=0 and row[5]>=0 and row[3]*row[5]==row[4]**2,
                          "vanishing coordinate")
    check(all(sum(s)!=0 for s in product((-1,1), repeat=3)), "no real Hadamard of order three")


if __name__ == "__main__":
    incidence()
    cofactor_controls()
    print("Type 5: endpoint laws, real cofactor average, marginal rigidity and order-three sign obstruction passed.")
