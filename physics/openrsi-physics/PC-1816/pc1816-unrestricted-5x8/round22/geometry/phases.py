"""Exact word-cone positivity replay on four independent companion phases."""
from itertools import combinations_with_replacement
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(value, why):
    if not value:
        raise ValueError(why)


def hermitian(coefficients):
    require(len(coefficients) == 9 and all(type(x) is int for x in coefficients), "form")
    a,b,c,x,y,z,w,s,t = coefficients
    return [[(a,0),(x,y),(z,w)],[(x,-y),(b,0),(s,t)],[(z,-w),(s,-t),(c,0)]]


def adjugate(h):
    # H^2 - tr(H)H + sigma_2(H)I.
    tr = sum(h[i][i][0] for i in range(3))
    sigma = sum(h[i][i][0]*h[j][j][0] - sum(v*v for v in h[i][j])
                for i,j in ((0,1),(0,2),(1,2)))
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            x,y = h[i][j]
            re,im = -tr*x+(sigma if i==j else 0), -tr*y
            for k in range(3):
                a,b = h[i][k]
                c,d = h[k][j]
                re += a*c-b*d
                im += a*d+b*c
            row.append((re,im))
        out.append(row)
    return out


def determinant(h, adj):
    return sum(a*c-b*d for (a,b),(c,d) in zip(h[0],(row[0] for row in adj)))


def negative_definite(h, adj):
    return h[0][0][0]<0 and adj[2][2][0]>0 and determinant(h,adj)<0


def positive_surd(a,b):
    """Sign of a+b sqrt(3), strictly positive."""
    if b==0:
        return a>0
    if a==0:
        return b>0
    if a>0:
        return b>0 or a*a>3*b*b
    return b>0 and 3*b*b>a*a


def fourier_hit(k, budget, threshold):
    for j in range(3):
        a = sum(k[i][i][0] for i in range(3))
        b = 0
        for i,l in ((0,1),(0,2),(1,2)):
            re,im = k[i][l]
            power = j*(l-i)%3
            a += 2*re if power==0 else -re
            b += 0 if power==0 else (-im if power==1 else im)
        if positive_surd(budget*a-3*threshold,budget*b):
            return True
    return False


def interval_mask(k, axis, bins, budget, threshold):
    # Companion rays are (e_axis +/- q e_2)/sqrt(2), q=(1+it)/(1-it).
    anchor = 1-axis
    constant = budget*(k[axis][axis][0]+k[2][2][0])-2*threshold
    if budget*k[anchor][anchor][0] >= threshold or constant>=0:
        return (1<<bins)-1
    x,y = k[axis][2]
    mask = 0
    for j in range(bins):
        left,right=2*j-bins,2*j+2-bins
        for sign in (-1,1):
            a = constant+sign*2*budget*x
            b = -sign*4*budget*y
            c = constant-sign*2*budget*x
            controls = (a*bins*bins+b*left*bins+c*left*left,
                        a*bins*bins+b*(left+right)*bins//2+c*left*right,
                        a*bins*bins+b*right*bins+c*right*right)
            if min(controls)>=0:
                mask |= 1<<j
                break
    return mask


def verify(data, budget):
    bins = data["bins"]
    require(type(bins) is int and bins==16 and type(budget) is int and budget>0, "chart")
    forms = data["forms"]
    masks = []
    for coefficients in forms:
        h = hermitian(coefficients)
        k = adjugate(h)
        require(determinant(h,k)<0 and not negative_definite(h,k), "wrong inertia")
        norm = max(sum(abs(x)+abs(y) for x,y in row) for row in k)
        # Operator expectation can decrease by at most 2||K||/budget.
        threshold = 2*norm
        if fourier_hit(k,budget,threshold):
            masks.append(tuple(interval_mask(k,axis,bins,budget,threshold) for axis in (1,0)))
        else:
            masks.append((0,0))

    pairs = [1<<a | 1<<b for a,b in combinations_with_replacement(range(bins),2)]
    covered = [0]*len(pairs)
    for cert in data["sums"]:
        total = [0]*9
        first = second = (1<<bins)-1
        require(bool(cert), "empty sum")
        for form_id,weight in cert:
            require(type(form_id) is int and 0<=form_id<len(forms)
                    and type(weight) is int and weight>0,"weight or index")
            total = [v+weight*h for v,h in zip(total,forms[form_id])]
            first &= masks[form_id][0]
            second &= masks[form_id][1]
        h = hermitian(total)
        require(negative_definite(h,adjugate(h)), "sum is not negative definite")
        mates = sum(1<<k for k,p in enumerate(pairs) if second&p==p)
        for i,p in enumerate(pairs):
            if first&p==p:
                covered[i] |= mates
    full = (1<<len(pairs))-1
    if any(b!=full for b in covered):
        raise ValueError(f"{sum(bin(full^b).count('1') for b in covered)} phase cells uncovered")
    return len(forms),len(data["sums"]),len(pairs)**2


def main():
    data=json.loads(gzip.decompress((HERE/"phases.json.gz").read_bytes()))
    counts=verify(data,200)
    print("Equatorial companions and an unbiased fifth basis:",counts,
          "(forms, negative sums, covered cells); all spectra.")


if __name__=="__main__":
    main()
