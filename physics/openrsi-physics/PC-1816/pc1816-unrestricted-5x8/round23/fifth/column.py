"""Rational decompositions for every word ending in the fixed fifth outcome w."""
from fractions import Fraction as Q
from itertools import product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def add(z, y):
    return z[0]+y[0], z[1]+y[1]


def mul(z, y):
    return z[0]*y[0]-z[1]*y[1], z[0]*y[1]+z[1]*y[0]


def scale(t, z):
    return t*z[0], t*z[1]


def conj(z):
    return z[0], -z[1]


def dot(x, y):
    values = [mul(conj(a), b) for a, b in zip(x,y)]
    return sum(z[0] for z in values), sum(z[1] for z in values)


def norm(z):
    return z[0]*z[0]+z[1]*z[1]


O, E = (0,0), (1,0)
A, C = Q(17,20), Q(21,20)
SLOPES = (((1,0),(-1,0)), ((0,1),(0,-1)),
          ((Q(2,3),0),(-Q(3,2),0)), ((-Q(2,3),0),(Q(3,2),0)))


def ray(j, choice):
    k = j//2
    result = [O,O,O]
    if choice == 0:
        result[1-k] = E
    else:
        result[k] = E
        result[2] = scale(-1,conj(SLOPES[j][choice-1]))
    return result


def atoms(word):
    if 0 in word:
        return [(word.index(0), 1, [O,O,E])]
    p, q, c, d = [SLOPES[j][i-1] for j,i in enumerate(word)]
    if c[0]+d[0] == 0:
        if abs(c[0]) == Q(2,3):
            return [(2,Q(1,2),[O,c,E]), (3,Q(1,2),[O,d,E])]
        s, k = Q(4,15), Q(7,30)
        h = scale(-s/(2*k),add(p,q))
        return [(0,s,[p,O,E]), (1,s,[q,O,E]), (2,k,[h,c,E]), (3,k,[h,d,E])]

    s, k = Q(7,30), Q(8,15)
    j, slope = (2,c) if abs(c[0]) == Q(2,3) else (3,d)
    eta = mul(conj(p),q)
    h = scale(-s/k,add(p,q))
    y1 = scale(-k*slope[0]/(2*s),add(E,eta))
    y2 = scale(-k*slope[0]/(2*s),add(E,conj(eta)))
    return [(0,s,[p,y1,E]), (1,s,[q,y2,E]), (j,k,[h,slope,E])]


def main():
    for j in range(4):
        vectors = [ray(j,i) for i in range(3)]
        check(all(dot(vectors[i],vectors[k]) == O for i,k in [(0,1),(0,2),(1,2)]),
              "old orthogonal basis")
    residual_dets = []
    for word in product(range(3), repeat=4):
        residual = [[(A if i == 0 else C if i == 1 else 1, 0) if i==j else O
                     for j in range(3)] for i in range(3)]
        for setting, weight, z in atoms(word):
            check(weight > 0 and dot(ray(setting,word[setting]),z) == O, "old atom")
            for i in range(3):
                for j in range(3):
                    residual[i][j] = add(residual[i][j],scale(-weight,mul(z[i],conj(z[j]))))
        check(all(residual[2][i] == residual[i][2] == O for i in range(3)), "fifth support")
        x, y = residual[0][0], residual[1][1]
        det = x[0]*y[0]-norm(residual[0][1])
        check(x[1]==y[1]==0 and min(x[0],y[0],det)>=0, "fifth positive semidefinite")
        residual_dets.append(det)
    check(len(residual_dets)==81 and min(residual_dets)==0, "81 words and boundary cases")
    check(1/(1+A+C) == Q(10,29) > Q(1,3), "single-column probability")
    print("All 81 words with fixed fifth outcome w have rational positive decompositions at p_w=10/29.")


if __name__ == "__main__":
    main()
