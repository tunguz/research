"""Exact exclusions for two different signs on negative rays."""
from axis import (a,x,y,d,z,H,sp,lru_cache,factorial,Fraction,PRESSURE,single,axes,
                  monomials,pivots,nmod_mat,fmpz_mat,fmpz)

VARS = (a,x,y,d,z,H)
WEIGHTS = (1,2,2,3,4,2)


@lru_cache(None)
def mult(sign,k1,k2,k3,j):
    return sum(single(sign,k1,i)*axes(-sign,(k2,k3),j-i) for i in range((k1+1)//2,j+1))


@lru_cache(None)
def power(n):
    if n == 0:
        return sp.Integer(2)
    if n == 1:
        return y
    return sp.expand(y*power(n-1)-z*power(n-2))


def log_term(sign,n):
    terms = []
    for u in range(n//2+1):
        for v in range(n//2-u+1):
            for w in range(min(v,n//2-u-v)+1):
                for h in range((n-2*(u+v+w))//3+1):
                    m = u+v+w+h
                    if not m:
                        continue
                    coeff = mult(sign,v+w+h,u+w+h,u+v+h,n//2)
                    if coeff:
                        fac = sp.Rational(-coeff*factorial(m-1),
                            factorial(u)*factorial(v)*factorial(w)*factorial(h))
                        terms.append(fac*x**u*z**w*power(v-w)/(1+int(v==w))*d**h*a**(n-2*m-h))
    return sp.expand(sum(terms))


def verify_mixed(sign,stop=22,degree=30):
    assert sign in (-1,1)
    # Here x=p23, y=p12+p31, z=p12*p31. Signs on the axes are sign, -sign, -sign.
    L4 = log_term(sign,4)
    assert L4 == -2*x*x+2*y*y-4*z
    E6 = (log_term(sign,6) - L4*22*H/3).expand()
    assert E6.coeff(d,2) == -4*sign
    d2 = E6.subs(d,0)/(4*sign)
    assert sp.expand(E6 + 4*sign*(d**2-d2)) == 0
    pressure = {**PRESSURE, 20:Fraction(5162283633,5),22:16397040750}
    def reduce_d(expr):
        # Remainder after imposing d^2=d2.
        g = sp.Poly(expr,d)
        reduced = sum(v*d**(k%2)*d2**(k//2) for (k,),v in g.terms())
        return sp.Poly(reduced,*VARS).clear_denoms(convert=True)[1].primitive()[1]
    # Use only the multipliers whose products have the target parities.
    def admissible(term):
        ia,ix,iy,id_,iz,ih = term
        return id_<2 and (ia+id_)%2==0 and (iy+(sign<0)*id_)%2==0
    ids = {m:j for j,m in enumerate(m for m in monomials(degree,WEIGHTS) if admissible(m))}
    target = {ids[(0,2,0,0,0,degree//2-2)]:1, ids[(0,0,2,0,0,degree//2-2)]:-1,
              ids[(0,0,0,0,1,degree//2-2)]:2}
    polys = []
    for n in range(8,stop+1,2):
        eq = log_term(sign,n)-L4*pressure[n]*H**(n//2-2)/3
        reduced = [reduce_d(eq), reduce_d(d*eq)]
        for m in monomials(degree-n,WEIGHTS):
            if not admissible(m):
                continue
            term = (*m[:3],0,*m[4:])
            polys.append({ids[tuple(u+v for u,v in zip(term,t))]:int(c)
                          for t,c in reduced[m[3]].terms()})
    prime = 32003
    mat = nmod_mat(len(polys),len(ids),prime)
    for i, p in enumerate(polys):
        for j, c in p.items():
            mat[i,j] = c % prime
    rows = pivots(mat.transpose())
    cols = pivots(mat)
    m = len(cols)
    assert m == len(rows)
    inv = {j:b for b,j in enumerate(cols)}
    A = fmpz_mat(m,m)
    b = fmpz_mat(m,1)
    for k,i in enumerate(rows):
        for j,c in polys[i].items():
            if j in inv:
                A[inv[j], k] = c
    for j,c in target.items():
        if j in inv:
            b[inv[j],0] = c
    sol = A.solve(b)
    den = fmpz(1)
    for k in range(m):
        den = den.lcm(sol[k,0].denominator)
    # Recheck every coordinate, including all those omitted from the solve.
    out = [fmpz(0)]*len(ids)
    nonzero = 0
    for k,i in enumerate(rows):
        v = sol[k,0] * den
        if v.denominator != 1:
            raise ArithmeticError('Uncleared denominator')
        nonzero += int(bool(v))
        for j,c in polys[i].items():
            out[j] += c*v.numerator
    if den <= 0 or any(v != target.get(j,0)*den for j,v in enumerate(out)):
        raise ArithmeticError('Polynomial identity failed')
    return len(polys),len(ids),m,nonzero,den.bit_length()


if __name__ == '__main__':
    for sign in (-1,1):
        print(sign,verify_mixed(sign),flush=True)
