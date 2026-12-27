"""Exact finite Laurent expressions. Each variable is an independent jet coordinate."""
from fractions import Fraction as Q


def powers(items):
    result={}
    for x,e in items:
        if not isinstance(x,str) or not x or type(e)!=int:
            raise ValueError('invalid variable or exponent')
        result[x]=e+result.get(x,0)
    return tuple((x,e) for x,e in sorted(result.items()) if e)


def scalar(c):
    if type(c) not in (int,Q):
        raise TypeError('use rational inputs')
    return Q(c)


class Jet:
    def __init__(self,entries):
        data={}
        for exponents,c in entries:
            key=powers(exponents)
            data[key]=data.get(key,0)+scalar(c)
        self.terms={k:v for k,v in data.items() if v}

    def __add__(self,other):
        return Jet([*self.terms.items(),*lift(other).terms.items()])

    __radd__=__add__

    def __neg__(self):
        return Jet((k,-v) for k,v in self.terms.items())

    def __sub__(self,b):
        return self+(-lift(b))

    def __rsub__(self,a):
        return lift(a)+(-self)

    def __mul__(self,other):
        right=lift(other)
        return Jet((i+j,a*b) for i,a in self.terms.items() for j,b in right.terms.items())

    __rmul__=__mul__

    def __pow__(self,e):
        if type(e)!=int:
            raise TypeError('integer power required')
        if e<0:
            if len(self.terms)!=1:
                raise ValueError('only invert a nonzero monomial')
            (key,c),=self.terms.items()
            return Jet([([(x,e*k) for x,k in key],c**e)])
        result=lift(1)
        for _ in range(e):
            result=result*self
        return result

    def __truediv__(self,b):
        return self*lift(b)**-1

    def __rtruediv__(self,a):
        return lift(a)*self**-1

    def vary(self,**direction):
        """Apply a derivation, fixing every omitted variable."""
        out=lift(0)
        for key,c in self.terms.items():
            for x,k in key:
                if x in direction:
                    out+=Jet([(key+((x,-1),),k*c)])*direction[x]
        return out

    def at(self,**values):
        """Simultaneous substitution, with all RHSs read in the old coordinates."""
        total=lift(0)
        for key,c in self.terms.items():
            prod=lift(c)
            for x,e in key:
                prod*=lift(values[x] if x in values else var(x))**e
            total+=prod
        return total

    def evaluate(self,**values):
        substituted=self.at(**values)
        if any(k for k in substituted.terms):
            raise ValueError('unassigned variable')
        return substituted.terms.get((),Q(0))


def lift(z):
    return z if isinstance(z,Jet) else Jet([((),z)])


def var(name):
    return Jet([(((name,1),),1)])


def symbols(names):
    return tuple(var(x) for x in names.split())
