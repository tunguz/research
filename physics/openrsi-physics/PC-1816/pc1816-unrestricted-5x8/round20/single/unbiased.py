"""Exact chamber for an unbiased axis and an unrestricted complex order-three unitary."""
import json
from pathlib import Path

from verify import SCALE, ROOT3, add, lower, minus, product, quarters, scaled

PAIRS = ((0,1),(0,2),(1,2))
U=(1,-1,0)
V=(1,1,-2)


def times(interval, c):
    return scaled(interval,c) if c>=0 else minus(scaled(interval,-c))


def divide_16(interval):
    return interval[0]//16, -(-interval[1]//16)


def outside(s,t):
    def distance(a):
        return max(a[0],-a[1],0)
    return distance(s)**2+distance(t)**2>SCALE**2


def ray_form(v):
    diagonal=[add(product(x,x),product(y,y)) for x,y in v]
    cross=[]
    for i,j in PAIRS:
        x,y=v[i]
        a,b=v[j]
        cross.append(scaled(add(product(x,a),product(y,b)),2))
        cross.append(scaled(add(product(y,a),minus(product(x,b))),2))
    return diagonal+cross


def fields(s,t):
    h=add(product(s,s),product(t,t))
    den=add((SCALE,SCALE),h)
    pole=add((SCALE,SCALE),minus(h))
    irr_t=product((ROOT3,ROOT3+1),t)
    rows=[]
    for i in range(3):
        row=[]
        for j in range(3):
            re=add(times(den,6*int(i!=j)),times(pole,3*(U[i]*V[j]-V[i]*U[j])))
            im=add(times(s,6*(U[i]*V[j]+V[i]*U[j])),
                   times(irr_t,2*(3*U[i]*U[j]-V[i]*V[j])))
            row.append((divide_16(re),divide_16(im)))
        rows.append(row)
    return (list(map(ray_form,zip(*rows))),
            [ray_form([(x,minus(y)) for x,y in row]) for row in rows])


def witness(h):
    a,d,f,x,y,z,w,j,k=h
    trace=a+d+f
    # adj(H), with imaginary parts of the upper triangle in the original convention.
    adj=(d*f-j*j-k*k,a*f-z*z-w*w,a*d-x*x-y*y,
         z*j+w*k-x*f,w*j-z*k-y*f,
         x*j-y*k-z*d,x*k+y*j-w*d,
         z*x+w*y-a*j,w*x-z*y-a*k)
    norm=max(abs(a)+abs(x)+abs(y)+abs(z)+abs(w),
             abs(d)+abs(x)+abs(y)+abs(j)+abs(k),
             abs(f)+abs(z)+abs(w)+abs(j)+abs(k))
    axis=sum(adj[:3])+2*(adj[3]+adj[5]+adj[7])
    if (axis<=0 or not any(adj[i]>0 and trace>h[i] for i in range(3))
            or 250*trace>=-3*norm):
        raise ValueError("Failed coordinate, axis or trace test")
    return adj


def main():
    data=json.loads(Path(__file__).with_name("unbiased_cells.json").read_text())
    pool=[witness(h) for h in data["forms"]]
    tree=iter(data["tree"])
    certified=0
    pruned=0
    def visit(s,t,depth):
        nonlocal certified,pruned
        if depth>20: raise ValueError("Invalid depth")
        code=next(tree)
        if code==-2:
            if not outside(s,t): raise ValueError("Invalid pruned cell")
            pruned+=1
        elif code==-1:
            for a,b in quarters(s,t): visit(a,b,depth+1)
        elif 0<=code<len(pool):
            if not all(any(lower(pool[code],v)>0 for v in basis) for basis in fields(s,t)):
                raise ValueError(("Invalid certificate",s,t,code))
            certified+=1
        else: raise ValueError("Invalid code")
    visit((0,SCALE),(0,SCALE),0)
    if next(tree,None) is not None: raise ValueError("Surplus cells")
    print(f"Complex order-three orbit with unbiased axis: {len(pool)} forms, "
          f"{certified} certified cells, {pruned} outside. "
          f"Excluded on 3 ||G-I/3||op + 2 delta <= 1/250.")


if __name__=="__main__":
    main()
