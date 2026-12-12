"""Gaussian-integer replay for an independently tilted six-parameter box."""
from importlib.util import spec_from_file_location, module_from_spec
from itertools import product
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location("sandwich23",HERE.parents[1]/"round23/sandwich/verify.py")
sw=module_from_spec(spec)
spec.loader.exec_module(sw)
ref=sw.ref
CENTERS=((4000,6000,-1),(9000,6000,1),(5000,5000,-1),(7500,5000,1))
DEN=10000
ZERO=(0,0)


def cols(label, dr, dt, handedness):
    if label<2:
        return [[(int(i==j),0) for i in range(3)] for j in range(3) if j!=label]
    idx=(label-2)//2
    a=int(idx>=2)
    rr,tt,phase=CENTERS[idx]
    rr+=dr
    tt=phase*(handedness if a else 1)*(tt+dt)
    # Common scale at the four corners of this slot's rectangle.
    h,b=(rr,-DEN) if label%2==0 else (DEN,rr)
    x,y=[ZERO]*3,[ZERO]*3
    x[a]=(DEN**2,0)
    y[1-a]=(DEN*h,-tt*h)
    y[2]=(DEN*b,tt*b)
    return [x,y]


def positive_restrictions(H,j,half_width,handedness):
    keys=list(product(range(2),repeat=2))
    qs={k:cols(j,(2*k[0]-1)*half_width,(2*k[1]-1)*half_width,handedness) for k in keys}
    if j<=1:
        sw.check(sw.compression(H,*qs[0,0]),"anchor restriction")
        return
    controls={}
    for k,l in product(keys,repeat=2):
        ix=tuple(i+j for i,j in zip(k,l))
        gram=[[ref.evaluate(x,H,y) for y in qs[l]] for x in qs[k]]
        if ix in controls:
            gram=[[tuple(map(sum,zip(u,v))) for u,v in zip(row,old)]
                  for row,old in zip(gram,controls[ix])]
        controls[ix]=gram
    sw.check(len(controls)==9,"full bidegree-(2,2) control net")
    for m in controls.values():
        (x,z),(cz,y)=m
        sw.check(x[1]==y[1]==0 and cz==ref.conjugate(z) and
                 x[0]>0 and x[0]*y[0]>ref.norm(z),"strict slot compression")


def verify(name,handedness):
    d=json.loads((HERE/name).read_text())
    half_width=d["half_width"]
    sw.check(type(half_width) is int and half_width==10,"nonempty rational box")
    us,ls=[0]*9,[0]*9
    for row in d["blocks"]:
        u,l=row["U"],row["L"]
        sw.check(ref.positive(u) and ref.positive(l),"positive multipliers")
        w=row["word"]
        sw.check(all(set(w).intersection(b) for b in sw.BASES) and
                 all(type(j) is int and 0<=j<=9 for j in w),"valid partial word")
        h=sw.matrix([a-b for a,b in zip(u,l)])
        for j in w: positive_restrictions(h,j,half_width,handedness)
        us=[a+b for a,b in zip(us,u)]
        ls=[a+b for a,b in zip(ls,l)]
    margin=sw.total_margin(d["X"],d["X_den"],us,ls)
    sw.check(margin>0,"full Hermitian tangent margin")
    print(f"PASS {name}, {len(d['blocks'])} partial words; independent half-width {half_width}/{DEN}; exact margin {margin}.")


if __name__=="__main__":
    verify("certificate.json",1)
    verify("opposite.json",-1)
