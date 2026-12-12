"""Replay the three-slot marginal obstruction with integer chart certificates."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 20 * (1 << 15)
CORNERS = tuple(product(range(2), repeat=3))


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def adjoint(m):
    return [[(a,-b) for a,b in row] for row in zip(*m)]


def multiply(a,b):
    result=[]
    for row in a:
        out=[]
        for col in zip(*b):
            re=im=0
            for (x,y),(u,v) in zip(row,col):
                re+=x*u-y*v
                im+=x*v+y*u
            out.append((re,im))
        result.append(out)
    return result


def unpack(entry):
    choice, coeff = entry
    check(choice in range(4) and len(coeff)==9 and all(type(v) is int for v in coeff), "invalid form")
    a,b,c,x,y,z,t,h,k=coeff
    check(min(a,b,c)>=0 and a*b>=x*x+y*y and a*c>=z*z+t*t and b*c>=h*h+k*k,
          "negative principal compression")
    return choice, [[(a,0),(x,y),(z,t)],[(x,-y),(b,0),(h,k)],[(z,-t),(h,-k),(c,0)]]


def chart(a,b,c,choice,slope):
    # Integer entries of 100*SCALE times the three-column matrix at the certified slope.
    n=100*SCALE
    first=((n,0),(0,0),(slope*SCALE,0))
    second=(((n,0),(100*a,0),(0,0)) if choice<2 else
            ((-100*a,0),(n,0),(0,0)))
    third=(((n,0),(100*b,100*c),(0,0)) if choice%2==0 else
           ((-100*b,100*c),(n,0),(0,0)))
    return list(zip(first,second,third))


def certified(box, form, slope):
    choice,m=form
    vertices=[chart(*(interval[side] for interval,side in zip(box,sides)),choice,slope) for sides in CORNERS]
    left=[multiply(u,m) for u in vertices]
    right=[adjoint(u) for u in vertices]
    for i,j in combinations_with_replacement(range(8),2):
        h=multiply(left[i],right[j])
        # Twice the Hermitian part of U_i M U_j*. This is the vertex-pair control.
        trace=2*sum(h[r][r][0] for r in range(3))
        norm2=sum((h[r][s][0]+h[s][r][0])**2+(h[r][s][1]-h[s][r][1])**2
                  for r in range(3) for s in range(3))
        check(trace<0 and 3000*trace*trace>1001*norm2,"uncertified matrix control")


def outside(box):
    (a,A),(b,B),(c,C)=box
    return max(b,-B,0)**2+c*c>SCALE**2 or a*a>max(abs(b),abs(B))**2+C*C


def verify_chart(path,slope,domain):
    data=json.loads((HERE/path).read_text())
    check(data["slope"]==[slope,100],"endpoint")
    forms=list(map(unpack,data["forms"]))
    tree=iter(data["tree"])
    counts=[0,0]
    def visit(box,depth):
        index=next(tree)
        if index==-2:
            check(outside(box),"incorrect domain pruning")
            counts[1]+=1
        elif index==-1:
            j=depth%3
            lo,hi=box[j]
            check(lo<hi and (lo+hi)%2==0,"subdivision limit")
            mid=(lo+hi)//2
            for sub in [(lo,mid),(mid,hi)]:
                visit(box[:j]+[sub]+box[j+1:],depth+1)
        else:
            check(type(index) is int and 0<=index<len(forms),"invalid certificate id")
            certified(box,forms[index],slope)
            counts[0]+=1
    visit(domain,0)
    check(next(tree,None) is None,"incomplete partition")
    return len(forms),counts


def main():
    domain=[(0,SCALE),(-SCALE,SCALE),(0,SCALE)]
    forms,counts=verify_chart("low_overlap.json",27,domain)
    check(forms==18 and counts==[807,65],"low-overlap certificate size")
    s=Fraction(27,100)
    check(s*s/(1+s*s)==Fraction(729,10729),"overlap endpoint")
    eta=Fraction(3,150000)
    check(24*eta<Fraction(1,2000) and 12*eta*eta<Fraction(1,3),"perturbation margin")
    small_tilt=[(0,9*SCALE//20),domain[1],domain[2]]
    forms_t,counts_t=verify_chart("tilt.json",38,small_tilt)
    check(forms_t==70 and counts_t[0]==1899,"tilt partition")
    check(Fraction(38,100)**2>Fraction(1,7) and 1/(1+Fraction(9,20)**2)==Fraction(400,481),
          "full-angle tilt bound")
    positive_phase=[domain[0],(SCALE//4,SCALE),domain[2]]
    forms_p,counts_p=verify_chart("phase.json",38,positive_phase)
    check(forms_p==7 and counts_p[0]==83,"phase partition")
    print("In each ordered companion chart Re(second slope) < 1/4.")
    print("Every companion squared overlap with the projected other anchor is < 400/481.")
    print("Type 3: p <= 729/10729 excluded on ||G-I/3||op + 2 delta <= 1/150000.")
    print(f"All {counts[0]} certified cells and {counts[1]} empty cells passed.")


if __name__=="__main__":
    main()
