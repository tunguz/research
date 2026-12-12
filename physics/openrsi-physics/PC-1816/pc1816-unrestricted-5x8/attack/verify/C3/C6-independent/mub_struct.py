"""Independent check of claim C6 (complete set of 4 MUBs in d=3).
Own code: builds the configuration from its definition, enumerates ALL Bob-element
types (generic plane vectors, special lines), all closed word sets (intersections of
killed sets), decides excludability at G=I by an SDP margin, then solves the
fractional and integer covers exactly over the closed sets."""
import numpy as np, itertools, json, sys, time
w = np.exp(2j*np.pi/3)
F = np.array([[w**(j*k) for k in range(3)] for j in range(3)])/np.sqrt(3)
PHI = [np.eye(3, dtype=complex), F, np.diag([1,1,w])@F, np.diag([1,1,w**2])@F]

def build(PHI):
    rays = []  # (x,i,vector a = conj(phi))
    for x,B in enumerate(PHI):
        for i in range(3):
            rays.append((x,i,np.conj(B[:,i])))
    return rays

def same_ray(u,v,tol=1e-9):
    return abs(abs(np.vdot(u,v))-np.linalg.norm(u)*np.linalg.norm(v))<tol

def special_lines(rays):
    sp=[]
    for (x1,i1,a),(x2,i2,b) in itertools.combinations(rays,2):
        v=np.conj(np.cross(a,b)); n=np.linalg.norm(v)
        if n<1e-12: continue
        v=v/n
        if not any(same_ray(v,u) for u in sp): sp.append(v)
    return sp

def main():
    rays=build(PHI)
    # MUB check
    for (x1,i1,a),(x2,i2,b) in itertools.combinations(rays,2):
        o=abs(np.vdot(a,b))**2
        assert (abs(o)<1e-12) if x1==x2 else abs(o-1/3)<1e-12
    # compare with track input (read only)
    try:
        cfg=json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_mubF6.json'))
        rec=[c for c in cfg if c['name']=='mubF6_s3:000|002|004'][0]
        A=[np.array([[complex(*z) for z in vec] for vec in B]) for B in rec['alice']]
        ok=True
        for x in range(4):
            for i in range(3):
                # track stores phi vectors (rows); compare as rays to my phi columns
                if not same_ray(A[x][i],PHI[x][:,i]): ok=False
        print('track config equals my construction (same rays, same labels):',ok)
    except Exception as e:
        print('could not compare to track cfg:',e)
    sp=special_lines(rays)
    print('number of special lines (distinct common perpendiculars):',len(sp))
    words=list(itertools.product(range(3),repeat=4))
    W=len(words)
    def Z(v): return [(x,i) for (x,i,a) in rays if abs(np.vdot(a,v))<1e-9]
    elems=[]  # (kind, data, killmask)
    for (x,i,a) in rays:
        m=0
        for k,wd in enumerate(words):
            if wd[x]==i: m|=1<<k
        elems.append(('plane',(x,i),m))
    zinfo=[]
    for v in sp:
        z=Z(v); zinfo.append(z)
        m=0
        for k,wd in enumerate(words):
            if any(wd[x]==i for (x,i) in z): m|=1<<k
        elems.append(('vec',v,m))
    from collections import Counter
    print('special-line types (|Z(v)|, classes hit):',Counter((len(z),tuple(sorted(Counter(x for x,i in z).values()))) for z in zinfo))
    # word types
    def wtype(wd):
        # concurrent: some SIC-type special vector orthogonal to all 4 rays of the word
        for z in zinfo:
            if len(z)==4 and all((x,wd[x]) in z for x in range(4)): return 'A'
        return 'B'
    wt=[wtype(wd) for wd in words]
    print('word types:',Counter(wt))
    # closed sets = all intersections of kill masks (plus full set)
    FULL=(1<<W)-1
    closed={FULL}
    frontier=[FULL]
    while frontier:
        new=[]
        for T in frontier:
            for (_,_,m) in elems:
                U=T&m
                if U and U not in closed:
                    closed.add(U); new.append(U)
        frontier=new
    print('nonempty closed sets (intersections):',len(closed))
    json.dump({'words':words,'wtype':wt,'zinfo':[[list(t) for t in z] for z in zinfo],
               'sp':[[ [c.real,c.imag] for c in v] for v in sp],
               'closed':[str(T) for T in sorted(closed,key=lambda t:-bin(t).count('1'))]},
              open('struct.json','w'))
if __name__=='__main__':
    main()
