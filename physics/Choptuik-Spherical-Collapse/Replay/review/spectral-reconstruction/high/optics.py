"""Cellwise interval estimates for the complex optical source."""
from flint import arb
from radial import require


def square(a):
    return a*a


def pref(values):
    want = []
    v = arb(0)
    for x in values:
        want.append(v)
        v += x
    return want


def suff(values):
    return pref(reversed(values))[::-1]


def mean(weight, prev, val):
    if prev is None:
        return val, val
    complete = weight*prev+(1-weight)*val
    return complete, prev.union(complete)


def upmean(weight, prev, val):
    """Whole right edge and throughout the closed cell. Upper bounds only."""
    val = val.upper()
    if prev is None:
        return val, val
    edge = (weight*prev+(1-weight)*val).upper()
    return edge, max(prev,edge)


class Mesh:
    def __init__(self, nu, nr, kappas):
        self.nu = nu
        self.nr = nr
        self.log2 = ell = arb(2).log()
        self.shift = ell/nu
        self.qscale = -self.shift/arb(2).sqrt()
        self.alpha = 1/arb(80*81).sqrt()
        self.rho = (arb(3)/2).sqrt()
        self.kappa = kappas
        edges = [arb(0)]+[2-2*(-ell*i/nr).exp() for i in range(1,nr)]+[arb(1)]
        self.rows = [Cell(a,b,ell) for a,b in zip(edges,edges[1:])]
        require(len(self.rows) == len(kappas) == nr, 'mesh size')


class Cell:
    def __init__(self, a,b,ell):
        require(b>a, 'nonpositive cell')
        self.a, self.b = a,b
        self.t = t = a.union(b)
        self.dt = b-a
        self.rt, self.rb = a.sqrt(), b.sqrt()
        self.t2 = (a+b)*(b-a)
        self.sqrt_int = (2*(b*self.rb-a*self.rt)/3)
        self.root_weight = 4*(self.rb-self.rt)
        self.log_weight = (b/a).log() if a>0 else None
        self.u = a/b
        self.u3 = self.u*self.u*self.u
        self.u4 = self.u3*self.u
        self.u25 = self.u*self.u*self.u.sqrt()
        self.twos = 2/(2-t)
        self.ts = ell*(2-t)
        self.ts_jet = [self.ts]
        for j in range(1,5):
            self.ts_jet.append(-ell*self.ts_jet[-1]/j)
        self.W = (t*(1-t)).upper()


def ray(mesh, cell, q, u, E):
    """Recover h and J derivatives directly from 1/h; solve n via composition."""
    ell = mesh.log2
    z = 1 + (cell.twos-1)*q[0]/mesh.nu
    require(z>0 and E>0, 'chart orientation')
    h = 1/z
    dz = ((cell.twos-1)*q[1]+ell*cell.twos*q[0])/mesh.nu
    ddz = (2*(cell.twos-1)*q[2]+ell*cell.twos*(2*q[1]+ell*q[0]))/mesh.nu
    ht = -h*h*dz/cell.ts
    L = mesh.shift*q[0]
    J = z*E
    dJ = E*(dz+L*z)
    ddJ = E*(ddz+2*dz*L+z*(L*L+mesh.shift*q[1]))
    Jx, Jxx = -dJ/cell.ts,(ddJ+ell*dJ)/square(cell.ts)

    # Y = y_s = E(t_s + l t q), divided derivatives through four.
    t = cell.t
    Ejet, Y, v, n = [E], [], [], []
    for k in range(5):
        if k:
            Ejet.append(mesh.shift*sum(Ejet[i]*q[k-1-i] for i in range(k))/k)
        v.append(cell.ts_jet[k]+mesh.shift*(t*q[k]+sum(
                 cell.ts_jet[i-1]*q[k-i]/i for i in range(1,k+1))))
        Y.append(sum(Ejet[i]*v[k-i] for i in range(k+1)))
        if k == 0:
            Y[0] = Y[0].intersection(J*cell.ts)
            require(Y[0]>0, 'nonpositive y_s')
        n.append((mesh.qscale*u[k]-sum(n[i]*Y[k-i] for i in range(k)))/Y[0])

    # Invert the triangular pullback by y(s+z)-y(s) = Az+Bz^2+Cz^3+Dz^4+...
    A,B,C,D = Y[0],Y[1]/2,Y[2]/3,Y[3]/4
    a2 = A*A
    n1 = n[1]/A
    n2 = (n[2]-n1*B)/a2
    n3 = (n[3]-n1*C-2*A*B*n2)/(a2*A)
    n4 = (n[4]-n1*D-(B*B+2*A*C)*n2-3*a2*B*n3)/(a2*a2)
    return J,Jx,Jxx,h,ht,n[0],n1,2*n2,6*n3,24*n4


def background(mesh, q, u):
    # Whole cells beyond s, plus the partial cell at s.
    tail = arb(0)
    chart = []
    for i in reversed(range(mesh.nr)):
        delta = q[i][0]/mesh.nr
        E = (-mesh.shift*(tail+delta.union(arb(0)))).exp()
        tail += delta
        chart.append((E,*ray(mesh,mesh.rows[i],q[i],u[i],E)))
    chart.reverse()
    growth, g, masses = arb(0), [], []
    for c, (E,J,_,_,_,_,n,*_) in zip(mesh.rows,chart):
        delta = c.t2*E*J*n*n
        g.append((growth+delta.union(arb(0))).exp())
        growth += delta
        masses.append(c.dt*g[-1]*J)
    Z = sum(masses)
    require(Z>0 and all(m>0 for m in masses), 'nonpositive background')
    G = [x/Z for x in g]
    weights = []
    for left,right,m in zip(pref(masses),suff(masses),masses):
        a,b = (left+m).upper(),(right+m).upper()
        p = (a/(a+right.lower())).upper()
        q = (b/(b+left.lower())).upper()
        weights.append((p,q,max(p,q)))
    return chart,G,weights


def inputs(mesh, chart, G, weights):
    values = []
    full = high = None
    for c, (E,J,_,_,h,ht,n,*_), kappa in zip(mesh.rows,chart,mesh.kappa):
        full, f = upmean(c.u3,full,h*h)
        high, a = upmean(c.u3,high,ht.abs_upper()*kappa)
        inv = 1/(E*E)
        dF = (inv*(f/3).sqrt()).upper()
        dQ = (inv*(h*kappa+c.b*a/3)).upper()
        values.append((dF,dQ,(4*E*J*n).abs_upper()))
    out = []
    for kind in (0,1):
        d = [v[kind] for v in values]
        charge = [(z*v[2]*(cell.t2/2 if kind else cell.sqrt_int)).upper()
                  for cell,v,z in zip(mesh.rows,values,d)]
        left = pref([h*w[0] for h,w in zip(charge,weights)])
        right = suff([h*w[1] for h,w in zip(charge,weights)])
        D = [(g*(l+r+h*w[2])).upper() for g,l,r,h,w in zip(G,left,right,charge,weights)]
        JD = [(a[1]*y).upper() for a,y in zip(chart,D)]
        partial = [c.dt*f for c,f in zip(mesh.rows,JD)]
        back = suff(partial)
        stateB = stateF1 = stateF2 = None
        bound = []
        for c,(E,J,_,_,_,_,n,*_),di,Di,ji,p,b,g in zip(mesh.rows,chart,d,D,JD,partial,back,G):
            stateB, fwd = upmean(c.u,stateB,ji)
            B = (fwd/E).upper()
            if c.a>0:
                B = min(B, ((b+p)/(c.a*E)).upper())
            ej = E*E*J
            stateF1, v1 = upmean(c.u3 if kind else c.u25,stateF1,
                                 ej*n.abs_upper()*g*di)
            stateF2, v2 = upmean(c.u3,stateF2,ej*n*n*Di)
            E3 = E*E*E
            F1 = (4*v1/(3*E3) if kind else 8*v1/(5*E3)).upper()
            F2 = (2*v2/(3*E3)).upper()
            bound.append((B,F1,F2,di,Di))
        out.append(bound)
    return out


def coefficients(y,J,Jx,Jxx,n,d,dd,third,fourth,G,S,Sy):
    """The first and integrated second signature of the transformed source."""
    a, b = n*n, y*y
    n3, n4 = n*a, a*a
    Gy = 2*y*a*G
    Z = 6*a*G-3*S
    Zy = 12*n*d*G+6*a*Gy-3*Sy
    C = n+2*y*d
    R = -2*n+2*y*d+3*b*dd
    K = -8*a+20*y*n*d+20*b*n4
    Ky = 4*n*d+20*y*(d*d+n*dd)+40*y*n4+80*b*n3*d
    star = 20*(n*d+y*n4)*G-4*Sy
    P = (K*G+12*S).intersection(y*star)
    Py = Ky*G+K*Gy+12*Sy
    U = 4*n3+10*y*a*d+4*b*n4*n
    Uy = 22*a*d+10*y*(2*n*d*d+a*dd)+8*y*n4*n+20*b*n4*d
    l0 = (3*d+y*dd, y*C, y*Z, 2*y*n3)
    l1 = (4*dd+y*third, R, P, U)
    l2 = (5*third+y*fourth, 12*y*dd+4*b*third, Py+4*y*n*G*U-2*star, Uy+2*y*a*U)
    j2 = J*J
    j4 = j2*j2
    loc = (J*Z).abs_upper()
    energy = (5*Jx*Z-j2*Zy)/2-j2*star
    A,B = 2*J*Jx,j2*J
    deriv = [(A*p-B*q).abs_upper() for p,q in zip(l0,l1)]
    D,H = 2*(Jx*Jx+J*Jxx),5*j2*Jx
    twice = [(D*p-H*q+j4*r).abs_upper() for p,q,r in zip(l0,l1,l2)]
    return (C,Z,2*n3),loc,energy,deriv,twice,(j4*R).abs_upper()


def norm(mesh, clock, q, u):
    require(clock>0 and len(q)==len(u)==mesh.nr, 'clock or input length')
    chart, G, weights = background(mesh,q,u)
    full, high = inputs(mesh,chart,G,weights)
    s0 = s1 = s2 = None
    locF = locQ = dirF = dirQ = weight = energy = arb(0)
    floor = min(c[1].lower() for c in chart)
    for i, (c,data,g,f,h) in enumerate(zip(mesh.rows,chart,G,full,high)):
        E,J,Jx,Jxx,hh,_,n,ny,nyy,nyyy,nyyyy = data
        y = c.t*E
        n2, E2 = n*n,E*E
        E3 = E2*E
        Gy = 2*y*n2*g
        s0,T = mean(c.u3,s0,E2*J*n2*g)
        s1,T1 = mean(c.u4,s1,E3*J*(2*n*ny*g+n2*Gy))
        S,Sy = 2*T/(3*E3),T1/(2*E3*E)
        anchor,L,A,first,second,RF = coefficients(
            y,J,Jx,Jxx,n,ny,nyy,nyyy,nyyyy,g,S,Sy)
        locF = max(locF,L)
        locQ = max(locQ,(L*c.W.sqrt()).upper())
        energy = max(energy, (A*c.W).upper())
        B,F1,F2,d,D = f
        a0 = first[0]*B+first[1]*F2+first[3]*D
        if i:
            b0 = first[1]*F1+first[2]*d
            dirF += square(a0)*c.dt+c.root_weight*a0*b0+c.log_weight*square(b0)
        else:
            ratio = (J.upper()/J.lower()).sqrt()
            D0 = 2*ratio/(3*square(J.lower()))
            F0 = 8*ratio*(n*g).abs_upper()*D0/5
            dirF += square(a0*c.rb+first[1]*F0+first[2]*D0)

        B,F1,F2,d,D = h
        r = [B,F1+F2,d,D]
        dirQ += square(sum(a*b for a,b in zip(first,r)))*c.dt

        ng = (n*g).abs_upper()
        Dy = 2*y*n2*D+4*y*ng*d
        s2,T2 = upmean(c.u4,s2,E3*J*((2*n*ny).abs_upper()*D+n2*Dy))
        fy = c.rb*T2/(2*E3*E)
        if i:
            fy += (4*ng*d+3*F1)/(E*c.rt)
        else:
            m = 2*hh.upper()/(5*square(E.lower()))
            small = 8*(E2*J).upper()*ng*m/(7*cube(E.lower()))
            fy += (4*ng*m+3*small)/E
        tail = sum(a*b for a,b in zip(second,r))
        # W times (tail + RF fy/sqrt(t))^2 integrated with (1-t) <= 1-left.
        v = RF*fy
        weight += (1-c.a)*(square(tail)*c.t2/2 + 2*tail*v*c.sqrt_int + square(v)*c.dt)

    def anchored(row, nonlocal_sq, local):
        _,f1,f2,d,D = row
        value = J*J*(anchor[0].abs_upper()*(f1+f2)
                     +anchor[1].abs_upper()*d+anchor[2].abs_upper()*D)
        return (clock*(square(value)+square(nonlocal_sq.sqrt()+local)).sqrt()).upper()

    highH = anchored(high[-1],dirQ,mesh.alpha*locQ)
    fullH = anchored(full[-1],dirF,locF)
    signed = (clock*mesh.alpha*(mesh.alpha*energy+weight.sqrt())).upper()
    return highH,fullH,(mesh.rho*fullH).upper(),signed,clock.lower(),floor


def cube(t):
    return t*t*t
