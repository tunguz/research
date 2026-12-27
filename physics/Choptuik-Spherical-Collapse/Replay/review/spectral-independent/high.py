"""Independent optical NQ, N and numerical-abscissa proof. Run from the CLI."""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import sys
from pathlib import Path
from types import SimpleNamespace as NS

from flint import acb, acb_mat, arb, arb_poly, ctx, fmpz_poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'trial-independent'))
import phase as dyadic  # table parser from the earlier independent trial
sys.path.pop(0)

MM, NN = 88, 166
D = 80
zero = arb(0)
one = arb(1)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def hardy_square(d):
    """Return P and S with ||(I - pi_{<d}) K_{1-t}||^2 = P(t)/S exactly."""
    scale = math.lcm(*range(1, d + 4), 4, 5)**2
    residual = fmpz_poly([scale**2 // 4, -scale**2 // 5])
    for j in range(d):
        a = [scale // 2 if j == 0 else 0]
        for k in range(j + 1):
            v = (-1)**(k+1)*math.comb(j, k)*math.comb(j+k, k)
            a.append(v * (scale // ((k+1)*(k+3))))
        residual -= (2*j+1) * fmpz_poly(a)**2
    return residual, scale**2


def hardy_grid(edges):
    with ctx.workprec(768):
        p, s = hardy_square(D)
        q = arb_poly(p) * (one/s)
        result = []
        for i, (a, b) in enumerate(zip(edges, edges[1:])):
            a,b = a.lower(), b.upper()
            splits = 32 if i < 3 else 4
            half = (b-a)/(2*splits)
            top = zero
            for m in range(splits):
                local = q(arb_poly([a + (2*m+1)*half, half]))
                total = sum(c.abs_upper() for c in local.coeffs())
                require(total.is_finite(), 'Hardy polynomial')
                top = max(top, total.upper())
            result.append(top.sqrt().upper())
        return result


def ray_next(c, m, l, log2, order):
    """Apply (i m l/2 + log(2) (xi-1) d_xi) / order, in Chebyshev T."""
    n = len(c)-1
    d = [acb(0)]*(n+2)
    for i in reversed(range(n)):
        d[i] = d[i+2] + 2*(i+1)*c[i+1]
    d[0] /= 2
    out = [(u*acb(0, m*l/2) - v*log2) for u,v in zip(c,d)]
    for i in range(n):
        out[i+1] += log2*d[i]/2
        out[abs(i-1)] += log2*d[i]/2
    return [x/order for x in out]


def field(mode, rows, nu, log2, width, nrad, nphase, cosine, shifts):
    """Ray-centre Fourier coefficient arrays and uniform first-order remainder."""
    l = log2/nu
    span = range(int(mode == 4), MM+1, 2)
    c = {m: [acb(0)]*(NN+1) for m in span}
    omitted, cone = [0]*5, {m: acb(0) for m in span}
    for (field_id,m,n),(re,im) in rows.items():
        if field_id != mode:
            continue
        mult = (1 + bool(m))*(1 + bool(n))
        if m <= MM and n <= NN:
            c[m][n] = acb(re,im)*mult/dyadic.DEN
            cone[m] += c[m][n]
        else:
            weight = mult*(abs(re)+abs(im))
            # l/2 < 3 and 2 log(2) < 2.
            for j in range(5):
                omitted[j] += weight
                weight *= 3*m + 2*n*n
    require(l < 6 and log2 < 1, 'ray derivative majorant')
    # The RT coefficient norm covers all multiplicities.
    extra = []
    for j in range(5):
        z = 1 if j == 0 else 2**(j-1)*(
            195**j*math.factorial(j) + 50**j*math.factorial(2*j))
        extra.append((arb(omitted[j])/dyadic.DEN + arb(z)/(1 << 277))/math.factorial(j))
    profiles = []
    errors = []
    for j in range(7):
        mass = [sum(z.abs_upper() for z in c[m]) for m in span]
        errors.append([sum(x*(m*arb.pi()/(2*nphase))**p for m,x in zip(span,mass))
                       for p in range(3)])
        if j < 6:
            mat = acb_mat(list(c.values()))*cosine
            profiles.append(acb_mat([[mat[k,i]*shifts[m][i] for i in range(nrad)]
                                     for k,m in enumerate(span)]))
            c = {m: ray_next(c[m],m,l,log2,j+1) for m in span}
    tail = [extra[j] + errors[j][2]/2 + width*(j+1)*errors[j+1][1]
            + width**2*(j+1)*(j+2)*errors[j+2][0]/2 for j in range(5)]
    return NS(span=span, profiles=profiles, tail=tail, cone=cone,
              trace_error=extra[0]+errors[0][2]/2)


def mesh(nrad, nphase):
    rows = dyadic.read()
    nu = arb(rows[0,0,0][0])/dyadic.DEN + arb(0,one/(1 << 277))
    log2 = arb(2).log()
    width = one/(2*nrad)
    edges = [2-(log2*(nrad-i)/nrad).exp() for i in range(nrad+1)]
    edges[0], edges[-1] = zero, one
    kap = hardy_grid(edges)
    cells, cosine, shifts = [], [], []
    for i, (a,b) in enumerate(zip(edges,edges[1:])):
        require(b>a, 'radial order')
        cells.append(NS(a=a,b=b,t=a.union(b),dt=b-a,kap=kap[i],dr=b.sqrt()-a.sqrt(),
                        two_thirds=2*(b*b.sqrt()-a*a.sqrt())/3,
                        square=(b*b-a*a)/2,logratio=(b/a).log() if i else None))
        z = (2*i+1)*width
        xi = 1-(log2*z).exp()
        cosine.append([xi.chebyshev_t(n) for n in range(NN+1)])
        unit = acb(0,log2*(z-1)/(2*nu)).exp()
        shifts.append([unit**m for m in range(MM+1)])
    cp = acb_mat(cosine).transpose()
    sh = list(zip(*shifts))
    fields = [field(mode,rows,nu,log2,width,nrad,nphase,cp,sh) for mode in (2,4)]
    return NS(nrad=nrad,nphase=nphase,cells=cells,fields=fields,nu=nu,log2=log2,width=width)


def boxes(bg, f, indices):
    """All rays in a batch. Keep first-order phase and ray terms signed."""
    angles = [[acb(0,(2*i+1)*m*arb.pi()/(2*bg.nphase)).exp() for m in f.span]
              for i in indices]
    deriv = [[acb(0,m*arb.pi()/(2*bg.nphase))*z for m,z in zip(f.span,zs)]
             for zs in angles]
    center = acb_mat(angles)
    scaled = acb_mat(deriv)
    a = [(center*u).real for u in f.profiles]
    b = [(scaled*u).real for u in f.profiles[:5]]
    trace = acb_mat([[z] for z in f.cone.values()])
    c = (center*trace).real
    d = (scaled*trace).real
    for k in range(len(indices)):
        line = []
        for i in range(bg.nrad):
            line.append([a[j][k,i]+arb(0,(b[j][k,i].abs_upper() + f.tail[j]
                            + (j+1)*bg.width*a[j+1][k,i].abs_upper()).upper())
                         for j in range(5)])
        yield line, c[k,0]+arb(0,(d[k,0].abs_upper()+f.trace_error).upper())


def divide(a,b):
    result = []
    for j in range(len(a)):
        result.append((a[j]-sum(b[k+1]*result[-1-k] for k in range(j)))/b[0])
    return result


def derivative(a):
    return [j*a[j] for j in range(1,len(a))]


def chart(z, q, phi, E, nu, log2):
    """Normalized s derivatives, followed by physical y derivatives."""
    l = log2 / nu
    t = z.t
    e = [E]
    for j in range(1,6):
        e.append(l * sum(q[k]*e[j-1-k] for k in range(j))/j)
    ts = (2-t)*log2
    tj = [t]+[ts*(-log2)**k/math.factorial(k+1) for k in range(5)]
    yj = [sum(tj[k]*e[j-k] for k in range(j+1)) for j in range(6)]
    ys = derivative(yj)
    jacs = divide(ys,derivative(tj))
    J = jacs[0]
    require(J>0 and ys[0]>0 and E>0,'positive RT chart')
    Jx = -jacs[1]/ts
    Jxx = (2*jacs[2]+log2*jacs[1])/ts**2
    h = divide(e[:2],jacs)
    ht = h[1]/ts
    jet = divide([-l*a/arb(2).sqrt() for a in phi],ys)
    data = []
    for j in range(5):
        data.append(jet[0])
        jet = divide(derivative(jet),ys)
    y = t*E
    w,wy,wyy,wyyy = [(2+i)*data[i]+y*data[i+1] for i in range(4)]
    return NS(**vars(z), E=E, y=y, J=J, Jx=Jx,Jxx=Jxx, h=h[0],ht=ht,
              n=data[0], ny=data[1], w=w,wy=wy,wyy=wyy,wyyy=wyyy)


def primitive(zs, values):
    """Sum definite integrals on previous cells plus any current-cell portion."""
    result, total = [], zero
    for v in values:
        result.append(total + zero.union(v))
        total += v
    require(len(result)==len(zs), 'primitive length')
    return result


def means(zs, values, p):
    """Cover p/t^p int_0^t u^(p-1) values(u) du on each cell."""
    edge = None
    output = []
    for z,v in zip(zs,values,strict=True):
        if edge is None:
            edge = v
            output.append(v)
        else:
            prev = edge
            carry = (z.a/z.b)**p
            edge = carry*edge + (1-carry)*v
            output.append(prev.union(edge))
    return output


def probability(zs):
    """Cell brackets for the CDF of Jg. Ratios avoid normalizing twice."""
    mass = [z.J*z.dt*z.g for z in zs]
    norm = sum(mass)
    require(norm>0 and all(v>0 for v in mass), 'positive normalization')
    norm = norm.intersection(one.union(max(one,norm.upper())))
    l,r = zero, sum(v.abs_upper() for v in mass)
    for z,v in zip(zs,mass):
        z.G = z.g/norm
        z.pr = (one-l/(l+r)).upper()
        l += v.lower()
        r -= v.abs_upper()
    l,r = sum(v.abs_upper() for v in mass),zero
    for z,v in zip(reversed(zs),reversed(mass)):
        z.pl = (one-r/(l+r)).upper()
        r += v.lower()
        l -= v.abs_upper()


def derivative_rows(z):
    """k_x against (B,F,d,D) and f, and integrated-by-parts high energy row."""
    y,j,jx,jxx,n,ny,w,wy,G,S,Sy = z.y,z.J,z.Jx,z.Jxx,z.n,z.ny,z.w,z.wy,z.G,z.S,z.Sy
    C = 2*w - 3*n
    Z = 6*n*n*G - 3*S
    R = 3*y*(wy-ny) - 2*C
    P = (20*n*w-48*n**2+20*y**2*n**4)*G+12*S
    U = n**2*(10*w-16*n+4*y**2*n**3)
    Gy = 2*y*n**2*G
    Zy = 12*n*ny*G+6*n**2*Gy-3*Sy
    Py = (20*ny*w+20*n*wy-96*n*ny+40*y*n**4+80*y**2*n**3*ny)*G + (P-12*S)*(2*y*n**2)+12*Sy
    Uy = 2*n*ny*(10*w-16*n+4*y**2*n**3) + n**2*(10*wy-16*ny+8*y*n**3+12*y**2*n**2*ny)
    p = 20*n*ny*G+20*y*n**4*G-4*Sy
    a = (wy,y*C,y*Z,2*y*n**3)
    b = (z.wyy,R,P,U)
    c = (z.wyyy,4*y*z.wyy-4*wy+12*ny,Py+4*y*n*G*U-2*p,Uy+2*y*n*n*U)
    row = tuple(2*j*jx*u-j**3*v for u,v in zip(a,b))
    z.A = tuple(v.abs_upper() for v in row)
    z.local = (j*Z).abs_upper()
    z.anchor = tuple((j**2*u).abs_upper() for u in (C,Z,2*n**3))
    second = tuple(2*(jx**2+j*jxx)*u-5*j**2*jx*v+j**4*w0 for u,v,w0 in zip(a,b,c))
    z.energy = tuple(v.abs_upper() for v in second)
    z.Rfac = (j**4*R).abs_upper()
    potential = (5*jx*Z-j**2*Zy)/2-j**2*p
    z.local_energy = potential*z.t*(1-z.t)
    return row, -j*Z, second, j**4*R, potential


def setup(bg, q2, q4):
    terms = [q[0]*(bg.log2/bg.nu)/bg.nrad for q in reversed(q2)]
    E = [(-a).exp() for a in reversed(primitive(bg.cells,terms))]
    zs = [chart(*items,bg.nu,bg.log2) for items in zip(bg.cells,q2,q4,E,strict=True)]
    logs = primitive(zs,[2*z.square*z.E*z.J*z.n**2 for z in zs])
    for z,value in zip(zs,logs):
        z.g = value.exp()
    probability(zs)
    s = means(zs,[z.E**2*z.J*z.n**2*z.G for z in zs],3)
    sy = means(zs,[z.E**3*z.J*2*z.n*z.G*(z.ny+z.y*z.n**3) for z in zs],4)
    for z,m,v in zip(zs,s,sy):
        z.S = 2*m/(3*z.E**3)
        z.Sy = v/(2*z.E**4)
        derivative_rows(z)
    return zs


def envelope(zs, high):
    """For high input d is pointwise, otherwise d bounds sqrt(t) times its value."""
    if high:
        tail = means(zs,[z.kap*z.ht.abs_upper() for z in zs],3)
        d = [((z.h*z.kap+z.b*r/3)/z.E**2).abs_upper() for z,r in zip(zs,tail)]
    else:
        ms = means(zs,[z.h**2 for z in zs],3)
        d = [((m/3).sqrt()/z.E**2).abs_upper() for z,m in zip(zs,ms)]
    terms = [(4*(z.square if high else z.two_thirds)*z.E*z.J*z.n*x).abs_upper()
             for z,x in zip(zs,d)]
    right = sum(x*z.pr for z,x in zip(zs,terms))
    left = zero
    for z,x in zip(zs,terms):
        right -= x*z.pr
        z.D = (z.G*(left+right+max(z.pl,z.pr)*x)).abs_upper()
        left += x*z.pl
    # B: both antiderivatives have a known endpoint.
    forward = means(zs,[z.J*z.D for z in zs],1)
    suffix = zero
    for z,u in zip(reversed(zs),reversed(forward)):
        suffix += z.J*z.D*z.dt
        z.B = (u/z.E).abs_upper()
        if z.a>0:
            z.B = min(z.B,(suffix/(z.a*z.E)).abs_upper())
    p = arb(5)/2 if not high else arb(3)
    lead = means(zs,[(z.E**2*z.J*z.n*z.G*x).abs_upper() for z,x in zip(zs,d)],p)
    rest = means(zs,[(z.E**2*z.J*z.n**2*z.D).abs_upper() for z in zs],3)
    for z,x,q,r in zip(zs,d,lead,rest):
        z.d = x
        z.F1 = (4*q/(p*z.E**3)).abs_upper()
        z.F2 = (2*r/(3*z.E**3)).abs_upper()


def axis(z):
    # L2(dt) norms on first cell. Only F1 and d are singular.
    factor = (z.J.upper()/z.J.lower()).sqrt()
    d = (2*factor/3)/(z.J.lower()**2)
    return d,(8*factor/5)*(z.n*z.G).abs_upper()*d


def total(zs, high):
    envelope(zs,high)
    z = zs[-1]
    anchor = z.anchor[0]*(z.F1+z.F2)+z.anchor[1]*z.d+z.anchor[2]*z.D
    square = zero
    for i,z in enumerate(zs):
        a,b,c,e = z.A
        base = a*z.B + b*z.F2 + e*z.D
        other = b*z.F1 + c*z.d
        if high:
            square += z.dt*(base+other)**2
        elif i:
            square += z.dt*base**2 + 4*z.dr*base*other + z.logratio*other**2
        else:
            d,f1 = axis(z)
            square += (base*z.dt.sqrt()+b*f1+c*d)**2
    local = max(z.local for z in zs)
    if high:
        # The weighted embedding also controls the local term.
        alpha = (arb(D)*(D+1)).rsqrt()
        local = alpha*max((z.local*(z.b*(1-z.a)).sqrt()).upper() for z in zs)
    return (anchor**2+(square.sqrt()+local)**2).sqrt().upper()


def log_upper(zs):
    """After envelope(..., True)."""
    terms = []
    for z in zs:
        Dy = (2*z.y*z.n**2*z.D).abs_upper() + (4*z.y*z.n*z.G*z.d).abs_upper()
        v = (2*z.n*z.ny*z.D).abs_upper() + (z.n**2*Dy).abs_upper()
        terms.append((z.E**3*z.J*v).abs_upper())
    Fy2 = means(zs,terms,4)
    square = zero
    for i,(z,val) in enumerate(zip(zs,Fy2)):
        if i:
            fy = (4*(z.n*z.G).abs_upper()*z.d+3*z.F1)/(z.E*z.a.sqrt())
        else:
            slope = 2*z.h.abs_upper()/(5*z.E.lower()**2)
            top = (z.n*z.G).abs_upper()*slope
            fy = (4*top+24*top*(z.E**2*z.J).abs_upper()/(7*z.E.lower()**3))/z.E
        Fy = fy.abs_upper() + (z.b.sqrt()*val/(2*z.E**4)).abs_upper()
        values = (z.B,z.F1+z.F2,z.d,z.D)
        coeff = sum(x*v for x,v in zip(z.energy,values))
        square += z.dt*(1-z.a)*(z.b.sqrt()*coeff+z.Rfac*Fy)**2
    alpha = (arb(D)*(D+1)).rsqrt()
    local = max(zero,max(z.local_energy.upper() for z in zs))
    return (alpha**2*local+alpha*square.sqrt()).upper()


def solve(bg,indices):
    it = (boxes(bg,f,indices) for f in bg.fields)
    for i,(q,c),(phi,_) in zip(indices,*it,strict=True):
        speed = bg.nu-c
        require(speed>0,'positive optical clock')
        zs = setup(bg,q,phi)
        L = total(zs,False)
        H = total(zs,True)
        K = log_upper(zs)
        values = [(speed*v).abs_upper() for v in (L,H,K)]
        require(all(x.is_finite() for x in values),'nonfinite optical norm')
        yield i,*values,speed.lower(),min(z.J.lower() for z in zs)


def outint(value, upward):
    """Round a bound outward to a nanounit."""
    require(value.is_finite(), 'finite conversion')
    v = value*10**9
    return int((v.upper().ceil() if upward else v.lower().floor()).unique_fmpz())


def chunk(indices):
    return [(i, *(outint(v,j<3) for j,v in enumerate(values)))
            for i,*values in solve(_background, indices)]


def merge(rows,nrad,nphase,bits):
    require(nphase>0 and nphase%1024==0 and nrad>0,'mesh')
    rows = sorted(rows)
    require([r[0] for r in rows]==list(range(nphase)),'phase cover')
    require(all(len(r)==6 and all(type(v)==int and v>0 for v in r[1:]) for r in rows),'bounds')
    l,h,k,c,j = [func(r[i] for r in rows) for i,func in enumerate((max,max,max,min,min),1)]
    size = nphase//1024
    nq = [(max(r[2] for r in rows[i:i+size])+999)//1000 for i in range(0,nphase,size)]
    def dec(v):
        return f'{v//10**9}.{v%10**9:09d}'
    full = outint((arb(3)/2).sqrt()*l/10**9, True)
    require(h<119365000 and l<180956000000 and full<222000000000 and k<19180000
            and c>247000000 and j>350000000 and max(nq[512:])<95000,'required bounds')
    return dict(rt=dyadic.RAW_SHA256,phase_cells=nphase,radial_cells=nrad,precision=bits,
                degree=D,retained=[MM,NN],NQ=dec(h),N_L2_H=dec(l),N_H_H=dec(full),log=dec(k),
                speed_lower=dec(c),J_lower=dec(j),
                maxima=[next(r[0] for r in rows if r[i]==v) for i,v in enumerate((l,h,k),1)],
                NQ_micro=nq)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--bits',type=int,default=144)
    parser.add_argument('--radial',type=int,default=1024)
    parser.add_argument('--phases',type=int,default=2048)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    a = parser.parse_args()
    require(a.radial>0 and a.phases>0 and a.phases%1024==0 and a.workers>=1 and a.bits>=96,'options')
    ctx.prec=a.bits
    ctx.threads=1
    global _background
    _background = mesh(a.radial,a.phases)
    indices = [list(range(i,min(i+16,a.phases))) for i in range(0,a.phases,16)]
    if a.workers>1:
        with mp.get_context('fork').Pool(a.workers) as pool:
            batches = pool.map(chunk,indices,chunksize=1)
    else:
        batches = list(map(chunk,indices))
    out = merge([row for batch in batches for row in batch],a.radial,a.phases,a.bits)
    file = HERE / 'high.json'
    if a.check:
        require(json.loads(file.read_text())==out,'high.json differs')
    if a.write:
        file.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='NQ_micro'},indent=2))


if __name__=='__main__':
    main()
