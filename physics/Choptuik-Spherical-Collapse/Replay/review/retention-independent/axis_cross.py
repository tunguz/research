"""Alternative direct spatial Gauss formula for every field-2 integral mode."""
from flint import arb as R, acb as C, arb_mat, ctx
import axis


def quadrature(rows,nu,phi,n=640):
    log2=R(2).log()
    h=log2/nu
    ratio=R(23)/20
    b=(ratio-1/ratio)/4
    d=2*((log2*b).exp()-1)
    a=1+d+(d*(2+d)).sqrt()
    angular=[(k*h*b).exp() for k in range(225)]
    radial=[a**j for j in range(1350)]
    refs=[]
    caps=[]
    for k in range(225):
        z=[rows.get((2,2*k,j),(0,0)) for j in range(1350)]
        coeff=[[w[l]*(1+bool(k))*(1+bool(j)) for j,w in enumerate(z)] for l in (0,1)]
        refs.extend(coeff)
        caps.append(sum((abs(x)+abs(y))*r for x,y,r in zip(*coeff,radial,strict=True))
                    *angular[k]/axis.phase.DEN)
    rule=[R.legendre_p_root(n,k,weight=True) for k in range(n)]
    nodes=[((1+x)/2,w/2) for x,w in rule]
    axis.check(all(0<t<1 and w>0 for t,w in nodes) and
               sum(w for _,w in nodes).contains(1),'Gauss rule')
    def radial_row(t):
        z=1-2*(-log2*t).exp()
        # Doubling recurrence has polynomial sensitivity to ball radii.
        v=[R(1),z]
        for j in range(2,1350):
            v.append(2*v[j//2]*v[(j+1)//2]-v[j%2])
        return v
    table=arb_mat(refs)*arb_mat([radial_row(t) for t,w in nodes]).transpose()
    out=[]
    for k,M in enumerate(caps):
        quadr=sum(C(table[2*k,i],table[2*k+1,i])*C(0,k*(phi-h*t)).exp()*w
                  for i,(t,w) in enumerate(nodes))*h/axis.phase.DEN
        error=4*h*M*ratio**(-2*n)/(1-1/ratio)
        allowed=R(0,(error+h*axis.EPS).upper())
        out.append(quadr+C(allowed,allowed))
    return out


def run():
    with ctx.workprec(320):
        data=axis.phase.read()
        nu,_,phi=axis.phase.run(data)
        primary=axis.decompose(data,nu,phi)['I']
        direct=quadrature(data,nu,phi)
        total=R(0)
        for k,(p,q) in enumerate(zip(primary,direct,strict=True)):
            cost=R(0,5*axis.EPS)
            axis.check(q.overlaps(p+C(cost,cost)),f'inconsistent mode {k}')
            total+=abs(q-p)
        axis.check(total<R('1e-60'),'excess error in integral')
        print('All 225 integral modes overlap. Total discrepancy including widths',total.upper())


if __name__=='__main__':
    run()
