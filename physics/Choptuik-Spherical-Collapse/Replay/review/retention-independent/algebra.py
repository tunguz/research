"""Exact first-return and gauge identities for the physical retention graph.

Only the reduced radial equations and the definitions in algebra.md are input.
Every check reduces to a polynomial numerator in formal jets. There are no
numeric substitutions or archived coefficients in this calculation.
"""
from pathlib import Path
import argparse
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
symbols = sp.symbols
half = sp.Rational(1, 2)


def deriv(expr, jets):
    """Formal directional derivative. Unlisted symbols are constants."""
    return sum(sp.diff(expr, x) * dx for x, dx in jets.items())


class Checks:
    def __init__(self):
        self.names = []

    def __call__(self, key, left, right=0):
        if key in self.names:
            raise ValueError(f'duplicate check {key}')
        left, right = map(sp.sympify, (left, right))
        if (left.atoms(sp.Float) or right.atoms(sp.Float)
                or not left.is_rational_function() or not right.is_rational_function()):
            raise TypeError(f'expected exact rational functions in {key}')
        num, den = sp.fraction(sp.cancel(left-right))
        if den == 0 or sp.expand(num) != 0:
            raise ArithmeticError(f'nonzero residual {key}: {num} / {den}')
        self.names.append(key)


def reaction(y, n, G, by):
    return 2*y*n**3*G - 3*by*n


def radial():
    check = Checks()
    y, b, G, n, w, wy, wyy = symbols('y b G n w w_y w_yy')
    by = (G-b)/y
    S = by/y
    jets = {y: 1, b: by, G: 2*y*n**2*G, n: (w-2*n)/y, w: wy, wy: wyy}
    dy = lambda expr: deriv(expr, jets)
    check('primitive_n', dy(y*y*n), y*w)
    check('primitive_G', dy(y*b), G)
    check('primitive_S', dy(y**3*S), 2*y*y*n*n*G)
    byy = 2*n*n*G-2*S
    check('b_second', dy(by), byy)
    R = reaction(y,n,G,by)
    hs = (b-y)*w+(G-b)*n
    ws = (b-y)*wy+(2*by-1)*w+R
    check('wave_equation', dy(hs), ws)
    Z = 6*n*n*G-3*S
    Ry = Z*(w-2*n)+2*n**3*G+4*y*y*n**5*G-3*byy*n
    check('reaction_radial', dy(R), Ry)
    check('slope_equation', dy(ws)+(y-b)*wyy, (3*by-2)*wy+2*byy*w+Ry)
    # Axis y=0 uses S and b_yy as bounded fields before substituting y=0.
    s, b2 = symbols('s b2')
    reg = (b-y)*wy+(2*y*s-1)*w+reaction(y,n,G,y*s)
    reg2 = ((b-y)*wyy+(3*y*s-2)*wy+2*b2*w+(6*n*n*G-3*s)*(w-2*n)
            +2*n**3*G+4*y*y*n**5*G-3*b2*n)
    check('axis_speed', reg.subs(y,0), b*wy-w)
    check('turn_slope', reg2.subs({y:0,w:0,n:0}), b*wyy-2*wy)
    return check.names


def segment():
    check = Checks()
    y, b, G, n, A, B, q, u, avg, dw = symbols('y b G n A B q u avg dw')
    F = y*b
    by = (G-b)/y
    S = by/y
    L, M = n*F, n*(1-F)
    jets = {y:1, b:by, G:2*y*n*n*G, A:L*q, B:-M*q,
            u:dw, avg:(u-avg)/y}
    dy = lambda expr: deriv(expr,jets)
    check('primitive_variation', dy(y*(u-avg)), y*dw)
    check('log_lapse_derivative', dy(4*(A-B)), 4*n*q)
    # H' recovers the normalised lapse variation, H(0)=H(1)=0.
    H = 4*((F-1)*A-F*B)
    dG = 4*G*(A-B)
    db = H/y
    dby = 4*((by+1/y**2)*A-by*B)
    check('inner_endpoint', H.subs({A:0,y:0}))
    check('outer_endpoint', H.subs({B:0,y:1,b:1}))
    check('lapse_normalisation', dy(H), dG)
    check('lapse_variation', dy(dG), 2*y*n*n*dG+4*n*G*q)
    check('velocity_variation', dy(db), dby)
    check('velocity_quotient', (dG-db)/y, dby)
    theta = {G:dG, b:db, n:q/y}
    w0, p0 = symbols('w0 p0')
    a = 4*(n*G-(w0-n)*(1-F)/y)
    d = -4*(n*G+(w0-n)*b)
    check('primitive_forcing', deriv((G-b)*n,theta)+w0*db, by*q+a*A+d*B)
    Z, C = 6*n*n*G-3*S, 2*w0-3*n
    source = deriv(reaction(y,n,G,by),theta)+2*w0*dby+p0*db
    check('wave_forcing', source, p0*db+C*dby+2*y*n**3*dG+Z*q)
    A1 = -(1-F)*p0 + C*(y*by+1/y)+2*y**2*n**3*G
    B1 = -b*p0-C*by-2*y*n**3*G
    check('wave_AB', source, 4*(A1*A/y+B1*B)+Z*q)
    check('reaction_derivative_cost', deriv(2*n**2*G-2*S,theta),
          2*(2*n*G*q/y+n*n*dG-dby/y))
    # Variation of R_y in regular coordinates. Here dn and dS are independent.
    s, dn, ds, w, varG = symbols('s dn ds w varG')
    h2 = 2*n*n*G-2*s
    z = 6*n*n*G-3*s
    ry = z*(w-2*n)+2*n**3*G+4*y*y*n**5*G-3*h2*n
    cost = 2*n*dn*G+n*n*varG
    check('slope_product_rule', deriv(ry,{n:dn,s:ds,G:varG,w:dw}),
          (6*cost-3*ds)*(w-2*n)+z*(dw-2*dn)
          +6*n*n*dn*G+2*n**3*varG+20*y*y*n**4*dn*G+4*y*y*n**5*varG
          -6*(cost-ds)*n-3*h2*dn)
    check('variation_mismatch', (w0+dw)-2*(n+dn)-(w0-2*n), dw-2*dn)
    return check.names


def transport():
    """Endpoint differences along the true perturbed characteristic."""
    check = Checks()
    b, p, r, w, v, h, n = symbols('b p r w v h n')
    db, dp, dr, dw, dv, dh, dn = symbols('db dp dr dw dv dh dn')
    y, G, dG, E, dE = symbols('y G dG E dE')
    # p=b_y, r=b_yy, v=w_y, h=w_yy, E=R_y.
    common = y-b-db
    old_hs = (b-y)*w+(G-b)*n
    new_hs = (b+db-y)*(w+dw)+(G+dG-b-db)*(n+dn)
    check('primitive_endpoint', new_hs-old_hs+common*dw,
          (G+dG-b-db)*(n+dn)-(G-b)*n+db*w)
    R, R1 = reaction(y,n,G,p), reaction(y,n+dn,G+dG,p+dp)
    old_ws = (b-y)*v + (2*p-1)*w + R
    new_ws = (b+db-y)*(v+dv)+(2*(p+dp)-1)*(w+dw)+R1
    check('wave_endpoint',new_ws-old_ws+common*dv,
          (2*(p+dp)-1)*dw+db*v+2*dp*w+R1-R)
    old_vs = (b-y)*h+(3*p-2)*v+2*r*w+E
    new_vs = (b+db-y)*(h+dh)+(3*(p+dp)-2)*(v+dv)+2*(r+dr)*(w+dw)+E+dE
    check('slope_endpoint', new_vs-old_vs+common*dh,
          (3*(p+dp)-2)*dv+db*h+3*dp*v+2*(r+dr)*dw+2*dr*w+dE)
    check('axis_endpoint', (b+db)*(v+dv)-(w+dw)-(b*v-w), (b+db)*dv+db*v-dw)
    mean, u, uy = symbols('mean u uy')
    flux = deriv(-common*u*u/2,{y:1,b:p,db:dp,u:uy})
    check('transport_energy', u*(-common*uy+mean*u)-flux,
          (1+mean+(mean-(p+dp)))*u*u/2)
    return check.names


def kernel():
    check = Checks()
    y, u, avg = symbols('y u avg')
    check('mean_isometry',deriv(y*avg*avg,{y:1,avg:(u-avg)/y}),u**2-(u-avg)**2)
    L,M,P,Q,X,Y,I = symbols('L M P Q X Y I')
    # X=int_0^y(L+P)u, Y=int_y^1(M-Q)u, I=int_0^y u
    jets = {P:L/y,Q:-M/y,X:(L+P)*u,Y:-(M-Q)*u,I:u}
    check('left_kernel',deriv(X-P*I,jets),L*(u-I/y))
    check('right_kernel',deriv(Y-Q*I,jets),-M*(u-I/y))
    # Row squared integral bypasses any completeness assumption on u -> q.
    z, Lz, Mz, Pz, Qz, a, d, S = symbols('z L_z M_z P_z Q_z a d S')
    rl = a*(Pz-P)-d*Q-S
    rr = -d*Qz
    for key, r, term in [('left',rl,a*Lz),('right',rr,d*Mz)]:
        check('row_square_'+key,(term+r)**2-term**2,
              deriv(z*r*r,{z:1,Pz:Lz/z,Qz:-Mz/z}))
    check('row_boundary', y*(rl.subs(Pz,P)**2-rr.subs(Qz,Q)**2),
          y*S*S+2*d*y*S*Q)
    m, m0, m1 = symbols('m m0 m1')
    # m=int_0^y d(L+P), m1=m-P*m0
    check('trace_recursion',deriv(m-P*m0,{m:d*(L+P),P:L/y,m0:d}),d*L-(L/y)*m0)
    check('trace_product', (M-Q)*(a*m+(-a*P-d*Q-S)*m0),
          (M-Q)*(a*m1-(d*Q+S)*m0).subs(m1,m-P*m0))
    left,right = symbols('left right')
    check('symmetric_square', 2*((left+right)/2)**2,
          (left**2+right**2)/2+left*right)
    check('first_square_bound', left**2+right**2-2*left*right,(left-right)**2)
    return check.names


def centered():
    """Direct symmetric square and signed grouping in the derivative estimate."""
    check = Checks()
    z, P, Pz, L, d, dm = symbols('z P P_z L d d_mean')
    T = L+Pz-P
    prime = {z:1,Pz:L/z}
    check('centered_mass',deriv(z*(Pz-P),prime),T)
    check('centered_square',deriv(z*(Pz-P)**2,prime),T*T-L*L)
    # The difference between the two cross-term integrands is a derivative.
    prime[dm]=(d-dm)/z
    check('centered_mixed',deriv(z*dm*(Pz-P),prime),d*T-L*(d-dm))
    a, g, D, ell, mean2, mixed, y = symbols('a g D ell mean2 mixed y')
    raw = a*a*ell+g*g*y*mean2+D*D*y+2*a*g*mixed-2*g*D*y*dm
    check('variance_group',raw,
          (y*a)**2*(ell/y**2)+y*(g**2*(mean2-dm**2)+(dm*g-D)**2)+2*(y*a)*g*mixed/y)
    # R_y contains -3*S*w. Replace by -3*S*w0 inside the integral
    # and restore -3*S1*dw at the endpoint.
    S,S1,w,w0,n,G,t,r,b,F,A,B=symbols('S S1 w w0 n G p0 r0 b F A B')
    dn,dS,dw,dG=symbols('dn dS dw dG')
    b2 = 2*(n*n*G-S)
    Ry = (6*n*n*G-3*S)*(w-2*n)+2*n**3*G+4*y*y*n**5*G-3*b2*n
    correction = 3*S*(w-w0)
    check('correction_start',correction.subs(w,w0))
    check('correction_end',correction.subs({S:S1,w:w0+dw}),3*S1*dw)
    Cu = 6*n*n*w-16*n**3+4*y*y*n**5+4*n*n*w0
    Cn = (12*n*w-48*n*n+20*y*y*n**4+8*n*w0)*G+12*S
    Cs = 3*y*t-7*w0+12*n
    combined = Ry+correction+2*w0*b2+3*y*t*S
    check('slope_regroup',deriv(combined,{n:dn,S:dS,G:dG,w:dw})-3*S1*dw,
          Cu*dG+Cn*dn+Cs*dS+(6*n*n*G-3*S1)*dw)
    check('slope_direct',deriv(combined-correction,{n:dn,S:dS,G:dG,w:dw}),
          Cu*dG+Cn*dn+(Cs-3*(w-w0))*dS+(6*n*n*G-3*S)*dw)
    db = -4*((1-F)*A/y+b*B)
    AU, BU = -(1-F)*r+Cu*G*y,-b*r-Cu*G
    check('slope_AB',db*r+Cu*4*G*(A-B),4*(AU*A/y+BU*B))
    check('initial_energy',sp.integrate((y*y-z*z)**2/8,(z,0,1),(y,0,1)),
          sp.Rational(1,45))
    return check.names


def curvature():
    check=Checks()
    y,w,p,r,s,n,m,b,S,T,G = symbols('y w p r s n m b S T G')
    b2 = 2*(n**2*G-S)
    jets = {y:1,w:p,p:r,r:s,n:m,G:2*y*n*n*G,S:T,b:y*S}
    Ry = (6*n*n*G-3*S)*(w-2*n)+2*n**3*G+4*y*y*n**5*G-3*b2*n
    P = (16*n*n*p+20*n*m*w-48*n*n*m+20*y*y*n**4*m
         +20*y*n**4*w-24*y*n**5+8*y**3*n**7)
    Q = 12*m-13*p
    H = 12*n-7*w
    drive = G*P+S*Q+T*H
    check('curvature_drive',3*b2*p+deriv(2*b2*w+Ry,jets),drive)
    # Use an independent symbol for b_y until differentiation, so
    # b_yy enters exactly rather than through the S constraint.
    by=symbols('b_y')
    slope=(b-y)*r+(3*by-2)*p+2*b2*w+Ry
    check('curvature_transport',deriv(slope,{**jets,b:by,by:b2})+(y-b)*s,(4*by-3)*r+drive)
    check('slope_of_S',deriv(n*n*G,jets),2*n*m*G+2*y*n**4*G)
    return check.names


def labels():
    check = Checks()
    c,nu,F,F0,J1,Y,by,b,G,S,n,j = symbols('c nu F F0 J1 Y b_y b G S n j')
    int_JF = c*(1-nu*J1/c)
    int_xJx = J1-1
    dlog_norm = F0-int_JF-nu*int_xJx
    check('log_normalisation', dlog_norm,F0-c+nu)
    check('transport_log_J', F0-F-dlog_norm,c-nu-F)
    check('transport_Y', (c-nu)*Y-(c*b-nu*J1)+nu*Y-nu*J1,c*Y-c*b)
    check('transport_j', c*((2*by-1)*j+reaction(Y,n,G,by)).subs(by,Y*S),
          (2*c*Y*S-c)*j+(2*c*G*n**2-3*c*S)*Y*n)
    # y=Y(x), Y_x=-J. Integrals satisfy each label differential constraint.
    J, B, K, H = symbols('J B K H')
    jets = {Y:-J,n:-J*(j-2*n)/Y,B:-2*J*Y*n*n*B,
            K:-J*(B-K)/Y,H:-J*(2*n*n*B-3*H)/Y}
    check('label_n', deriv(Y**2*n,jets), -J*Y*j)
    check('label_b', deriv(Y*K,jets), -J*B)
    check('label_H', deriv(Y**3*H,jets), -2*J*Y**2*n**2*B)
    check('label_B_log', jets[B]/B,-2*J*Y*n*n)
    x, k, f, fp, g, gp, gpp = symbols('x k f fp g gp gpp')
    # k=exp(-nu*t), f=phi(k), g=phi(k*x)
    D = {k:-nu*k,x:nu*x,f:-nu*k*fp,g:gp*(-nu*k*x+k*nu*x),
         gp:gpp*(-nu*k*x+k*nu*x)}
    speed = k*fp/f
    check('relabel_clock',-D[f]/(nu*f),speed)
    check('relabel_argument',deriv(g/f,D),nu*speed*g/f)
    check('relabel_log_term', D[gp]/gp,0)
    h, hx, h0, h1, t = symbols('h hx h0 h1 t')
    change = ((k*x+t*h)/(k+t*h1))
    check('normalised_relabel',sp.diff(change,t).subs(t,0),(h-x*h1)/k)
    check('relabel_derivative', deriv((h-x*h1)/k,{h:k*hx,x:1})
          -deriv((h-x*h1)/k,{h:k*h0,x:1}),hx-h0)
    return check.names


def gauge():
    check = Checks()
    r, C, y, b, by, n, G, w = symbols('r C y b b_y n G w')
    dr = r-C
    ds = 1-dr/r
    check('new_time',ds,C/r)
    check('new_velocity',deriv(y/r,{r:dr,y:y-b})/ds,y/r-b/C)
    check('new_reaction',reaction(y/r,r*n,G/C,r*by/C),r*r*reaction(y,n,G,by)/C)
    old = (2*by-1)*w+reaction(y,n,G,by)
    check('new_wave',deriv(r*w,{r:dr,w:old})/ds,
          (2*r*by/C-1)*r*w+reaction(y/r,r*n,G/C,r*by/C))
    rho, a, v, f, fy, df, l = symbols('rho a v f fy df l')
    shift = 1/rho-1
    check('fixed_signed_clock', shift+1-1/rho)
    # Endpoint wave, radial slope and time slope are -f,-fy,-a at the raw turn.
    signed = -((-f)/rho-a*shift-y*fy/rho)
    check('generator_direction',signed,(f+y*fy)/rho+shift*a)
    check('generator_eigenline',signed+a,(f+y*fy+a)/rho)
    check('slope_variation', deriv(l*l*fy,{l:-df/(2*fy),fy:df}).subs(l,1))
    check('slope_covariance',(l/r)**2*(r*r*fy),l*l*fy)
    # Use the two section jets and a third arbitrary linear observation.
    a0,a1,f1 = symbols('a0 a1 f1')
    A = sp.Matrix([a0,a1,a])
    V = sp.Matrix([0,2*f1,v])
    P0 = sp.eye(3)-A*sp.Matrix([[1,0,0]])/a0
    P = (sp.eye(3)-V*sp.Matrix([[0,1,0]])/(2*f1))*P0
    check('gauge_determinant',sp.Matrix.hstack(A,V)[:2,:].det(),2*f1*a0)
    for key, mat in [('time',P*A),('radius',P*V),('jets',P[:2,:]),('repeat',P*P-P)]:
        for i,x in enumerate(mat):
            check(f'projection_{key}_{i}',x)
    check('tangent_identity', P[2,2],1)
    return check.names


GROUPS = (radial,segment,transport,kernel,centered,curvature,labels,gauge)


def run():
    groups = {g.__name__:g() for g in GROUPS}
    return {'status':'PASS_EXACT_IDENTITIES','sympy':sp.__version__,
            'count':sum(map(len,groups.values())),'groups':groups}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write', action='store_true')
    args = cli.parse_args()
    result = json.dumps(run(),indent=2)+'\n'
    if args.write:
        (HERE/'algebra.json').write_text(result)
    print(result,end='')
