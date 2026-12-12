import sympy as s
G,U,V,W,Q,R,L,C=s.symbols('G U V W Q R L C')
jets={G:U,U:V,V:G*W,W:(10*L*V-3*R*W)/Q,Q:R,R:-2*C-6*L*G}
def D(f):
    return s.cancel(sum(s.diff(f,k)*v for k,v in jets.items()))
P=G*D(Q*U/G)+2*G*(C+L*G)
A=P**2*G*D(Q*D(P)/P)+2*L*P**2*G**2+P**3
print('P',s.factor(P))
print('derivative',s.factor(D(s.cancel(A))))
print('linear',s.factor(s.cancel(A).subs({U:0,V:0,W:0})))
print('base',s.cancel(A).subs({U:0,V:0,W:0,C:1,L:-1,G:s.Rational(3,14)}))
