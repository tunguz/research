"""Symbolic checks for the proposed PC-3461 local family. Requires SymPy."""
import json
from itertools import product
from sympy import Matrix, Rational, cancel, diff, symbols, factor


def check_zero(expr, name):
    residue = cancel(expr)
    if residue != 0:
        raise ValueError(f"{name} has residual {factor(residue)}")


# C denotes C_paper^2. G=Gamma, U=G', V=G'', W=G'''/G and R=Q'.
G, U, V, W, Q, R, L, C = symbols("G U V W Q R Lambda C")
flow = {G: U, U: V, V: G*W, W: (10*L*V-3*R*W)/Q, Q: R, R: -2*C-6*L*G}


def derivative(expr, system):
    return cancel(sum(diff(expr, key)*value for key, value in system.items()))


def D(expr):
    return derivative(expr, flow)


check_zero(D(Q**4*D(W))-(6*C+28*L*G)*Q**3*W, "differentiated equation")
P = G*D(Q*U/G) + 2*G*(C+L*G)
K = cancel(G*P**2*D(Q*D(P)/P) + 2*L*G**2*P**2 + P**3)
check_zero(D(K), "derivative of the angular first integral")
base = {C: 1, L: -1, G: Rational(3,14), U: 0, V: 0, W: 0}
check_zero(P.subs(base)-Rational(33,98), "homogeneous P")
check_zero(K.subs(base)-Rational(3267,117649), "homogeneous k squared")

# Keep P and its first two derivatives as symbols until the tensor is assembled.
p, dp, ddp, omega, k = symbols("p dp ddp omega k")
metric = Matrix([[G/Q, 0, 0], [0, p, p*omega],
                 [0, p*omega, p*omega**2+Q/(G*p)]])
one_form = [-U/G, p/G, p*omega/G]
extended = dict(flow)
extended.update({p:dp, dp:ddp, omega:k/(G*p**2)})
coords = range(3)


def partial(expr, i):
    return derivative(expr, extended) if i == 0 else 0


inverse = metric.inv()
check_zero(metric.det()-1, "volume coordinate")
connection = {}
for i, j, l in product(coords, repeat=3):
    connection[i,j,l] = cancel(sum(
        inverse[i,a]*(partial(metric[a,j],l) + partial(metric[a,l],j)
                      - partial(metric[j,l],a))/2 for a in coords))
for i in coords:
    check_zero(sum(connection[a,i,a] for a in coords), "trace of Christoffel symbols")

components = {}
for i in coords:
    for j in range(i,3):
        ricci = sum(partial(connection[a,i,j],a) for a in coords)
        ricci -= sum(connection[a,i,b]*connection[b,j,a] for a,b in product(coords,repeat=2))
        sym_grad = (partial(one_form[i],j)+partial(one_form[j],i))/2
        sym_grad -= sum(connection[a,i,j]*one_form[a] for a in coords)
        residual = cancel(ricci-one_form[i]*one_form[j]/2+sym_grad-L*metric[i,j])
        # Substitute only after differentiation. omega is arbitrary throughout.
        residual = cancel(residual.subs(k**2,K).subs({ddp:D(D(P)),dp:D(P),p:P}))
        check_zero(residual, f"Ricci equation {i},{j}")
        components[f"{i},{j}"] = 0
print(json.dumps({"angular_constant_derivative":0,"base_P":"33/98",
                  "base_k_squared":"3267/117649","horizon_equation_residuals":components,
                  "differentiated_equation_residual":0},indent=2))
