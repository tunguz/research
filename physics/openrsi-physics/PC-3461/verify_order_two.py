"""Build the exact algebraic part of ORDER_TWO.md and run the interval proof.

Required: Python 3, SymPy and a C++17 compiler with IEEE binary64.
All generated files are confined to a fresh temporary directory.
"""
from fractions import Fraction
from math import factorial, nextafter, inf
from pathlib import Path
import subprocess
import shutil
import tempfile

import sympy as sy

x,w,e,z = sy.symbols("x w e z")
R = sy.Rational
d = 1-x*x
b,m = R(5,41),R(12,41)
L,J = 2*(1-m),2*(1-2*m)
P = [5*(9*x**2-1)/4, sy.Integer(1), 4*x]
lam = [18,0,8]
indices = [(i,j) for i in range(3) for j in range(i+1)]
bands = [R(2,5), R(19,40), R(11,20), R(7,10), R(21,20)]
A = (-1113*x**10/16 + 193455*x**8/784 - 82371*x**6/280
     + 36777*x**4/280 - 39087*x**2/560 - R(190251,2800))
B = (609*x**10/64 - 134415*x**8/3136 + 67483*x**6/1120
     - 61161*x**4/1120 - 18009*x**2/2240 - R(343157,11200))
D = lambda f: sy.diff(f,x)
C = 25*d**3*(99*x**4+18*x**2+11)/8
N = sy.expand(m*(16*d**3*P[0]**2+3*C))
T1,T2 = D(d*D(A)),D(d*D(B))
g,l,jj = N-2*m*(A+B), -L*(A-B), -J*B
Z0 = 225*x**3*d**3

def check(f):
    if sy.cancel(f)!=0:
        raise AssertionError(sy.factor(f))

check(D(C)+x*C/d-10*d**2*D(d)*P[0]**2-d**3*D(P[0]**2)/2)
check(b*T1-(2*m-L)*A-(2*m+L-J)*B+N)
check(b*T2-L*A+(L+2*J)*B)
check(D(d*Z0)-C+22*d**3*P[0]**2)
for a,p in zip(lam,P):
    check(D(d**4*D(p))+a*d**3*p)


# Each row records the entries in lower triangular order: (2,2), (0,2),
# (0,0), (1,2), (1,0), (1,1), where the indices are polynomial degrees.
# All supplied values have denominator 10^7. Each group of four coefficients
# is in Chebyshev polynomials of degrees (0,2,4,6) or (1,3,5,7).
# The unused beta constant is fixed to zero before normalization.
coefficients = [
    [
        2465420495, 574421854, -185579626, -142407727, 0, -331886354, -155563569, -44476854,
        -873364553, -5195771480, -3072482913, -915344844, -1744551437, -58311570, 124051723, 52367596,
        -67700537, -94525982, -12334131, -658773, 5151004, -8264581, 1382753, -1618231,
        4253161, 59538935, -14829900, -12406694, -1018996, 999905378, 279329085, 24041599, -22734034,
        0, -160884252, -87181522, -26799470, 3092506, -108533, -39627, -91203,
        -157284286, -25826024, 10680995, 11384932, 5800720, 4572056, -8927309, -349782,
        -126297970, -8981566, 9461375, 1430662, -868914, 933292, -56448, 57939,
        5195095, 259168477, 225051569, 158198440, 53762050, 1304316716, 358822355, -103253592, -31094425,
        0, -187414541, -99123745, -32636455, 3858623, 762810, 456253, 233864,
    ],
    [
        2544650789, 791689876, 107103117, -11397937, 0, -400663656, -214264293, -88657547,
        -829925305, -3836505356, -2257511764, -710146019, -1295814543, -116448477, 104224913, 45894737,
        -19125284, -34827507, 13769095, 4980393, 7153924, -6204495, -3329678, -2209229,
        4490364, 106832121, 17577840, -13806222, -6492945, 1562451427, 407102982, 16748525, -42352912,
        0, -262818680, -133448814, -32968938, 2113156, 195162, 176187, -105483,
        -297544550, -78409483, 12355340, 14714182, -9224285, 10750353, -3355313, -1122129,
        -54133425, 17101282, 13305232, 276255, -1039093, 300439, 375226, 107407,
        6887836, 156261578, 37399590, 72503909, 35922106, 2347407049, 902021438, 39991064, -35370914,
        0, -416087580, -227929478, -82946945, 3296886, 652813, 470085, -95222,
    ],
    [
        3739703341, 1234312403, 119557476, -100036667, 0, -645384937, -325908432, -86369940,
        654898925, -1326361215, -1106377924, -414961471, -914139015, -144788781, 37200713, 41223390,
        -36002828, -47768309, 1640485, 1825230, 2095370, -12642, -2667681, -1099738,
        5080095, 130608485, 29584048, -3355386, -2833256, 1935183187, 583881911, 59080228, -61180396,
        0, -336002697, -186555691, -48024987, 2252066, 441592, -9823, -96412,
        -330803280, -132288855, -15755875, 6074621, -7892969, 10987889, -846778, -2671844,
        -22378528, 43585950, 25098685, 3130099, -627763, 333929, 277535, 89493,
        6922241, 224851367, 55930341, 51206641, 30645200, 2362916633, 800190202, 61682207, -5353321,
        0, -389102666, -228208605, -94922806, 2955577, 828095, 465458, -25598,
    ],
    [
        5669738934, 2271967258, 700251277, 101624290, 0, -1172412995, -593499791, -171497485,
        231449124, -2569072812, -1509382566, -507028941, -1450431093, -106214176, 117422379, 107900332,
        -2820020, -22610287, 11378200, 5108620, -2376043, 3682510, -2407433, 963317,
        6663088, 169220846, -97363506, -101894133, -26639696, 2823574393, 1156321022, 396824197, 24220540,
        0, -604225818, -292550711, -73629493, 2151514, 714402, -64956, -102351,
        -187094046, -44765995, 17593523, 9845548, -2421975, 15057001, -4278101, -7792429,
        -181255147, -77085401, -33145634, -10489368, -515638, 606536, -26793, -156830,
        8099566, 154903736, -155986735, -89472345, -21478552, 3887045475, 1327359817, 196261290, 6485460,
        0, -663816594, -395292331, -138802262, 1092237, 1068994, 347979, -128191,
    ],
]


def unpack(raw,last):
    coeff=iter(raw)
    eta=[sy.Integer(1)]
    out=[]
    def poly(parity):
        return sum(next(coeff)*sy.chebyshevt(2*i+parity,x) for i in range(4))
    for i,j in indices:
        od = int(i==2 and i!=j)
        if i==j==0:
            alpha, beta = poly(1),poly(0)
            a,c = poly(0),poly(1)
            r=z if last else R(-3,50)
            a*=r
            c*=r**2
        else:
            if i==j:
                eta.append(next(coeff))
            a=poly(od)
            if i==j:
                alpha,beta = poly(1),poly(0)
            else:
                alpha=beta=sy.Integer(0)
            c=poly(1-od)
            if j==0:
                c*=z if last else R(-3,50)
        beta=beta-beta.subs(x,1)-alpha.subs(x,1)/3
        out.append((alpha,beta,a,c))
    assert next(coeff,None) is None
    assert all(c>0 for c in eta)
    return eta,out


def channel(i,j,data,weight,H,S):
    # Remove the common positive endpoint square before expanding.
    # H is the actual phase parameter. S is H-b, or its formal variable z.
    # The interval calculation adds the terms containing Lambda, W and
    # the square from the upper bound on v.
    p=P[i]*P[j]
    alpha,beta,a,c=data
    k=R(lam[i]+lam[j],2)
    if i==j==0:
        V = -w*S*Z0
    else:
        v=sy.integrate(sy.expand(d**3*p),x)
        avg=(v.subs(x,1)-v.subs(x,-1))/2
        if i!=j:
            check(avg)
        q=sy.cancel((avg*(x+1)-v+v.subs(x,-1))/d)
        factor=b*(18-k)-S*(k+4)
        V=(16*m*d**3*p*e+factor*(avg+q*w)
           -H*w*(10*d**2*D(d)*p+d**3*D(p)/2))
        if i==j:
            V-=weight*N*e
    V-=9*H*d**2*p*w**2
    ep=3*m*e+S
    tail=alpha.subs(x,1)
    assert (i!=j and tail==0) or (i==j and tail>0)
    add=sy.cancel((d*D(alpha)+2*x*alpha-2*tail
        +(d*D(beta)+3*x*beta-alpha+2*x*tail)*w
        -2*(beta+tail/3)*w*w)/d)
    V+= b*H*w*w*add+b*(2*alpha*w+3*beta*w*w)*ep
    V+= H*(D(a)*d-x*a)*w+a*d*ep+D(c)*d-2*x*c+c*w
    if i==j:
        V+=weight*e*(T1*S+H*w*D(A))
    return sy.Poly(V,x,w,e,z),b*H*tail


def data(raw,band,row):
    near=band==3
    H,S=(b+z,z) if near else (b*bands[band+row],b*(bands[band+row]-1))
    eta,channels=unpack(raw,near)
    signal=[]
    tails=[]
    for (i,j),args in zip(indices,channels):
        mat,tail=channel(i,j,args,eta[i],H,S)
        signal.append(mat)
        if i==j:tails.append(tail)
    return signal,eta,tails,H,S


def pair(a):
    # Emit exact binary64 bounds in C++ hexadecimal notation.
    if a==0: return "I(0)"
    q=Fraction(a)
    t=float(q)
    if t==q: return "I("+t.hex()+")"
    aa,bb=(t,nextafter(t,inf)) if t<q else (nextafter(t,-inf),t)
    assert aa < q < bb
    return "I("+aa.hex()+","+bb.hex()+")"


def write_poly(f,name):
    t=sy.Poly(f,x)
    return "    "+name+" = {"+",".join(map(pair,reversed(t.all_coeffs())))+"};\n"


def generate(file,raws):
    with Path(file).open('w') as out:
        out.write("void setup(){\n")
        for f,name in [(g,"g"), (l,"l"),(jj,"j"), (D(A),"Ap"),(D(B),"Bp"),(T1,"Ta"),(T2,"Tb")]:
            out.write(write_poly(f,'source.'+name))
        for idx,vec in enumerate(raws):
            for row in range(2 if idx<3 else 1):
                mats,eta,tails,H,S=data(vec,idx,row)
                out.write("  { auto &a = seeds["+str(2*idx+row)+"];\n")
                out.write("    a.H = "+pair(H.subs(z,0))+"; a.S = "+pair(S.subs(z,0))+";\n")
                out.write("    a.eta = {"+",".join(map(pair,eta))+"};\n")
                out.write("    a.tail = {"+",".join(pair(t.subs(z,0)) for t in tails)+"};\n")
                assert eta[0] == 1
                for i,mat in enumerate(mats):
                    entries={}
                    for (X,W,E,Z),v in mat.terms():
                        assert X<=15 and E<=1 and W<=4-2*E and Z<=2
                        if idx == 3:
                            assert E+W+Z >= (2 if i == 0 else 1 if i in (1,3) else 0)
                        terms=entries.setdefault((E,W,Z),{})
                        terms[X]=v
                    for (E,W,Z),vs in entries.items():
                        out.write("    a.coef[%d][%d][%d][%d] = {"%(E,W,Z,i))
                        out.write(",".join(pair(vs.get(k,0)) for k in range(max(vs)+1))+"};\n")
                out.write("  }\n")
        out.write("}\n")



def identities():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    assert 1 / (15*m**3*L) < sum(R(16,25)**q / factorial(q) for q in range(6))
    assert m**3 * L**2 * J == R(197641728, 4750104241)
    # Bounds used for w and the logarithm series in C++.
    assert 1 + 2/(b*bands[0]) == 42
    assert 42 / (1 - R(1,168)) < 49
    c = R(35,100)
    assert 2*c**43/(43*(1-c**2)) < R(1,2**63)
    assert R(1,512)**6/(8*(1-R(1,512))) < R(1,2**55)
    # Conjugation and integration by parts in the spectral form.
    G,H = sy.symbols("G H")
    for i,j in indices:
        p = P[i]*P[j]
        kap = R(lam[i]+lam[j], 2)
        def derivative(f):
            return D(d**2*f)+d*w*f
        raw = ((16*G-2)*d**3*p - 2*H*d**2*(D(d)+2*w)**2*p
               - H*derivative(P[i])*derivative(P[j]))
        flux = 2*d**3*D(d)*p + d**4*D(p)/2
        integrated = (((16*G-2)-H*(4+kap))*d**3*p
                      - H*w*(10*d**2*D(d)*p + d**3*D(p)/2)
                      - 9*H*d**2*p*w**2)
        check(raw-integrated + H*(D(flux)+w*flux/d))
    # Pointwise logarithmic multipliers and the quadratic lower bound.
    u,v,Du,Dl,Dj = sy.symbols("u v Du Dl Dj")
    G0,L0,J0 = m*(1+u+Du), L*(1+v-u+Dl), J*(1-u-2*v+Dj)
    check(-A*(2*G0-2+L0) - B*(2*G0-L0+J0) + b*(T1*u+T2*v)
          - g*Du-l*Dl-jj*Dj + N*(u+Du))
    a,l0,j0,Cu,Cv,inv = sy.symbols("a l0 j0 Cu Cv inv")
    h = l0-2*j0
    form = (a*(e-u) + (l0+j0)*(u-e/(1+e)) + Cu*u
            + (Cv-h*e/(1+e))*v + v**2/(4*inv*(1+e)))
    v0 = 2*inv*(h*e-Cv*(1+e))
    reduced = (-inv*Cv**2 + (Cu+inv*(2*h*Cv-Cv**2))*e
               + (a-Cu-l0-j0)*(e-u)+(l0+j0-inv*h**2)*e**2/(1+e))
    check(form-reduced-(v-v0)**2/(4*inv*(1+e)))
    # Total derivative used by every entry of the matrix.
    alpha,beta,r,t = [sy.Function(name)(x) for name in ("alpha","beta","r","t")]
    ep = 3*m*e + H-b
    storage = b*H*(alpha*w**2+beta*w**3)+H*d*r*w+d*t
    dot = D(storage) + storage*w/d + sy.diff(storage,w)*(ep/H+(x*w-w**2)/d)
    check(dot - b*H*w**2*(D(alpha)*d+2*x*alpha+(D(beta)*d+3*x*beta-alpha)*w
                          - 2*beta*w**2)/d
          - b*(2*alpha*w+3*beta*w**2)*ep - H*(D(r)*d-x*r)*w
          - r*d*ep - D(t)*d + 2*x*t - t*w)


def main():
    identities()
    raws = [[R(q,10**7) for q in row] for row in coefficients]
    assert len(raws) == 4 and all(len(row)==74 for row in raws)
    with tempfile.TemporaryDirectory(prefix="order-two-") as directory:
        work = Path(directory)
        generate(work/"matrix.inc",raws)
        source = Path(__file__).with_suffix(".cpp")
        shutil.copyfile(source,work/source.name)
        print("Order-two identities and exact coefficient conversion verified.",flush=True)
        exe = work/"order-two"
        subprocess.run(["c++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off",
                        "-Wall","-Wextra","-Werror",source.name,"-o",str(exe)],
                       check=True,cwd=work)
        subprocess.run([str(exe)],check=True,cwd=work)


if __name__ == "__main__":
    main()
