"""RT existence by an exact-rational join of independently regenerated enclosures."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import prod
import argparse,struct,lzma,json

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/'output/verification/inputs/rt'
MU=F(722873400,1<<32)
TIME=F(65,64)
SPACE=F(5,4)
BALL=F(1,2**277)
LATTICE=1<<40
COARSE='5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
FINE='db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'

def require(ok,condition):
    if not ok:raise ValueError(condition)

def up(v,places=18):
    return str(-(-F(v)*10**places//1))+'e-'+str(places)

def digest(f):
    return sha256(f.read_bytes()).hexdigest()

def get(name):
    return json.loads((HERE/name/'certificate.json').read_bytes())

def stencils(sharp):
    # Coefficient of each independent sector X in twice the field
    # derivative, or twice the sharp bilinear expression.
    def quad(x):
        a,b,c,d,e,f,g=x
        return (4*((b-d)*a-2*b*e+2*f*g),a*a-4*c*(a+c)+8*b*b,
                4*((f+g)*(f-g)-b*b+a*c)-a*a,8*(b*f-c*g))
    base=[[int(j==k)for j in range(7)] for k in range(7)]
    def column(u,i):
        if sharp:
            a,b,c,d,e,_,_=u
            return [(2*(b-d),a-2*c),(-a-2*e,4*b-2*c-a),(2*(b+d),4*b-2*c-a)][i]
        v=base[i]
        return tuple((x-y-z)//2 for x,y,z in zip(quad([p+q for p,q in zip(u,v)]),quad(u),quad(v)))
    a=[[list(z)for z in zip(*(column(u,j)for u in base))]for j in range(3 if sharp else 7)]
    g=[[0,1],[0,0],[0,0]] if sharp else [[0,1,-1,0],[0]*4,[0,2,0,0],[0]*4,[0]*4,[0]*4,[0,0,0,2]]
    norms=[max(F(sum(map(abs,col)),2 if sharp else 4) for col in zip(*z))for z in a]
    return [a,g],norms

def count(m,n,dim):
    return (m-1)*n*3//2+(0 if dim==2 else (2*m-1)*n)

def finite(lo,hi,tag,blob):
    H=lo['weights']
    M,N=lo['cut']
    dim=len(H)
    require((M,N,H)==((26,78,[1,1])if tag=='sharp'else (58,174,[20,60,6,25])),'finite spec')
    require(hi['weights']==H and hi['cut']==[M,N],'cut seam')
    arrays,norms=stencils(tag=='sharp')
    require(lo['kernels']==arrays==[hi['stencils'],hi['division']],'operators')
    require(lo['system']==tag and lo['source']==COARSE and F(lo['mu'])==MU and
            F(lo['time'])==TIME and F(lo['space'])==SPACE,'operator convention')
    rows=[(f,m,n,i) for f in range(dim) for m in range(int(f==3),M,2)
          for n in range(int(f==0),N,2 if not f else 1) for i in range(1+(m>0))]
    require(lo['columns']==len(rows)==count(M,N,dim) and lo['rows']==count(M+40,N+100,dim),'row count')
    require(lo['gauge_slot']==(rows.index((3,1,0,0)) if dim==4 else None),'gauge')
    require(sha256(blob).hexdigest()==lo['hash'] and len(blob)==len(rows)*48,'columns')
    worst=best=0
    mx=xh=x=total=0
    for i,v in enumerate(struct.iter_unpack('<6q',blob)):
        a,b,c,k,r,hits=v
        d=a+b+c
        require(min(v)>=0 and r and d<LATTICE and 0<=H[rows[i][0]]*k-r<H[rows[i][0]],'column bound')
        total+=hits
        if d>mx:mx,worst,pieces=d,i,v[:3]
        x=max(x,r);xh=max(xh,k)
        gain=F(k,LATTICE-d)
        if gain>best:best,critical=gain,i
    require(total==lo['products'] and worst==lo['worst'] and list(rows[worst])==lo['coordinate'] and
            list(map(F,lo['terms']))==[F(v,LATTICE)for v in pieces] and F(mx,LATTICE)==F(lo['defect'])
            and F(lo['candidate'])==F(x,LATTICE) and F(lo['candidate_over_weight'])==F(xh,LATTICE),
            'inverse summary')
    dh=F(hi['bound'])
    require(0<dh<1 and dh==max(F(v['bound'])for v in hi['families']),'high modes')
    # For every column k, ||U^-1 e_k||/H_k <= v_k + d_k ||U^-1 H^-1||.
    # Only the maxima of v_k/(1-d_k) matter, including the infinite part.
    op=max(best,1/(min(H)*(1-dh)))*max(H)
    return dict(low_columns=len(rows),output_rows=lo['rows'],products=total,low_defect=up(F(mx,LATTICE)),
                high_defect=up(dh),high_rectangle_count=hi['finite_columns'],low_ratio=up(best),
                ratio_column=critical,inverse=up(op)),norms

def transport():
    # Bound the postdiagonal columns using the radial weights.
    q=1/(SPACE*F(128,129))
    factor=F(1307,1000)
    for n in range(9):
        require((1+2*sum(q**l for l in range(1,n+1)))/(n+1)<=factor,'transport 1')
        if n>=2:
            v=F(1,n+1)+F(2*n,n*n-1)*sum(q**(2*k) for k in range(1,n//2+1))
            require(v<=factor,'transport 2')
    require((1+2*q/(1-q))/10<factor and
            F(1,10)+F(18,80)*q*q/(1-q*q)<factor,'transport tail')
    require((11*MU)**2>2*factor**2,'transport ratio')
    return F(11)

def contraction(a,inv):
    j=transport()
    L=F(inv['primary']['inverse'])
    b,gap,eps=[F(a['norms'][k])for k in ['scalar_difference','field_difference','residual']]
    require(abs(F(a['mu_refined'])-MU)<=b<=F(43,2**40) and 0<gap<F(94,2**32)
            and 0<eps<F(15312135,2**320),'residual premises')
    def costs(scale):
        q=1/(SPACE*scale)
        require(TIME*scale>1 and 0<q<1,'analytic weights')
        return F(3,2)*(1+q)/(MU*(1-q)),4*q/(1-q*q)
    t,d=costs(F(1))
    v=t+j*d
    first=L*j*eps/BALL
    linear=L*max(v*gap,b*v+6*j*gap)
    quad=L*max(v,6*j)
    image=first+linear+quad*BALL/2
    lip=linear+quad*BALL
    require(MU>b+BALL and image<1 and lip<1,'Banach')
    radius=first/(1-linear-quad*BALL/2)
    require(radius<F(1,128),'refined ball')
    # Use convexity of every weight ratio, then perturb at the smaller width.
    cut=F(128,129)
    nu=1-F(1,2**36)
    require(1/TIME<cut<nu<1,'width')
    sh=inv['sharp']
    eta=max(F(sh['low_defect']),F(sh['high_defect']))
    V=max(F(1),F(sh['candidate']))
    m,n=26,78
    _,d0=costs(cut)
    coarse=F(a['norms']['coarse'])
    require(0<coarse<16,'coarse size')
    # Direct bound for the sharp convolution, valid on every smaller space.
    C=1+V*cut**(-(m+n-2))*(1+j*(MU*d0/2+3*coarse))
    defect=eta+(1-nu)/(1-cut)*C
    t1,d1=costs(nu)
    perturb=(b+BALL)*(t1+j*d1/2)+3*j*(gap+BALL)
    full=defect+perturb*V*nu**(-(m+n-2))
    require(full<1,'constraints')
    return dict(J_inverse=str(j),paired_derivative=up(t),division=up(d),residual_times_2p320=up(eps*2**320),
                residual_ratio=up(first),linear=up(linear),quadratic=up(quad),image_over_radius=up(image),
                lipschitz=up(lip),solution_over_radius=up(radius),loss_scale=str(nu),
                coarse_defect=up(C),smaller_space_defect=up(defect),sharp_perturbation=up(perturb),
                sharp_final_defect=up(full))

def assemble():
    files={}
    for folder in ['residual','exterior','inverse','geometry']:
        for f in sorted((HERE/folder).iterdir()):
            if f.suffix in ['.py','.cpp','.json','.xz'] and not f.name.startswith('test_'):
                files[folder+'/'+f.name]=digest(f)
    files['verify.py']=digest(Path(__file__))
    a,b,c,g=map(get,['residual','inverse','exterior','geometry'])
    require(a['hashes']=={'RefA.dat':COARSE,'RefAplusB.dat':FINE} and F(a['mu_coarse'])==MU and
            c['source']==COARSE and (F(c['mu']),F(c['time']),F(c['space']))==(MU,TIME,SPACE),'input match')
    for key,raw in [(a['files'],'residual'),(g['sha256'],'geometry')]:
        for f,h in key.items():require(files[raw+'/'+f]==h,'script '+f)
    require(files['exterior/leaves.json']==c['leaves_sha256'],'exterior leaves')
    require(digest(DATA/'RefA.dat')==COARSE and
            digest(DATA/'RefAplusB.dat.xz')=='96ab2eec8410d1bf22d6f8256952c0c903b5f3b55080594c24ec0508f036fd11','tables')
    require(prod(p[0]for p in a['primes'])==a['crt']>48*a['mass']**2 and
            len(a['primes'])==22 and a['grid']==[1024,4096],'exact products')
    both={}
    terms=[]
    for tag in ['primary','sharp']:
        blob=lzma.decompress((HERE/'inverse'/(tag+'.xz')).read_bytes())
        obj,norms=finite(b[tag],c[tag],tag,blob)
        obj['candidate']=b[tag]['candidate']
        require(obj['high_rectangle_count']+obj['low_columns']==count(*c['rectangle'],len(b[tag]['weights'])),
                'finite partition')
        both[tag]=obj
        terms+=norms
    require(terms==list(map(F,a['bilinear'])) and max(terms)==3,'product norms')
    theorem=contraction(a,both)
    require(g['reference_sha256']==FINE and g['radius_exp']==277 and len(g['symbolic_equalities'])>=81,
            'geometry')
    lo,hi=map(F,g['nu'])
    require(0<lo<=F(a['mu_refined'])-BALL<F(a['mu_refined'])+BALL<=hi and
            F(g['frame_lower'])>0 and F(g['axis_abs_curvature_lower'])>0 and
            F(g['mode_lower'])>0 and F(g['T'][0])>0,'geometric bounds')
    return dict(status='PASS_COMPUTER_ASSISTED_RT',scope='Local uniqueness in the gauged joint ball only',
                reference=FINE,endpoint_weights=['65/64','5/4'],gauge='Re field 4 at (1,0) fixed to zero',
                uniqueness_radius='2^-277',strict_joint_error_upper='2^-284',
                inverse=both,contraction=theorem,geometry={k:g[k]for k in
                    ['nu','T','full_period','rho','gauge','clock','frame_lower','axis_abs_curvature_lower']},
                files=files)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    record=assemble()
    data=json.dumps(record,indent=2)+'\n'
    dest=HERE/'certificate.json'
    if args.write:dest.write_text(data)
    require(data==dest.read_text(),'proof report changed')
    print(record['status'],record['strict_joint_error_upper'],record['contraction'])
