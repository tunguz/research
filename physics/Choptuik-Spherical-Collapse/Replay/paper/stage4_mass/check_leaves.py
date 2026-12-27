"""Exact phase, clock, restart and lower-mass checks for the positive branch.

The flow and trapping enclosures, optical period, multiplier and overlap are
inputs. No numerical solver or archived leaf floors enter the computation.
Optionally --stage4 TMP/new-review/stage4 rebinds every terminal packet to
both the signed node table and the phase extension stream. The lighter
--clock TMP/stage4-clock option needs only the raw terminal packets to
reconstruct all 994 density integrals. Standard library.
"""
import argparse
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from math import comb, factorial, isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PIN = '5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa'
EI = 'review/escape-independent/'
CLOCK = 1 << 24
ETA = 1-Q('1.12e-15')
MU = Q('100.154')
EPS = Q('.0000151')
POWERS = [(Q(37,100), Q('.02510')), (Q(43,115), Q('.02550'))]


def require(condition, what):
    if not condition:
        raise ValueError(what)


def binary64(token):
    """Convert a shortest round-trip decimal to its dyadic, ties to even."""
    x = Q(token)
    if x == 0:
        return x
    k = abs(x.numerator).bit_length()-x.denominator.bit_length()
    if abs(x) < Q(2)**k:
        k -= 1
    require(-1022 <= k <= 1023, 'normal endpoint')
    quantum = Q(2)**(k-52)
    return round(x/quantum)*quantum


def checked(directory, name, pins):
    payload = (directory/name).read_bytes()
    require(sha256(payload).hexdigest() == pins[name], name)
    return payload


def inputs():
    raw = (ROOT/'review/chain-audit/evidence.sha256').read_bytes()
    require(sha256(raw).hexdigest() == PIN, 'evidence manifest')
    pins = {k:v for v,k in (r.split(maxsplit=1) for r in raw.decode().splitlines())}

    def read(path):
        return json.loads(checked(ROOT,path,pins),parse_float=binary64)

    data = {key:read(EI+key+'.json') for key in (
        'trapping/atlas','trapping/leaves','trapping/certificate','flow/paths',
        'flow/launches','flow/receipt','reset/groups','reset/transfer')}
    receipt = data['flow/receipt']
    for name in ('paths','launches'):
        require(receipt['outputs'][name] == pins[EI+'flow/'+name+'.json'], name)
    trap = data['trapping/certificate']
    require(trap['inputs']['atlas.json'] == pins[EI+'trapping/atlas.json']
            and trap['leaves_sha256'] == pins[EI+'trapping/leaves.json'], 'trapping links')
    spec = read('review/spectral-independent/certificate.json')
    ret = read('review/retention-independent/certificate.json')
    mu_lo,mu_hi = map(Q,spec['dominant']['mu'])
    t = Q(spec['T'][0])
    require(1 < mu_lo <= mu_hi < MU and t > 0
            and 0 <= Q(ret['section']['eta_error']) < 1-ETA, 'spectral and overlap caps')
    # A positive Taylor lower sum proves exp(T/lower) > mu. No rounded
    # estimate for gamma, pi or the logarithm is required.
    for lower,_ in POWERS:
        require(sum((t/lower)**j/factorial(j) for j in range(33)) > MU,
                f'gamma > {lower}')
    require(data['trapping/atlas']['speed_denominator']==CLOCK, 'time units')
    return data


def attenuation(tau):
    """Round the 8th power of the degree-11 lower sum down to 24 places."""
    require(0 < tau < 3, 'clock domain')
    v = Q(1)
    for j in range(11,0,-1):
        v = 1-tau*v/(8*j)
    require(0 < v < 1, 'positive lower factor')
    return Q((v**8*10**24)//1,10**24)


def paths(data):
    groups = data['trapping/atlas']['groups']
    rows = data['flow/paths']
    table = {(r['tag'],r['group'],r['bin']):r for r in rows}
    require(len(table)==len(rows)==400 and len(groups)==47, 'tile count')
    transfer = data['reset/transfer']
    widths = [Q(2)] * 6 + [Q(1)] * 2 + [Q(1,2)] * 10 + [Q(1,4)] * 4
    widths += [Q(1,8)] * 8 + [Q(1,16)] * 8 + [Q(1,32)] * 9
    neg = [Q(i,64) for i in (15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536)]
    for tag,sign,count in (('p','positive',47),('m','negative',14)):
        starts = transfer['steps'][sign]
        caps = data['flow/launches'][sign]
        budgets = data['reset/groups'][sign]
        computed = transfer['computed'][sign]
        require(all(len(row)==count for row in (starts,caps,budgets,computed)), sign)
        for i,step in enumerate(starts):
            lo,hi = map(Q,step['x'])
            bins = 4 if tag == 'p' and i < 22 else 8
            require(0 < Q(computed[i]) <= Q(budgets[i]) <= Q(caps[i]), (sign,i,'budget'))
            if tag=='p':
                meta = groups[i]
                right = 22-sum(widths[:i])
                require((lo,hi)==(right-widths[i],right)==tuple(map(Q,meta['x']))
                        and meta['group']==i and hi <= 8*(lo//8+1)
                        and meta['patches'] in (1,2) and bins % meta['patches']==0
                        and len(meta['face_sha256'])==8*meta['patches']+1
                        and meta['N']>0 and len(meta['speeds'])==2
                        and 0 < min(meta['speeds']) <= max(meta['speeds']) < 4*CLOCK,
                        ('clock atlas',i))
            else:
                require((lo,hi)==tuple(neg[i:i+2]), ('negative partition',i))
            for b in range(bins):
                key = tag,i,b
                row = table.pop(key)
                require(row['status']=='PASS' and row['bins']==bins
                        and row['sub']==[2,4] and Q(row['launch'])==Q(caps[i]),key)
                p,f,e = row['peak'],row['final'],row['edge']
                require(len(p)==22 and len(f)==2 and len(e)==4 and min(p+f+e)>=0,key)
                if tag=='p':
                    require(p[9]>Q(1,61) and p[10]<88 and p[11]<979 and p[12]<67
                            and f[0] < Q('.000277') < Q(1,2000)
                            and f[1] < Q('.000262') < Q(1,2500),key)
                else:
                    steps = 320 if i<3 else 275 if i<5 else 230
                    factor = attenuation(Q(120+4*steps,500))
                    require(p[9]>Q(1,20) and p[11]<83 and p[12]<7 and p[17]==0
                            and row['miss'] is None and 0 < e[0] < Q('.1087528')
                            and 0 < e[1]*e[3] < Q('.79316')*factor
                            and Q('.01055762') < e[2] <= e[3] < Q('.04865819'),key)
    require(not table and 22-sum(widths)==Q(7,32) < 22/MU and neg[0] < 24/MU,
            'closed coverage')
    require(sum(g['patches'] for g in groups)==66
            and sum(len(g['face_sha256']) for g in groups)==575,'phase patches')
    print('400 signed paths, 288 positive, 112 negative. 47 positive groups, 66 patches.')


def decimal_floor(x, places=12):
    n = x*10**places//1
    return f'{n//10**places}.{n%10**places:0{places}d}'


def leaf_checks(data):
    atlas = data['trapping/atlas']['groups']
    leaves = data['trapping/leaves']
    require(len(leaves)==47, 'leaf groups')
    counts = [0,0,0,0]
    stop = Q(0)
    minima = {}
    for g,group in enumerate(leaves):
        meta = atlas[g]
        a,b = map(Q,meta['x'])
        v0,v1 = meta['speeds']
        bins = 4 if g<22 else 8
        cursor = Q(0)
        for row in group:
            require(len(row)==22, 'record')
            j,n,(labels,cells,steps) = row[:3]
            key = g,j,n
            require(0<=j<n<=512 and n%bins==0 and n%meta['patches']==0
                    and Q(j,n)==cursor, key)
            start,cursor = cursor,Q(j+1,n)
            # Each closed leaf lies in a single bin and a single polynomial patch.
            for parts in (bins,meta['patches']):
                require(cursor*parts <= (start*parts)//1+1,key)
            used,retries,E,alpha,gap,S,H,q,s,smax,jlo,jhi,vlo,vhi,qlo,qhi = row[3:19]
            require(labels in (4096,8192,16384,32768) and cells in (2048,3072,4096)
                    and 0 < used <= steps <= 2304 and steps%64==0
                    and used%1==retries%1==0 and retries>=0, key)
            require(E>0 and 0 < alpha < Q('.106075') and gap>Q('1.17e-6')
                    and Q('.002121') < S <= s <= smax and H>Q('.04633')
                    and 0 < q < Q('7.187') and -q<=qlo<=qhi<=q
                    and jlo<=jhi<-Q('1e-6') and vlo<=vhi, key)
            stop = max(stop,Q(57,1000)*used/steps)
            for k,x in enumerate((1,used,used*(cells+1),retries)):
                counts[k] += int(x)
            beta = max(v0+(v1-v0)*t for t in (start,cursor))/CLOCK
            D = E*attenuation(Q(240,500)+meta['N']*beta/500)
            rad2 = s*D*D
            B = ETA/(MU*EPS*(a+(b-a)*cursor))
            require(D>Q('.01107995') and rad2>Q('.00340118')**2 and B>1,key)
            for name,value in (('restart',D),('radius squared',rad2)):
                if name not in minima or minima[name][0]>value:
                    minima[name] = value,key
            for exponent,target in POWERS:
                # Square first and clear the denominator of the exponent.
                # Reducing the resulting fraction gives powers 100 and 230.
                z = 2*exponent
                ratio = (rad2/(2*target)**2)**z.denominator * B**z.numerator
                require(ratio>1, (key,'mass',target))
                if exponent not in minima or minima[exponent][0]>ratio:
                    minima[exponent] = ratio,key
        require(cursor==1,('missing leaf',g))
    require(counts==[994,786353,2745951153,55340993] and stop==Q(13737,256000),
            (counts,stop))
    print(f'{counts[0]} leaves. Latest witness {stop}.')
    D,gD = minima['restart']
    r2,gR = minima['radius squared']
    print('Restart >=',decimal_floor(D),'at',gD,'and radius >=',
          decimal_floor(Q(isqrt((r2*10**24)//1),10**12)),'at',gR)
    for exponent,target in POWERS:
        power = 2*(2*exponent).denominator
        ratio, index = minima[exponent]
        print(f'Exponent {exponent}, coefficient > {target}. Minimum power-{power} ratio >=',
              decimal_floor(ratio),'at',index)


def density_integral(field):
    """Exact integral of the right time face on 0 <= y <= 1."""
    return sum(Q(row[k],1-k*k) for row in field for k in range(0,len(row),2))/(1<<104)


def bernstein(samples):
    """Coefficients on [0,1] of the interpolant at i/8, by Newton differences."""
    require(len(samples)==9, 'degree-eight patch')
    coef = [Q(0)]*9
    basis = [Q(1)]
    differences = list(samples)
    for k in range(9):
        for j,value in enumerate(basis):
            coef[j] += differences[0]*value
        differences = [b-a for a,b in zip(differences,differences[1:])]
        # binom(8t,k+1) = binom(8t,k) * (8t-k)/(k+1)
        basis = [(8*a-k*b)/(k+1) for a,b in zip([Q(0)]+basis,basis+[Q(0)])]
    for i,y in enumerate(samples):
        require(sum(c*Q(i,8)**j for j,c in enumerate(coef))==y,'density interpolation')
    return [sum(coef[j]*comb(i,j)/comb(8,j) for j in range(i+1)) for i in range(9)]


def split(control,t):
    """Both closed control polygons at a de Casteljau split."""
    require(0<=t<=1,'split parameter')
    left,right = [],[]
    while control:
        left.append(control[0])
        right.append(control[-1])
        control = [(1-t)*a+t*b for a,b in zip(control,control[1:])]
    return left,right[::-1]


def density_checks(faces,leaves):
    ratios = []
    for g,(samples,rows) in enumerate(zip(faces,leaves,strict=True)):
        pieces = (len(samples)-1)//8
        require(pieces in (1,2) and len(samples)==8*pieces+1,'patch nodes')
        full = [bernstein(samples[8*k:8*k+9]) for k in range(pieces)]
        for row in rows:
            j,n = row[:2]
            patch = j*pieces//n
            a,b = Q(j*pieces,n)-patch,Q((j+1)*pieces,n)-patch
            require(0<=a<b<=1,'leaf in one patch')
            prefix,_ = split(full[patch],b)
            _,local = split(prefix,a/b)
            # The signed paths bound |log(L/Lp)| by .000277 on the
            # entire face. exp(-z) >= 1-z. Compare to the solver's E.
            ratio = min(local)*(1-Q('.000277'))/row[5]
            ratios.append((ratio,(g,j,n)))
    require(len(ratios)==994, 'density coverage')
    ratio,key = min(ratios)
    print('Independent density / recorded lower bound >=',decimal_floor(ratio),'at',key)
    require(ratio>1,('density',key))


def terminal(data,clock):
    """Check all 575 compressed terminal packets directly against the atlas."""
    faces = []
    for g,meta in enumerate(data['trapping/atlas']['groups']):
        group = []
        for j,digest in enumerate(meta['face_sha256']):
            pieces = meta['patches']
            label = str(j//pieces) if j%pieces==0 else f'{j}_2'
            path = clock/str(g)/label/f"{meta['N']-1:04d}.gz"
            packet = path.read_bytes()
            require(sha256(packet).hexdigest()==digest,path)
            field = json.loads(gzip.decompress(packet))[0]
            require(1<=len(field)<=17 and all(len(row)<=193 and
                    all(type(x) is int for x in row) for row in field),path)
            group.append(density_integral(field))
        faces.append(group)
    print('575 compressed terminal packets match the signed atlas.')
    density_checks(faces,data['trapping/leaves'])


def raw_faces(data,stage):
    """Bind the signed terminal charts, node hashes and trapping face data."""
    pins = data['flow/receipt']['sha256']
    folder = stage.resolve()
    raw = folder.parent.parent
    nodes = {}
    for line in checked(folder,'build1/nodes.ndjson',pins).splitlines():
        name,step,num,den,digest,*_ = json.loads(line)
        if name.startswith('stage4-clock/'):
            require(name not in nodes,name)
            nodes[name] = step,Q(num,den),digest
    extend = {}
    for line in checked(folder,'extend/extension.ndjson',pins).splitlines():
        name,hashes,_,_ = json.loads(line)
        if name[0]=='p' and name[1].isdigit():
            require(name not in extend,name)
            extend[name] = hashes
    total = 0
    for group in data['trapping/atlas']['groups']:
        g = group['group']
        sub = f'stage4-clock/{g}'
        N = group['N']
        require(sorted(int(p.stem) for p in (raw/sub/'0').glob('*.gz'))==list(range(N)),sub)
        left,right = group['speeds']
        pieces = 1
        for k in range(N):
            cut = (f'p{g}.1:{k}' in extend)
            require(cut or pieces==1, (g,k,'rejoined patch'))
            pieces = 1+int(cut)
            ids = []
            for j in range(8*pieces+1):
                loc = Q(j,8*pieces)
                label = str(j//pieces) if j%pieces==0 else f'{j}_2'
                path = f'{sub}/{label}/{k:04d}.gz'
                step,speed,digest = nodes.pop(path)
                require(step==500 and speed==(left+(right-left)*loc)/CLOCK,path)
                ids.append(digest)
                if k != N-1:
                    continue
                require(pieces==group['patches'], (g,'final patches'))
                payload = (raw/path).read_bytes()
                require(sha256(payload).hexdigest()==group['face_sha256'][j],path)
                body = gzip.decompress(payload)
                require(sha256(body).hexdigest()==digest,path)
                fields = json.loads(body)
                require(len(fields)==7 and all(1<=len(tensor)<=17
                        and all(len(row)<=193 and all(type(x) is int for x in row)
                                for row in tensor) for tensor in fields[:2]),path)
                if j in (0,8*pieces):
                    # L_time and L_y at the central time and the axis. The
                    # affine endpoint speed proposals identify the clock.
                    L = fields[0]
                    lt = sum(L[1][::2])-sum(L[1][1::2])
                    ly = sum(2*i*i*(1 if i%2 else -1)*u for i,u in enumerate(L[0]))
                    proposed = Q(1000*CLOCK*lt,ly)
                    require(abs(proposed-speed*CLOCK)<Q(1,1000),path)
                total += 1
            for part in range(pieces):
                key = f'p{g}.{part}:{k}'
                require(extend.pop(key)==ids[8*part:8*part+9],key)
    require(total==575 and not nodes and not extend, 'raw clock coverage')
    print('575 compressed terminal packets match the atlas and the signed flow.')
    print('All positive suffix patch orders, affine speeds and extension digests match.')
    terminal(data,raw/'stage4-clock')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    extra = parser.add_mutually_exclusive_group()
    extra.add_argument('--stage4',type=Path,help='fresh TMP/new-review/stage4 working directory')
    extra.add_argument('--clock',type=Path,help='raw TMP/stage4-clock directory')
    args = parser.parse_args()
    data = inputs()
    paths(data)
    leaf_checks(data)
    if args.stage4 is not None:
        raw_faces(data,args.stage4)
    if args.clock is not None:
        terminal(data,args.clock)
    print('PASS conditional on the supplied continuum enclosures and spectral inputs.')


if __name__ == '__main__':
    main()
