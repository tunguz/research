"""Small exact audit of the receipts. The large enclosures require rebuild.py."""
from fractions import Fraction as F
import csv
from math import ceil
import json

from rebuild import HERE, ROOT, TABLE, SOURCES, RECORDS, digest

PIN = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
WIDTHS = [49,16,16,17,16,16]
BANDS = [[0,49],[49,65],[65,81],[0,17],[17,33],[33,49]]


def read(path):
    return json.loads((HERE/path).read_text())


def check(c, name):
    if not c:
        raise ValueError(name)


def ledger(path, n, size):
    rows=[json.loads(t) for t in (HERE/path).read_text().splitlines()]
    check(len(rows)==n and all(len(r)==size and r[0]==j and
        all(type(v) is int and v>=0 for v in r) for j,r in enumerate(rows)),path)
    return rows


def high_check(high):
    check(high['reference_sha256']==PIN and high['rectangles']==4096*2048 and
          (high['phase_cells'],high['radial_cells'])==(4096,2048),'high mesh')
    for name,val in high['sha256'].items():
        check(digest(HERE/'high'/name)==val,'high ledger')
    with (HERE/'high/phase.csv').open() as file:
        rows=list(csv.DictReader(file))
    check([int(r['phase']) for r in rows]==list(range(4096)),'phase order')
    targets=dict(NQ='.085351774',L2_to_H='140.849448102',H_to_H='172.504639202',
                 signed_high='.011927694',clock_floor='.247096914',J_floor='.352452295')
    for key,v in targets.items():
        a=[F(row[key]) for row in rows]
        maximum=not key.endswith('_floor')
        bound=(max if maximum else min)(a)
        check(bound==F(high['bounds'][key]) and high['zero_based_extremal_phase'][key]==a.index(bound),key)
        check(bound<F(v) if maximum else bound>F(v),key)
    p=read('high/profile.json')
    check(p==[ceil(10**6*max(F(t['NQ']) for t in rows[i:i+4]))
              for i in range(0,4096,4)],'high profile')
    check(F(high['dilation_gap_floor'])>F('.05153218833258'),'dilation')


def dominates(x,q):
    return x>=0 and x*x>=q>=0


def source_check(space,time):
    ray=read('rays/certificate.json')
    ctl=read('rays/control.json')
    check(ray['table']==ctl['table']==PIN and ray['sha256']==space['rays']==ctl['sha256']
          and ctl['derivative_checks']==24576 and ctl['scalar_checks']==2048,'rays')
    check(space['units']==2**368 and space['bands_exclusive']==BANDS
          and space['columns']==82944 and space['knots']==1024,'dimensions')
    check(digest(HERE/'space/knots.jsonl')==space['sha256']['knots.jsonl'],'spatial log')
    rows=ledger('space/knots.jsonl',1024,11)
    costs=[space['error'],*space['bands'],*space['splits']]
    for i,vals in enumerate(list(zip(*rows))[1:]):
        check(F(max(vals),2**368)==F(costs[i]) and vals.index(max(vals))==space['argmax'][i],'knot maxima')
    check(time['inputs']==dict(certificate=digest(HERE/'space/certificate.json'),
              spatial=space['sha256']['spatial.npy'],proposal=space['sha256']['spatial.npy'],
              spatial_tail=space['sha256']['spatial_tail.npy']),'time interface')
    strip=time['strip']
    check(strip['input_sha256']==PIN and strip['K']==194 and F(strip['radius'])==F(3,5),'strip')
    check(F(strip['source']['M'])<F('1.243e29') and F(strip['correction'])<F('5.116e-51'),'source')
    b=F(strip['fourier_error'])
    check(0<b<F('8.481e-22'),'Fourier')
    check(time['shape']==[2048,6,81,81] and digest(HERE/'time/rows.json')==time['rows_sha256'],'panels')
    records=read('time/rows.json')
    check(len(records)==1024 and all(len(t['panels'])==2 and len(t['Q2'])==6 for t in records),'count')
    a=F(space['error'])
    bounds=time['bounds']
    check(a==F(bounds['packet_at_knots']) and a<F('3038150098874776316568e-36'),'packet')
    r,f,d,low,beta=map(F,(bounds[k] for k in ('low_knot_residual','floor','B6','low_error','polynomial_norm')))
    U=2**42
    check(dominates(r*U*2**40,max(t['low_residual'] for t in records)),'low difference')
    check(dominates(f*U*3840,max(p[0] for t in records for p in t['panels'])),'Newton')
    check(dominates(beta*U*10,max(p[1] for t in records for p in t['panels'])),'Bernstein')
    def den(j):
        return 1-F(194*44,7*1024)**2*(F(1,4)+F(j,12))/2
    e=a+b+r
    check(dominates((d*den(6)-64*e)*U,max(t['P6'] for t in records)),'sixth derivative')
    check(b+F(225,64*720)*d+F(89,64)*e+f<=low<F('1.979175e-10'),'projected error')
    limits=['394994827144e-18','131681778653015e-18','13717132509126672e-18',
            '2.333673e-10','1.430078e-9','3.949865e-7']
    for i,(row,w,v) in enumerate(zip(bounds['bands'],WIDTHS,limits,strict=True)):
        check([row['first'],row['last']+1]==BANDS[i] and row['knot']==space['bands'][i],'band')
        # Verify t >= sqrt(m)+4 sqrt(176w) by two exact squarings.
        t=(F(row['B2'])*den(2)-4*(a+b))*U
        m=max(r['Q2'][i] for r in records)
        y=16*176*w
        check(t>=0 and dominates(t*t-m-y,4*m*y),'second derivative')
        q=F(row['Q'])
        check(q>=F(row['knot'])+2*b+F(row['B2'])/8,'high projection')
        check(dominates(F(row['error']),q*q+low*low) and F(row['error'])<F(v),'full band')


def block_check(time,gram,transfer):
    check(gram['temporal_sha256']==time['temporal_sha256']==transfer['temporal']
          and gram['reference']==PIN and gram['blocks_sha256']==transfer['fresh'],'ODE inputs')
    check(digest(HERE/'gram/panels.jsonl')==gram['ledger_sha256'],'ODE log')
    rows=ledger('gram/panels.jsonl',2048,4)
    check(gram['maxima']==[max(x) for x in list(zip(*rows))[1:]] and gram['fixed']==192,'ODE maxima')
    check(max(gram['maxima'][:2])<F('4.41e-52')*2**192 and
          gram['maxima'][2]<F('45.796')*2**192,'ODE errors')
    r=transfer['records']
    check(len(r)==gram['blocks']==256 and gram['panels']==2048,'block count')
    check(all(t['methods']==['zero']*4+['dominant'] and len(t['causal'])==6 for t in r),'PSD')
    check(min(t['transition'] for t in r)==transfer['min_transition_margin']>0 and
          min(min(t['causal']) for t in r)==transfer['min_causal_margin']>0,'costs')
    check([sum(z) for z in zip(*(t['outside'] for t in r),strict=True)]==transfer['outside'],'outside')


def printed_check(time):
    disc=read('time/disc.json')
    check(disc['input_sha256']==PIN and F(disc['eta'])==F(1,1000) and F(disc['radius'])==F(3,5),'paper disk')
    v={k:F(x) for k,x in disc['bounds'].items()}
    check(v['H_min']>F('.47205') and v['c_min']>F('.23866') and
          v['negI']<F('.889') and v['posI']<F('1.64') and v['Pg']<F('10.157')
          and v['G']<44155 and v['M']<F('1.454e29') and v['correction']<F('5.985e-52')
          and v['error']<F('9.921e-22'),'paper disk bounds')
    mid=read('gram/midpoint.json')
    check(mid['reference']==PIN and mid['temporal_sha256']==time['temporal_sha256']
          and mid['units']==192 and len(mid['rows'])==2048,'paper midpoint inputs')
    check(all(t[0]==i and len(t)==3 and min(t[1:])>0 for i,t in enumerate(mid['rows'])),'midpoint coverage')
    a=[max((t[k],t[0]) for t in mid['rows']) for k in (1,2)]
    check([x for x,_ in a]==mid['maxima'] and [i for _,i in a]==[1234,1235],'midpoint maxima')
    gap=6950*2**52-max(mid['maxima'])
    check(gap>0 and 6950*10**39<5*2**140,'midpoint budget')
    return gap


def report():
    rec=read('receipt.json')
    names=[*RECORDS,'block_transfer.json','transfer.json']
    check(not rec['differences'] and rec['inputs']=={str(TABLE):digest(ROOT/TABLE)},'cold input')
    check(rec['sources']=={f:digest(HERE/f) for f in SOURCES},'source pins')
    check(rec['regenerated']=={f:digest(HERE/f) for f in names},'record pins')
    high,space,time,gram=[read(k+'/certificate.json') for k in ('high','space','time','gram')]
    transfer=read('transfer.json')
    block=read('block_transfer.json')
    check(transfer['same_temporal'] and transfer['previous']['temporal.npy']==time['temporal_sha256']
          and F(transfer['transferred_error'])<F('3038150098874776316568e-36'),'transfer')
    high_check(high)
    source_check(space,time)
    block_check(time,gram,block)
    gap=printed_check(time)
    costs=time['bounds']
    links=['receipt.json','time/disc.py','time/disc.json','gram/midpoint.py','gram/midpoint.json',
           'compare_samples.py','compare_blocks.py','rebuild.py','verify.py']
    return dict(status='PASS_CONDITIONAL',scope='Stage 2B high input, continuous source, panel and block enclosures',
                assumptions=['RT existence, parity, weighted and scalar correction at most 2^-277',
                             'fixed-clock optical identities and anchored Hilbert-space model',
                             'Python, NumPy, python-flint and FLINT/Arb arithmetic and serialization'],
                reference_decompressed=PIN,sha256={p:digest(HERE/p) for p in links},
                coverage=dict(high_rectangles=high['rectangles'],knots=space['knots'],columns=space['columns'],
                              source_coefficients=2048*6*81**2,panels=gram['panels'],blocks=gram['blocks'],
                              transition_entries=block['transitions'],gram_entries=block['gram_entries'],
                              causal_costs=block['causal_costs']),
                high=high['bounds'],dilation_gap_floor=high['dilation_gap_floor'],
                packet_error=space['error'],low_error=costs['low_error'],
                bands=costs['bands'],temporal_sha256=time['temporal_sha256'],
                midpoint_margin_units_2m192=gap,upper_gram_witnesses=block['methods'],
                shifted_entry_tests=block['outside'],cold_record_count=len(rec['regenerated']))


def verify():
    check(report()==read('certificate.json'),'summary certificate')
    print('PASS_CONDITIONAL record hashes, exact ledger arithmetic and interfaces')


if __name__=='__main__':
    verify()
