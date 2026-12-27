"""Recompute the independent trapping proof with the newly discovered terminal stencils."""
from atlas import HERE,RAW,groups,terminal,check,dump
from pathlib import Path
from hashlib import sha256
import gzip,json,argparse,sys

TRAP=HERE.parent/'trapping-independent'
sys.path.insert(0,str(TRAP))
import derive as trap


def setup(raw,atlas):
    records=[]
    nodes={}
    for a in atlas:
        parts=1+int(a['split']<a['n'])
        hashes=[]
        for j in range(parts*8+1):
            p=trap.raw.packet(raw/'stage4-clock',a['g'],a['n'],parts,j)
            blob=p.read_bytes()
            hashes.append(sha256(blob).hexdigest())
            nodes[str(p.relative_to(raw))]=[sha256(gzip.decompress(blob)).hexdigest()]
        records.append(dict(group=a['g'],x=a['x'],N=a['n'],patches=parts,
                            speeds=a['speeds'],face_sha256=hashes))
    return records,terminal(atlas,nodes)


def run(out,raw,jobs):
    out.mkdir(parents=True,exist_ok=False)
    atlas=groups(raw)
    records,identity=setup(raw,atlas)
    check(trap.raw.LOG_TUBE==trap.Q('.000277') and trap.raw.M_TUBE==trap.Q('.000262'),
          'trapping interface')
    check(trap.MU==trap.Q('100.154') and trap.THETA==trap.Q(43,115) and
          trap.ETA==1-trap.Q('1.12e-15') and trap.EPS==trap.Q('.0000151') and
          trap.FLOOR==trap.Q('.030') and trap.RADIUS==trap.Q('.004'),'scale interface')
    binary=trap.build(out,'clang++')
    rows=trap.run_grid(binary,raw/'stage4-clock',records,jobs)
    trap.verify_cover(rows,records)
    for r in rows:
        trap.put_phase(r,records,r['g'],r['j'],r['d'])
    result=trap.report(rows,identity)
    data=b''.join((json.dumps(r,sort_keys=True,separators=(',',':'))+'\n').encode() for r in rows)
    (out/'leaves.jsonl.gz').write_bytes(gzip.compress(data,mtime=0))
    result['leaves_sha256']=sha256(data).hexdigest()
    dump(out/'certificate.json',result)
    print(result['result'],result['leaves'],result['lower']['r_A_over_R_n'],
          result['lower']['mass_coefficient'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=16)
    p.add_argument('--raw',type=Path,default=RAW)
    a=p.parse_args()
    run(a.out,a.raw,a.jobs)
