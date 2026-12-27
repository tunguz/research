"""Scale the same mass proof to the independent 164-bit local shape stencil."""
from nodes import HERE,TMP,node,init,digest,check
from pathlib import Path
import argparse,os,subprocess,json,multiprocessing as mp

BITS=194


def compile_shape(folder,prefix):
    txt=(HERE/'products.cpp').read_text()
    for name,val in [('p-104','p-164'),('f.size()<193','f.size()<273'),('q-x<=46','q-x<=76'),
                     ('a.v.size()<17','a.v.size()<24'),('R<=1600 && h<140','R<=2300 && h<200')]:
        check(txt.count(name)==1,'parser specification')
        txt=txt.replace(name,val)
    src=folder/'stencil.cpp'
    src.write_text(txt)
    lib=folder/'stencil.so'
    flags=['-std=c++20','-O3','-fPIC','-shared','-DPRECISION='+str(BITS)]
    if prefix:
        root=Path(prefix).resolve()
        flags+=['-isystem',str(root/'include'),'-L'+str(root/'lib'),'-Wl,-rpath,'+str(root/'lib')]
    subprocess.run([os.environ.get('CXX','c++'),*flags,str(src),'-lgmp','-o',str(lib)],check=True)
    return lib


def path(j,i):return f'stage4-shape/lin/{i}/{j:03d}.gz'


def generate(folder,prefix,workers):
    so=compile_shape(folder,prefix)
    jobs=[(path(j,i),250,1,1) for j in range(129) for i in range(-2,3)]
    with mp.get_context('fork').Pool(workers,init,(so.resolve(),)) as pool:
        with (folder/'stencil.ndjson').open('w') as f:
            for k,res in enumerate(pool.imap(node,jobs)):
                f.write(json.dumps(res)+'\n')
                if k%50==0:f.flush();print(k,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('folder',type=Path)
    ap.add_argument('--workers',type=int,default=8)
    ap.add_argument('--gmp',default=os.environ.get('GMP_PREFIX'))
    args=ap.parse_args()
    generate(args.folder,args.gmp,args.workers)
