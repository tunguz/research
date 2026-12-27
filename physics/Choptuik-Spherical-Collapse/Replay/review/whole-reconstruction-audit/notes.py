"""Run the four standalone checks in the audit notes with assertions enabled."""
from hashlib import sha256
from pathlib import Path
import subprocess,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PINS={
    'global':'5f7f26acfad4d58d8e295c24c8fe4ab433264b0ee851cad046cefd8ed20a5bcb',
    'linear':'e83431575aace81a9664f18220788925bc4e08c48ada131041a1272a43489043',
    'retention':'f1db0943dade2dc4663e3e8ca2ba48e926d76bcdbcf795d01a3ed2447e2bb18f'
}


def read(name):
    raw=(HERE/(name+'.md')).read_bytes()
    if sha256(raw).hexdigest()!=PINS[name]:
        raise ValueError('inspect changed note '+name)
    return raw.decode()


def run(code,*args):
    subprocess.run([sys.executable,'-E','-B','-',*args],check=True,input=code,text=True,cwd=ROOT)


if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()/'return/output'
    for name,fence in [('linear','~~~'),('global','\x60'*3)]:
        run(read(name).split(fence+'python\n')[1].split(fence)[0])
    radii,derivatives=read('retention').split("<<'PY'\n")[1:]
    run(radii.split('\nPY\n')[0],out)
    run(derivatives.split('\nPY\n')[0])
    print('PASS four embedded checks')
