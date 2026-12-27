"""Independent geometry of the critical echo from the selected equation and sharp injectivity."""
import argparse,json,lzma
from hashlib import sha256
from echo import compute,FILE,HOME,demand
from tensors import identities


def run(table=FILE):
    data=compute(lzma.decompress(table.read_bytes()))
    checked=identities()
    return dict(status='PASS_GIVEN_SELECTED_BALL_AND_SHARP_INJECTIVITY',
                premises=['selected gauged equations in the stated joint ball',
                          'trivial sharp kernel after a strict analytic width loss'],
                **data,symbolic_equalities=checked,
                sha256={k:sha256((HOME/k).read_bytes()).hexdigest()
                         for k in ['echo.py','tensors.py','verify_geometry.py']})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    result=run()
    text=json.dumps(result,indent=2)+'\n'
    dest=HOME/'certificate.json'
    if parser.parse_args().write:
        dest.write_text(text)
    demand(dest.read_bytes()==text.encode(),'changed geometry')
    print(result['status'],len(result['symbolic_equalities']),'symbolic checks')
    print('cone speed',result['clock'],'frame floor',result['frame_lower'])
