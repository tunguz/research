"""Check the two- and three-constraint bounds on all one-extra-incidence charts."""
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import verify as joint

spec = spec_from_file_location("round21_strata",joint.HERE.parent/"strata/verify.py")
strata = module_from_spec(spec)
spec.loader.exec_module(strata)

# The tuple names the new perpendicular pair or coplanar triple in census labels.
CAPS = {
    1:{(2,5):17, (0,7):18, (0,5,8):18, (1,5,8):18, (7,8):18, (5,8,11):18},
    2:{(2,7):54, (1,7):54, (4,7):54, (0,7,10):58, (2,7,10):58,
       (3,5,7):58, (3,7,10):58, (9,10):58},
    3:{(1,3):12, (0,1):13, (0,1,10):13, (3,6):12, (3,10):12, (0,12):12, (0,6,10):12, (2,6,10):13},
}


def main():
    joint.specialize(strata.r20)
    raw=strata.r20.CENSUS.read_bytes()
    strata.check(strata.sha256(raw).hexdigest()==strata.r20.CENSUS_HASH,"census digest")
    rows={e["ha_idx"]:e["tris"] for e in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    archive=json.loads((strata.HERE/"certificates.json").read_bytes())
    with TemporaryDirectory() as tmp:
        binary=str(Path(tmp)/"common_marginal")
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",
                        str(joint.HERE/"common_marginal.cpp"),"-o",binary],check=True)

        def check_type(kind):
            seen=set()
            bases=rows[kind]
            for chart in archive[str(kind)]:
                triple=tuple(chart["triple"])
                relation,keys=strata.closure(bases,triple)
                if relation not in CAPS[kind]:
                    continue
                strata.check(relation not in seen,"duplicate profile")
                seen.add(relation)
                data=strata.encode(kind,bases,triple,keys,"original",None,None)
                header,body=data.split("\n",1)
                cap=CAPS[kind][relation]
                data=header.rsplit(" ",1)[0]+f" {cap}\n"+body
                # Two independent constraints at the orthogonal shared pair, three elsewhere.
                mode=["--dual-points"] if kind==3 and relation==(0,1) else []
                checked=subprocess.run([binary,*mode],input=data,text=True,capture_output=True)
                if checked.returncode:
                    raise ValueError((kind,relation,checked.stderr))
                print(f"Type {kind}, {relation}: {checked.stdout.strip()}",flush=True)
            strata.check(seen==set(CAPS[kind]),"missing chart")

        with ThreadPoolExecutor(max_workers=3) as executor:
            list(executor.map(check_type,(1,2,3)))


if __name__=="__main__":
    main()
