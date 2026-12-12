"""Exact controls, including a genuinely mixed 3+4+5 profile on each side."""
import importlib.util
import json
from pathlib import Path
from fractions import Fraction as F
from local import filter as local_filter
from loss import require
import phases
import ranks
from transport import lift,violated

ROOT=Path(__file__).resolve().parent
DATA=ROOT.parent/"round43"/"controls"
spec=importlib.util.spec_from_file_location("reference",DATA/"verify.py")
ref=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)


def mixed(shear=True):
    """A complex planar four-ray frame plus the remaining coordinate."""
    U,Z,W,W2=ref.U,ref.Z,ref.W,ref.W2
    A,B=ref.povm()
    extra=[(F(3,16),(U,Z,Z))]+[
        (F(1,48),(U,ref.scale(2,z),Z)) for z in (U,W,W2)]+[(F(1,4),(Z,Z,U))]
    A.append(extra)
    if shear:
        def conditional(v):
            a,b,c=map(ref.conj,v)
            return (ref.total((a,ref.scale(F(1,2),ref.mul(W,b)))),b,c)
        B.append([(p/4,conditional(v)) for p,v in extra])
    else:
        B=[[(p/3,v) for p,v in g] for g in A]
    return A,B


def fixtures():
    for key,fn in [("cabello",ref.cabello),("povm",ref.povm),("shear",mixed),
                   ("scalar",lambda: mixed(False))]:
        m,g=ref.check_decompositions(*fn())
        if key in ("cabello","povm"):
            require(m==json.loads((DATA/(key+".json")).read_bytes()), "reference mismatch")
        else:
            require(m["alice"]==m["bob"]==[3,4,5],"wrong profile")
            require((g[0][1]!=ref.Z)==(key=="shear"),"wrong marginal")
        yield key,m


def guards():
    # Deleting just the final special axis gives a genuine phase contradiction
    # in the smaller profile. Restoring it makes all old pins hold in a
    # physically realized mask, so copying the old clause would be unsound.
    A,B=ref.cabello()
    a,b=mixed(False)
    full,g=ref.check_decompositions(A+a[1:],B+b[1:])
    for f in (0,1):
        sides=[A+a[1:],B+b[1:]]
        sides[f][-1]=sides[f][-1][:-1]
        old=ref.support(*sides)
        proof=phases.discover(old)
        fixed,guards=lift(dict(mask=old,certificate=proof),[full["alice"],full["bob"]])
        require(len(fixed)==17 and len(guards)==1 and violated(full,(fixed,[]))
                and not violated(full,(fixed,guards)),"bad extension control")
        yield full,(fixed,guards)


def test():
    for key,m in fixtures():
        require(phases.discover(m) is None and local_filter.discover(m) is None
                and ranks.discover(m) is None,"false control rejection "+key)
        for side in ("alice","bob"):
            # Coarse-graining two nonproportional effects produces rank two.
            U=m["rows"] if side=="alice" else list(zip(*m["rows"]))
            L=[*U[:-2],tuple(max(a,b) for a,b in zip(*U[-2:]))]
            coarse=dict(m)
            coarse[side]=[*m[side][:-1],m[side][-1]-1]
            coarse["rows"]=["".join(r) for r in (L if side=="alice" else zip(*L))]
            require(ranks.discover(coarse) is None,"false coarse rejection")
    require(len(list(guards()))==2,"missing guard controls")
    print("PASS two guarded extensions")
    print("PASS Cabello, tetrahedral, two complex 3+4+5 controls and eight coarse masks")


if __name__=="__main__":
    test()
