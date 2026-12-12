"""Lift a checked phase contradiction to larger outcome lists."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"round44"))
import phases
from loss import indices, require


def lift(record,profile):
    """Return pinned bits and pairs of cells forbidden to be jointly positive.

    Old slots map to the same local positions in each expanded setting.
    The conjunction describes a forbidden partial support.
    """
    m,proof=record["mask"],record["certificate"]
    pins=phases.verify(m,proof)
    old=[indices(m[k]) for k in ("alice","bob")]
    new=list(map(indices,profile))
    require(len(new)==2 and all(len(a)==len(b) and all(len(x)<=len(y)
            for x,y in zip(a,b)) for a,b in zip(old,new)), "not an extension")
    image=[[j for g,h in zip(a,b) for j in h[:len(g)]] for a,b in zip(old,new)]
    W=sum(m["bob"])
    fixed={(image[0][i],image[1][j]):int(m["rows"][i][j])
           for i,j in (divmod(k,W) for k in pins)}
    tables=[phases.Table(m,f) for f in (0,1)]
    guards=set()
    for _,(rule,f,i,h,c,d) in proof:
        if rule not in ("match","cancel"):
            continue
        t=tables[f]
        watch={t.col_group[c],t.col_group[d]}
        if rule=="cancel":
            # Use exactly the empty group in Table.equation().
            watch.add(next(y for y,g in enumerate(t.groups) if all(
                t.R[i][j]=="0" or t.R[h][j]=="0" for j in g)))
        for y in watch:
            for j in new[1-f][y][len(t.groups[y]):]:
                guards.add(tuple((j,image[f][k]) if f else (image[f][k],j) for k in (i,h)))
    return fixed,sorted(guards)


def violated(mask,conditions):
    fixed,guards=conditions
    def positive(cell):
        i,j=cell
        return mask["rows"][i][j]=="1"
    return all(positive(c)==v for c,v in fixed.items()) and not any(
        positive(a) and positive(b) for a,b in guards)


def impose(model,conditions):
    fixed,guards=conditions
    E=model.E
    cut=[-E[i][j] if v else E[i][j] for (i,j),v in sorted(fixed.items())]
    for (i,j),(k,l) in guards:
        common=model.new()
        model.add("guard",[-common,E[i][j]])
        model.add("guard",[-common,E[k][l]])
        cut.append(common)
    model.add("reused_phase",cut)
