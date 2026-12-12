"""Coarsen nested answer supports to preserve an exact support game."""
def collapse(mask):
    sizes=[list(mask[k]) for k in ("alice","bob")]
    origin=[list(range(sum(s))) for s in sizes]
    R=mask['rows']
    while True:
        changes=False
        for side,L in enumerate(sizes):
            keep=[]
            j=0
            remap={}
            for g,n in enumerate(L):
                ids=list(range(j,j+n))
                S={a:set(k for k,v in enumerate(R[a]) if v=='1') for a in ids}
                take=[a for a in ids if not any(S[a]<S[b] or S[a]==S[b] and b<a for b in ids)]
                for a in ids:
                    remap[a]=len(keep)+next(k for k,b in enumerate(take) if S[a]<=S[b])
                if len(take)<n:
                    changes=True
                L[g]=len(take)
                keep.extend(take)
                j+=n
            origin[side]=[remap[v] for v in origin[side]]
            R=[''.join(col) for col in zip(*(R[i] for i in keep))]
        if not changes:
            return dict(alice=sizes[0],bob=sizes[1],rows=R),origin
