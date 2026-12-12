"""Exact maximum clique by greedy-color upper bounds on every descendant."""
def maximum_clique(adj,initial=()):
    best=list(initial)
    nodes=0
    def grow(current,candidates):
        nonlocal best,nodes
        nodes+=1
        order, colors=[],[]
        left=candidates
        color=0
        while left:
            color+=1
            available=left
            while available:
                bit=available & -available
                v=bit.bit_length()-1
                order.append(v)
                colors.append(color)
                left^=bit
                available &= ~bit & ~adj[v]
        for v,c in zip(reversed(order),reversed(colors)):
            if len(current)+c<=len(best):
                return
            new=current+[v]
            if len(new)>len(best): best=new
            subset=candidates & adj[v]
            if subset: grow(new,subset)
            candidates^=1<<v
    grow([], (1<<len(adj))-1)
    return best,nodes

def degree_ordered_clique(adj):
    count=getattr(int,"bit_count",lambda x:bin(x).count("1"))
    order=sorted(range(len(adj)),key=lambda i:-count(adj[i]))
    new=[sum(1<<j for j,w in enumerate(order) if adj[v]>>w&1) for v in order]
    clique,nodes=maximum_clique(new)
    return [order[i] for i in clique],nodes
