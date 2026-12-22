"""Independent pair-separation oracle, no production code or full-component criterion."""
from itertools import combinations

def ids(s):
    while s:
        yield (s&-s).bit_length()-1
        s &= s-1

def reach(rows,i,mask):
    done=0
    work=(1<<i)
    while work:
        done |= work
        nxt=0
        for j in ids(work):
            nxt |= rows[j]
        work=nxt & mask & ~done
    return done

def truth(g):
    n=len(g)
    rows=[sum(1<<v for v in vs) for vs in g]
    allv=(1<<n)-1
    initial=[reach(rows,i,allv) for i in range(n)]
    together=initial.copy()
    minimal=set()
    out={}
    # Enumerate all cliques by extension. Test minimality for a pair by
    # restoring EACH deleted vertex and recomputing reachability.
    candidates=[(0,allv)]
    for k in range(1,n-1):
        nxt=[]
        for base,allowed in candidates:
            for v in ids(allowed):
                s=base|(1<<v)
                nxt.append((s,allowed & rows[v] & ~((2<<v)-1)))
                live=allv^s
                for x in ids(live):
                    same=reach(rows,x,live)
                    diff=initial[x]&live&~same
                    together[x]&=~diff
                    if diff and s not in minimal:
                        for j in ids(s):
                            diff &= reach(rows,x,live|(1<<j))
                            if not diff:break
                        if diff:minimal.add(s)
        candidates=nxt
        # Compute maximal pairwise compatible sets with a pivoting recursion.
        bags=[]
        def grow(r,p,x):
            if not p:
                if not x:bags.append(r)
                return
            u=next(ids(p|x))
            for v in ids(p&(~together[u]|(1<<u))):
                b=1<<v; p^=b
                grow(r|b,p&together[v],x&together[v])
                x|=b
        grow(0,allv,0)
        out[k]=(sorted(minimal),sorted(bags))
    return out,initial[0]==allv

def read(mask):
    g=[[] for _ in range(8)]
    for j in range(1,8):
        for i in range(j):
            if mask&1:g[i].append(j);g[j].append(i)
            mask>>=1
    return g

def shuffle(g,root,rng):
    n=len(g)
    p=list(range(n));rng.shuffle(p)
    i=p.index(root);p[i],p[0]=p[0],p[i]
    inv=[0]*n
    for i,j in enumerate(p):inv[j]=i
    a=[[inv[v] for v in g[u]] for u in p]
    for x in a:rng.shuffle(x)
    return a,p

def norm(pair,p):
    return tuple(sorted(sum(1<<p[y] for y in a) for a in seq) for seq in pair)
