"""All 7-vertex simple graphs up to isomorphism. Standard Python only."""
from itertools import permutations, combinations
from clique_bfs import graph, oracle, brute_pieces, decomposition
from random import Random

def representatives(n):
    if n==1:
        yield ()
        return
    edges=list(combinations(range(n),2))
    code={(u,v):1<<i for i,(u,v) in enumerate(edges)}
    code.update({(v,u):code[u,v] for u,v in edges})
    maps=[[code[p[u],p[v]] for u,v in edges] for p in permutations(range(n))]
    seen=bytearray(1<<len(edges))
    for base in representatives(n-1):
        for mask in range(1<<(n-1)):
            e=base+tuple((i,n-1) for i in range(n-1) if mask>>i&1)
            if seen[sum(code[p] for p in e)]:
                continue
            ix=[edges.index(p) for p in e]
            for perm in maps:
                seen[sum(perm[i] for i in ix)]=1
            yield e
    assert all(seen)

def main():
    count=0
    rng=Random(314159)
    for edges in representatives(7):
        g=graph(7,edges)
        truth=sorted(oracle(g,7))
        parts=[sorted(brute_pieces(g,k)) for k in range(1,6)]
        for root in range(7):
            perm=list(range(7))
            perm[0],perm[root]=perm[root],perm[0]
            es=[(perm[u],perm[v]) for u,v in edges]
            rng.shuffle(es)
            q=graph(7,es)
            for k in range(1,6):
                cuts,bags=decomposition(q,k)
                def norm(sets):
                    return sorted(tuple(sorted(perm[v] for v in s)) for s in sets)
                assert norm(cuts)==[s for s in truth if len(s)<=k], (edges,root,k,cuts)
                assert norm(bags)==parts[k-1], (edges,root,k,bags)
        count+=1
    assert count==1044
    print('7 vertices:',count,'representatives,',count*35,'cases. All passed.')
if __name__=='__main__':
    main()
