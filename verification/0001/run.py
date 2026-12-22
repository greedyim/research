from itertools import combinations
from probe import graph, components, trial, adaptive
from clique_bfs import oracle, brute_pieces
from exhaustive7 import representatives
from random import Random
def norm(sets):return sorted(tuple(sorted(s)) for s in sets)
rng=Random(467)
case=probe=0
print("n, cumulative adaptive cases, cumulative probes",flush=True)
for n in range(1,8):
    for edges in representatives(n):
        for root in range(n):
            p=list(range(n))
            p[0],p[root]=p[root],p[0]
            e=[(p[u],p[v]) for u,v in edges]
            rng.shuffle(e)
            g=graph(n,e)
            case+=1
            want=sorted(oracle(g,n))
            got,b=adaptive(g)
            assert norm(got)==want and norm(b)==sorted(brute_pieces(g,n)),(e,got,want)
            if len(list(components(g)))==1:
                for h in range(2,n-1):
                    sample=trial(g,h)
                    probe+=1
                    if sample is not None:
                        assert len(set(sample))==h and all(u in g[v] for u,v in combinations(sample,2))
                    else:
                        assert all(len(s)<h for s in want), (g,sample,h,want)
    print(n,case,probe,flush=True)
from clique_bfs import decomposition
# Construct a guaranteed clique cutset. The two cliques' external
# neighbours can be distributed over many vertices in each full side.
for i in range(800):
    t=rng.randint(2,14)
    edges=set(combinations(range(t),2))
    n=t
    for side in range(rng.randint(2,4)):
        a=n
        n+=rng.randint(2,18)
        edges.update((j,j+1) for j in range(a,n-1))
        edges.update((j,rng.randrange(a,n)) for j in range(t))
        p=rng.random()*.45
        edges.update((u,v) for u,v in combinations(list(range(t))+list(range(a,n)),2) if rng.random()<p)
    perm=list(range(n))
    rng.shuffle(perm)
    ee=[(perm[a],perm[b]) for a,b in sorted(edges)]
    rng.shuffle(ee)
    g=graph(n,ee)
    h=rng.randint(2,t)
    sample=trial(g,h)
    assert sample is not None and len(set(sample))==h and all(u in g[v] for u,v in combinations(sample,2))
    got,b=adaptive(g)
    assert tuple(sorted(perm[:t])) in got
    full,atoms=decomposition(g,n)
    assert norm(got)==norm(full) and norm(b)==norm(atoms)
print("800 planted examples passed with the original bounded algorithm as cross-check.")
