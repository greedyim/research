#!/usr/bin/env python3
"""List all nonempty clique minimal separators of size at most k.

A separator is minimal for some pair iff it has at least two full components.
Accepts arbitrary finite simple undirected graphs. The empty separator for
disconnected input is excluded. Disconnected graphs are processed componentwise.
Run: python clique_bfs.py < input.txt
Optional: add --pieces to print the final pieces after all cuts.
Input: n m k followed by m lines u v, vertex IDs 0..n-1. No repeated edges.
Output: one sorted tuple per line. Python 3.9+, no dependencies.
Tests: python clique_bfs.py --test
Time O(k*m + k^2*n) on a word RAM for k >= 1. Recursive reference implementation.
Each active region uses a single BFS root. Deeper components are
contracted to indivisible vertices. The recursion depth is at most k,
so large k can hit Python's recursion limit. This is research code.
The exhaustive test oracle is exponential and is separate from the algorithm.
"""
from itertools import combinations
import random
import sys

def components(g, blocked=()):
    left = [True]*len(g)
    for x in blocked:
        left[x] = False
    for r in range(len(g)):
        if not left[r]:
            continue
        left[r] = False
        q = [r]
        for u in q:
            for v in g[u]:
                if left[v]:
                    left[v] = False
                    q.append(v)
        yield q

def graph(n, edges):
    g = [[] for _ in range(n)]
    for u,v in edges:
        g[u].append(v)
        g[v].append(u)
    return g

def solve(g,names,t):
    """One connected component. All orders 1 through t simultaneously."""
    root=0
    n=len(g)
    if t<=0 or n<3:
        return [],[names]
    t=min(t,n-2)
    dag = [[] for _ in g]
    sizes = [1]*n
    least = list(range(n))
    records = []
    def unite(nodes):
        if len(nodes)==1:
            return nodes[0]
        j = len(dag)
        dag.append(nodes)
        sizes.append(sum(sizes[i] for i in nodes))
        least.append(min(least[i] for i in nodes))
        return j

    # Each tag is a list of external original vertices, or None (forbidden).
    marks=[0]*n
    clock=0
    def combine(parts, extra=()):
        nonlocal clock
        clock+=1
        c=[]
        for a in parts:
            if a is None:
                return None
            for x in a:
                if marks[x]!=clock:
                    marks[x]=clock
                    c.append(x)
                    if len(c)>t:
                        return None
        for x in extra:
            if x<0:
                return None
            if marks[x]!=clock:
                marks[x]=clock
                c.append(x)
                if len(c)>t:
                    return None
        return c

    def pick(q,tags):
        # For a still unresolved S, each active full component X sees
        # only external labels in S. Every internal member of S sees
        # ALL of S outside the region. Thus if X contains a maximum
        # label P, every internal member of S must have label P.
        # Find the first P on a path from a vertex with a label outside P.
        if None in tags:
            return tags.index(None)
        v=max(range(len(q)),key=lambda i:len(tags[i]))
        p=tags[v]
        if len(p)>=t:
            return v
        nonlocal clock
        clock+=1
        for x in p:
            marks[x]=clock
        w=next((i for i,a in enumerate(tags)
                if any(marks[x]!=clock for x in a)),None)
        if w is None:
            # If the target contains v, every other full component
            # is in this region as well. At most one side gets lost.
            return v
        seen=[False]*len(q)
        seen[w]=True
        queue=[w]
        for z in queue:
            if len(tags[z])==len(p) and all(marks[x]==clock for x in tags[z]):
                return z
            for y in q[z]:
                if not seen[y]:
                    seen[y]=True
                    queue.append(y)
        raise AssertionError("disconnected quotient")

    def search(q, ids, tags, nodes, region, budget, first=False):
        if not first:
            total=combine(tags)
            if total:
                records.append((region,total))
        if budget==0 or len(q)==1:
            return
        r=root if first else pick(q,tags)
        d = [-1]*len(q)
        d[r]=0
        order, layers = [r],[[r]]
        for u in order:
            for v in q[u]:
                if d[v]<0:
                    d[v]=d[u]+1
                    if d[v]==len(layers):
                        layers.append([])
                    layers[d[v]].append(v)
                    order.append(v)
        idx = [-1]*len(q)
        deep_tags, deep_nodes = [],[]
        for i in range(len(layers)-1,0,-1):
            layer=layers[i]
            h=len(layer)
            child=[[] for _ in range(h+len(deep_tags))]
            newids=[ids[v] for v in layer]+[-1]*len(deep_tags)
            # Old labels are inherited by the contraction. New labels
            # at level i become internal again at level i-1.
            old=[tags[v] for v in layer]+deep_tags
            labels=old[:]
            bags=[nodes[v] for v in layer]+deep_nodes
            for p,v in enumerate(layer):
                idx[v]=p
            for p,v in enumerate(layer):
                extra=[]
                for w in q[v]:
                    if d[w]<i:
                        extra.append(ids[w])
                    elif d[w]==i:
                        child[p].append(idx[w])
                    else:
                        j=h+idx[w]
                        child[p].append(j)
                        child[j].append(p)
                labels[p]=combine((old[p],),extra)
            deep_tags, deep_nodes = [],[]
            local=[-1]*len(child)
            for cc in components(child):
                inherited=combine(old[v] for v in cc)
                for j,v in enumerate(cc):
                    local[v]=j
                    if v<h:
                        idx[layer[v]]=len(deep_tags)
                subnodes=[bags[v] for v in cc]
                union=unite(subnodes)
                deep_tags.append(inherited)
                deep_nodes.append(union)
                small=[[local[w] for w in child[v]] for v in cc]
                search(small,[newids[v] for v in cc],
                       [labels[v] for v in cc],subnodes,union,budget-1)
    search(g,list(range(n)),[[] for _ in g],list(range(n)),None,t,True)
    if not records:
        return [],[names]

    def counting(items,key):
        bins=[[] for _ in range(n+1)]
        for rec in items:
            bins[key(rec)].append(rec)
        return [e for b in bins for e in b]

    # All regions are laminar. Test each distinct region only once.
    records=counting(counting(records,lambda e:sizes[e[0]]),lambda e:least[e[0]])
    unique=[]
    last=None
    for a,s in records:
        key=(least[a],sizes[a])
        if key!=last:
            unique.append((a,tuple(sorted(s))))
            last=key
    queries=[[] for _ in g]
    valid=[True]*len(unique)
    for j,(_,s) in enumerate(unique):
        for u,v in combinations(s,2):
            queries[u].append((v,j))
    stamp=[-1]*n
    for u in range(n):
        for v in g[u]:
            stamp[v]=u
        for v,j in queries[u]:
            if stamp[v]!=u:
                valid[j]=False
    sets=[(None,())]+[rec for rec,ok in zip(unique,valid) if ok]
    # Propagate the smallest selected region to each original vertex.
    weight=[n+1]+[sizes[a] for a,s in sets[1:]]
    best=[0]*len(dag)
    for j,(a,s) in enumerate(sets[1:],1):
        best[a]=j
    for a in reversed(range(len(dag))):
        j=best[a]
        if j:
            for b in dag[a]:
                if weight[j]<weight[best[b]]:
                    best[b]=j
    owner=best[:n]
    bags=[list(s) for a,s in sets]
    for u,j in enumerate(owner):
        bags[j].append(u)
    # Disjoint selected regions are anticomplete. Each child touches
    # its parent's own vertices, hence its deepest boundary owner is parent.
    drop=[False]*len(sets)
    cuts=[]
    for j,(a,s) in enumerate(sets[1:],1):
        parent=min((owner[x] for x in s),key=weight.__getitem__)
        assert weight[parent]>weight[j]
        assert len(bags[parent])>=len(s)
        # If an upper bag is contained in a child, contract ONE such edge.
        if not drop[parent] and len(bags[parent])==len(s):
            drop[parent]=True
        else:
            cuts.append(s)
    for i in reversed(range(t)):
        cuts=counting(cuts,lambda s:s[i]+1 if i<len(s) else 0)
    result=[tuple(sorted(names[v] for v in s)) for j,s in enumerate(cuts)
            if j==0 or s!=cuts[j-1]]
    return result,[[names[v] for v in b] for j,b in enumerate(bags) if not drop[j]]

def decomposition(g,k):
    """Return separators and maximal pieces (lists of original vertex IDs)."""
    finished=[]
    ans=[]
    idx=[-1]*len(g)
    for cc in components(g):
        for j,v in enumerate(cc):
            idx[v]=j
        sub=[[idx[w] for w in g[v]] for v in cc]
        cuts,bags=solve(sub,cc,k)
        ans.extend(cuts)
        finished.extend(bags)
    return ans,finished

def minimal_clique_separators(g,k):
    return decomposition(g,k)[0]

def oracle(g,k):
    # A separator is minimal for a pair iff at least two components
    # of its deletion have that exact external neighborhood.
    n=len(g)
    for t in range(1,min(k,n-2)+1):
        for s in combinations(range(n),t):
            if not all(v in g[u] for u,v in combinations(s,2)):
                continue
            full=0
            for cc in components(g,s):
                if all(any(x in g[v] for v in cc) for x in s):
                    full+=1
            if full>=2:
                yield s

def brute_pieces(g,k):
    # Independent exponential check. Recursively split at any clique cutset.
    def visit(vs):
        for t in range(1,min(k,len(vs)-2)+1):
            for s in combinations(vs,t):
                if all(v in g[u] for u,v in combinations(s,2)):
                    rest=set(range(len(g))).difference(vs).union(s)
                    parts=list(components(g,rest))
                    if len(parts)>1:
                        for c in parts:
                            yield from visit(c+list(s))
                        return
        yield tuple(sorted(vs))
    for cc in components(g):
        yield from visit(cc)

def test():
    def check(g,k):
        listed,bags=decomposition(g,k)
        got=sorted(listed)
        want=sorted(oracle(g,k))
        if got!=want:
            raise AssertionError((g,k,got,want))
        pieces=sorted(tuple(sorted(b)) for b in bags)
        truth=sorted(brute_pieces(g,k))
        if pieces!=truth:
            raise AssertionError((g,k,pieces,truth))
        for s in got:
            count[len(s)]+=1
    count=[0]*7
    total=0
    for n in range(1,7):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            check(graph(n,[e for i,e in enumerate(edges) if mask>>i&1]),n)
            total+=1
    print('All labeled graphs 1..6:',total,'cuts by size:',count,flush=True)
    rng=random.Random(271828)
    count=[0]*7
    for it in range(1000):
        n=rng.randint(7,14)
        p=rng.uniform(.08,.93)
        E=set()
        if it%2:
            for v in range(1,n):
                bag=list(range(v))
                rng.shuffle(bag)
                chosen=[]
                for u in bag:
                    if all(tuple(sorted((u,w))) in E for w in chosen):
                        chosen.append(u)
                        if len(chosen)>=min(6,1+it%7):
                            break
                E.update((u,v) for u in chosen)
            p*=.15
        E.update(e for e in combinations(range(n),2) if rng.random()<p)
        perm=list(range(n))
        rng.shuffle(perm)
        check(graph(n,[(perm[u],perm[v]) for u,v in sorted(E)]),6)
    print('Random and planted 7..14:',1000,'cuts by size:',count,flush=True)
    # Path powers have exactly the consecutive k-vertex separators below.
    for k in range(1,6):
        n=80
        g=graph(n,((i,j) for i in range(n) for j in range(i+1,min(i+k+1,n))))
        assert sorted(minimal_clique_separators(g,k))==[tuple(range(i,i+k)) for i in range(1,n-k)]
    print('Path powers passed.',flush=True)
    rng=random.Random(167)
    cases=0
    for rep in range(450):
        n=rng.randint(4,11)
        perm=list(range(n))
        rng.shuffle(perm)
        p=rng.random()
        e=[(perm[i],perm[j]) for i,j in combinations(range(n),2) if rng.random()<p]
        rng.shuffle(e)
        g=graph(n,e)
        allcuts=sorted(oracle(g,n))
        for k in range(1,n-1):
            cuts,bags=decomposition(g,k)
            if sorted(cuts)!=[s for s in allcuts if len(s)<=k]:
                raise AssertionError((g,k,cuts,allcuts))
            if sorted(tuple(sorted(b)) for b in bags)!=sorted(brute_pieces(g,k)):
                raise AssertionError((g,k,bags))
            cases+=1
    print('Variable k cases:',cases,'All tests passed.')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        test()
    else:
        n,m,k=map(int,sys.stdin.readline().split())
        g=graph(n,(tuple(map(int,sys.stdin.readline().split())) for _ in range(m)))
        listed,bags=decomposition(g,k)
        for s in listed:
            print(*s)
        if "--pieces" in sys.argv[1:]:
            print("# pieces")
            for b in bags:
                print(*b)
