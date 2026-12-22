#!/usr/bin/env python3
"""Experimental threshold wrapper for clique_bfs.py. Python 3.9+.

For a connected simple graph, trial(g,h) returns an actual h-clique,
or None to indicate that no clique minimal separator has size >= h.
A returned clique need not separate. adaptive(g) handles disconnected
graphs and returns all nonempty clique minimal separators and atoms.
The proof in NOTES.md is conditional on the base search invariants.
Usage: python probe.py < input.txt   (n m, then m edges indexed from 0)
"""
from itertools import combinations
from clique_bfs import graph, components, decomposition
import sys

def trial(g,h):
    root=0
    n=len(g)
    events=[]
    terminal=[]
    dag = [[] for _ in g]
    sizes = [1]*n
    least = list(range(n))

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
                    if len(c)>=h:
                        return c
        for x in extra:
            if x<0:
                return None
            if marks[x]!=clock:
                marks[x]=clock
                c.append(x)
                if len(c)>=h:
                    return c
        return c

    def truncate(a,u,r):
        if a is not None and len(a)==h:
            events.append((least[u],sizes[u],sizes[r],a))
            return None
        return a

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
            # If the entire region is a full component, test its boundary.
            truncate(combine(tags), region,region)
        if budget==0:
            # F is outside the surviving vertices when |S| >= h.
            for group in components(q,[i for i,a in enumerate(tags) if a is None]):
                ext=(ids[w] for i in group for w in q[i] if tags[w] is None)
                a=combine((tags[i] for i in group),ext)
                if a is not None and len(a)==h:
                    terminal.append(a)
            return
        if len(q)==1:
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
            width=len(layer)
            child=[[] for _ in range(width+len(deep_tags))]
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
                        j=width+idx[w]
                        child[p].append(j)
                        child[j].append(p)
                labels[p]=combine((old[p],),extra)
            deep_tags, deep_nodes = [],[]
            local=[-1]*len(child)
            for cc in components(child):
                inherited=combine(old[v] for v in cc)
                for j,v in enumerate(cc):
                    local[v]=j
                    if v<width:
                        idx[layer[v]]=len(deep_tags)
                subnodes=[bags[v] for v in cc]
                union=unite(subnodes)
                deep_tags.append(truncate(inherited,union,region))
                for v in cc:
                    labels[v]=truncate(labels[v],bags[v],union)
                deep_nodes.append(union)
                small=[[local[w] for w in child[v]] for v in cc]
                search(small,[newids[v] for v in cc],
                       [labels[v] for v in cc],subnodes,union,budget-1)
    # Identifier for the full input region.
    top=unite(list(range(n)))
    search(g,list(range(n)),[[] for _ in g],list(range(n)),top,h,True)
    # Same U has nested contexts. Test a sample of the smallest label.
    def counting(a,i):
        bins=[[] for _ in range(n+1)]
        for x in a: bins[x[i]].append(x)
        return [x for b in bins for x in b]
    prev=None
    probes=list(terminal)
    for x,y,z,a in counting(counting(events,1),0):
        if prev!=(x,y):
            probes.append(a)
            prev=(x,y)
            best=z
        elif z>best:
            probes[-1]=a
            best=z
    assert len(probes)<=3*n
    checks=[[] for _ in g]
    valid=[True]*len(probes)
    for j,a in enumerate(probes):
        for x,y in combinations(a,2):
            checks[x].append((y,j))
    mark=[-1]*n
    for x in range(n):
        for y in g[x]: mark[y]=x
        for y,j in checks[x]:
            if mark[y]!=x:valid[j]=False
    return next((a for a,ok in zip(probes,valid) if ok),None)

def adaptive(g):

    out=[]
    bags=[]
    idx=[-1]*len(g)
    for cc in components(g):
        for j,v in enumerate(cc): idx[v]=j
        q=[[idx[w] for w in g[u]] for u in cc]
        h=2
        while h<=len(q)-2 and trial(q,h) is not None: h*=2
        ss,bb=decomposition(q,h-1)
        out.extend(tuple(sorted(cc[v] for v in s)) for s in ss)
        bags.extend([cc[v] for v in b] for b in bb)
    return out,bags

if __name__ == "__main__":
    n,m=map(int,sys.stdin.readline().split())
    g=graph(n,(tuple(map(int,sys.stdin.readline().split())) for _ in range(m)))
    cuts,bags=adaptive(g)
    print("Separators",sorted(cuts))
    print("Atoms",sorted(tuple(sorted(b)) for b in bags))
