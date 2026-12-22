"""Audit the actual Python implementation. Inject observation-only callbacks."""
from collections import Counter,defaultdict
from itertools import combinations
import inspect,clique_bfs,probe
from independent import read,truth,shuffle,norm,ids,reach
from random import Random
import sys,multiprocessing
def bits(v):
    mask=0
    for i in v:
        assert i>=0 and not (mask>>i&1)
        mask |= 1<<i
    return mask
def laminar(x,y):return (x&y) in (0,x,y)

def monitor(fn,is_probe):
    s=inspect.getsource(fn)
    def insert(marker,code):
        nonlocal s
        assert s.count(marker)==1,marker
        s=s.replace(marker,code+'\n'+marker)
    insert('        if not first:', '        audit.enter(q,ids,tags,nodes,region,budget,dag)')
    insert('        d = [-1]*len(q)','        audit.root(r,q,tags,nodes,first)')
    if not is_probe:
        insert('    if not records:', '    audit.records(records)')
    else:
        insert('            events.append(', '            audit.sample(a,u,r,dag)')
        insert('    assert len(probes)', '    audit.compression(probes, terminal)')
    s=s.replace('def '+fn.__name__+'(g,','def '+fn.__name__+'(audit,g,',1)
    ns=vars(sys.modules[fn.__module__]).copy()
    exec(compile(s,'<observed>','exec'),ns)
    return ns[fn.__name__]
bounded=monitor(clique_bfs.solve,False)
trial=monitor(probe.trial,True)

class Audit:
    def __init__(self,g,t,stats,kind):
        self.g=g;self.n=len(g);self.t=t
        self.univ=(1<<self.n)-1
        self.row=[bits(vs) for vs in g]
        self.material=[1<<i for i in range(self.n)]
        self.regions=set(self.material)
        self.col=defaultdict(list)
        self.depth=defaultdict(lambda:[0,0,0])
        self.stats=stats
        self.kind=kind
    def touch(self,u):
        a=0
        for i in ids(u):a|=self.row[i]
        return a
    def extend(self,dag):
        while len(self.material)<len(dag):
            u=0
            for child in dag[len(self.material)]:
                x=self.material[child]
                assert not (u&x)
                u|=x
            assert u and reach(self.row,(u&-u).bit_length()-1,u)==u
            self.material.append(u)
            self.regions.add(u)
    def enter(self,q,num,tags,nodes,region,budget,dag):
        self.extend(dag)
        U=[self.material[j] for j in nodes]
        r=self.material[region] if region is not None else self.univ
        seen=0
        for u in U:
            assert not seen&u
            seen|=u
        assert seen==r
        self.regions.add(r)
        for i,u in enumerate(U):
            if num[i]>=0: assert u==1<<num[i]
            else:self.stats['virtual_occurrences']+=1
            if tags[i] is not None:
                assert bits(tags[i])==(self.touch(u)&~r)
                self.stats['exact_tags']+=1
            else:self.stats['forbidden_tags']+=1
            counts=Counter(q[i])
            assert i not in counts
            actual={v:sum((self.row[x]&U[v]).bit_count() for x in ids(u)) for v in range(len(U)) if i!=v}
            assert counts==Counter(actual)
        self.stats['calls']+=1
        d=self.depth[budget]
        d[0]+=len(q)-1;d[1]+=sum(map(len,q));d[2]+=1
        assert d[0]<=self.n-1 and d[1]<=sum(map(len,self.g)) and d[2]<=self.n-1
    def root(self,r,q,tags,nodes,first):
        if first:which='initial'
        elif None in tags:
            assert tags[r] is None
            which='forbidden'
        else:
            p=set(tags[r])
            assert len(p)==max(map(len,tags))
            if len(p)==self.t:which='at_cap'
            elif all(set(a)<=p for a in tags):which='all_subset'
            else:
                which='first_P'
                Q=[r];seen={r}
                for v in Q:
                    for y in q[v]:
                        if y not in seen and set(tags[y])!=p:
                            Q.append(y);seen.add(y)
                assert any(set(tags[z])-p for z in Q)
        self.stats['roots_'+which]+=1
    def check_family(self):
        assert len(self.regions)<=2*self.n-1
        assert all(laminar(x,y) for x,y in combinations(self.regions,2))
    def records(self,rows):
        self.check_family()
        self.recs=set()
        for i,a in rows:
            u=self.material[i]
            assert self.touch(u)&~u==bits(a)
            self.recs.add(u)
        for x,y in combinations(self.recs,2):
            if not (x&y): assert not self.touch(x)&y
    def check_full(self,s):
        left=self.univ^s
        full=[]
        while left:
            c=reach(self.row,(left&-left).bit_length()-1,left)
            left ^= c
            if self.touch(c)&~c==s: full.append(c)
        assert len(full)>=2
        lost=sum(x not in self.recs for x in full)
        assert lost<=1,(self.g,s,full,self.recs)
        self.stats['missing_'+str(lost)]+=1
    def sample(self,a,u,r,dag):
        # Called after unite and possibly before the next entry.
        self.extend(dag)
        x=self.material[u];y=self.material[r];v=bits(a)
        assert x&y==x and v.bit_count()==self.t and v & ~(self.touch(x)&~y)==0
        self.col[x].append((y,v))
        self.stats['raw_samples']+=1
    def compression(self,probes,terminal):
        self.check_family()
        self.samples=[bits(v) for v in probes]
        self.stats['terminal_samples']+=len(terminal)
        self.stats['kept_by_U']+=len(self.col)
        self.other=set(self.samples[len(terminal):])
        assert len(probes)==len(terminal)+len(self.col)
        for u,events in self.col.items():
            y,a=max(events,key=lambda t:t[0].bit_count())
            assert a in self.other
            for z,_ in events:
                assert z&~y==0 and a&~(self.touch(u)&~z)==0
    def check_probe(self,s):
        assert any(v&~s==0 for v in self.samples),(self.g,s,self.t,self.samples)
        self.stats['target_coverage']+=1
        if not any(v&~s==0 for v in self.other):
            self.stats['terminal_only']+=1

def one(mask):
    rng=Random(mask+2027)
    g=read(mask);data,conn=truth(g);stats=Counter()
    if not conn:return stats
    stats['graphs']+=1
    q,p=shuffle(g,rng.randrange(8),rng)
    goal=norm(([list(ids(x)) for x in data[6][0]],[]),[p.index(i) for i in range(8)])[0]
    for k in range(1,7):
        a=Audit(q,k,stats,'bounded')
        got=bounded(a,q,list(range(8)),k)
        assert norm(got,p)==data[k]
        for s in goal:
            if s.bit_count()<=k:a.check_full(s)
        if k==1:continue
        b=Audit(q,k,stats,'trial')
        w=trial(b,q,k)
        for s in goal:
            if s.bit_count()>=k:
                assert w
                b.check_probe(s)
    return stats
if __name__=='__main__':
    z=Counter()
    with multiprocessing.Pool(5) as pool:
        for i,c in enumerate(pool.imap_unordered(one,map(int,open('masks8.txt')),chunksize=24)):
            z+=c
            if i%2000==1999:print(i+1,dict(z),flush=True)
    print('PASS',dict(z))
