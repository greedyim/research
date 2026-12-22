import random,multiprocessing,sys,time
import clique_bfs,probe
from independent import read,truth,shuffle,norm
from itertools import combinations
def check(mask):
    rng=random.Random(524273+mask)
    g=read(mask)
    data,connected=truth(g)
    big=max((s.bit_count() for s in data[6][0]),default=0)
    probes=found=0
    for root in range(8):
        a,p=shuffle(g,root,rng)
        for k in range(1,7):
            got=norm(clique_bfs.decomposition(a,k),p)
            assert got==data[k],(mask,root,k,got,data[k])
        got=norm(probe.adaptive(a),p)
        assert got==data[6],(mask,root,got,data[6])
        if connected:
            for h in range(2,7):
                v=probe.trial(a,h)
                probes+=1
                if v is None:
                    assert h>big,(mask,root,h,big)
                else:
                    found+=1
                    assert len(set(v))==len(v)==h and all(i in a[j] for i,j in combinations(v,2))
    return probes,found,int(connected)
if __name__=='__main__':
    t=time.monotonic()
    masks=[int(x) for x in open('masks8.txt')]
    assert len(masks)==len(set(masks))==12346
    total=succ=connected=0
    with multiprocessing.Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
        for i,(count,yes,c) in enumerate(pool.imap_unordered(check,masks,chunksize=10),1):
            total+=count;succ+=yes;connected+=c
            if i%1000==0 or i==len(masks):
                print(dict(classes=i,connected=connected,bounded=i*8*6,adaptive=i*8,probes=total,witnesses=succ,seconds=round(time.monotonic()-t,1)),flush=True)
    print("PASS")
