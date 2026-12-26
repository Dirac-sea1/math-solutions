"""Independent evaluation of finite checks in the early strip note.

Use the original two-sample recurrence. Start every large calculation with
all nine ordered pairs of nonnegative sample offsets truncated at two.
The only prior bounds required are plateau and envelope from Section 2
of the article. No pulse phases, guessed resets or placement formulas.
"""

if not __debug__:
    raise SystemExit("Enable assertions")
from functools import lru_cache
import itertools

a=bytearray([0,1,1])
left=1
for j in range(2,8_000_000):
    right=a[j//a[j]]
    a.append(left+right)
    left=right
assert len(a)==8_000_001
L,Q={2:14},{2:28}
for k in range(3,11):
    L[k]=(L[k-1]<<k)+2
    Q[k]=(Q[k-1]+1)<<k
    assert 2*L[k] <= Q[k]

@lru_cache(None)
def at(k,i):
    if i<len(a):
        return int(a[i])
    h=1<<k
    assert k>=3 and L[k]<=i<=Q[k+1]
    if i<=Q[k]:
        return h
    assert i <= (h+2)*(Q[k-1]+1)
    for length in [16,2*h+16,6*h+32,24*h+64]:
        begin=max(Q[k]+2,i-length)
        assert begin<i-1
        # At begin-2 and begin-1 all actual offsets are nonnegative.
        assert (begin-2)//(2*h)>=L[k-1]
        possible=set(itertools.product(range(3),repeat=2))
        for j in range(begin,i):
            # Any actual excess >= 2 gives a child on the plateau.
            assert L[k-1]<=j//(2*h) and j//(h+2)<=Q[k-1]
            newer=set()
            for b,c in possible:
                e=b+c
                z=0 if e>=2 else at(k-1,j//(h+e))-h//2
                assert z>=0
                newer.add((c,min(z,2)))
            possible=newer
        values={b+c for b,c in possible}
        if len(values)==1 and max(values)<2:
            return h+next(iter(values))
    raise ValueError(('unresolved',k,i,possible))

def record(k,q,early):
    p=1<<k
    d=2*p+1
    x=d*(q+1)
    observed=[at(k,q),at(k,q+1),at(k+1,x-1),at(k+1,x)]
    assert observed==[p,p+1,d,d],(k,q,x,observed)
    assert ((x-2)//(2*p)<(p+1)*(Q[k-1]+1))==early
    print(k,q,x,observed,'early' if early else 'late')

# Enumerate all possible early q for the first excluded class.
k=5
threshold=64*33*(Q[4]+1)
last=(threshold+1)//65-1
assert 65*(last+1)-2 < threshold <= 65*(last+2)-2
rs=[q for q in range(last+1) if a[q:q+2]==bytes([32,33])]
assert len(rs)==312
assert all(a[65*(q+1)-1:65*(q+1)+1]!=bytes([65,65]) for q in rs)
print('exhausted',len(rs),'of',last+1,'candidate starts at k=5')
assert a[32914]!=26 and a[32915:32918]==bytes([26,26,27]) and a[32915//26]==13
assert a[29171:29174]==bytes([26,26,27]) and a[29171//26]==14
for k,q in [(4,3779),(5,122880),(6,7639009),(7,977667961),(8,250253051327)]:
    record(k,q,k!=5)
print('PASS',at.cache_info())
