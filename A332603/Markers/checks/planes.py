"""Check the 29-symbol marker by bit masks and reachability.

No file access is needed. All word positions start at zero. The two
Boolean coordinates encode the three letters. A zero mismatch bit for
p consecutive pairs is a square of period p.
"""
import json
from collections import Counter, deque

def check(ok):
    if not ok:
        raise RuntimeError("invalid witness")

def witness(w):
    planes = [sum((c==a)<<j for j,c in enumerate(w)) for a in "12"]
    n=len(w)
    for p in range(1, n//2+1):
        u,v = planes
        mismatch = (u ^ (u>>p)) | (v ^ (v>>p))
        run = ~mismatch & ((1 << (n-p))-1)
        k=1
        while k < p and run:
            step=min(p-k,k)
            run &= run>>step
            k+=step
        if run:
            j=(run & -run).bit_length()-1
            check(0<=j and j+2*p<=n and w[j:j+p]==w[j+p:j+2*p])
            return j,p
    return None

def next_word(w):
    for cut in reversed(range(len(w)+1)):
        for c in "123":
            v=w[:cut]+c+w[cut:]
            if witness(v) is None:
                return cut,v
    raise ValueError("terminal")

def outgoing(v,start):
    for j in range(start,len(v)):
        a,b=v[j-1:j+1]
        c,=set('123')-{a,b}
        y=v[:j]+c+v[j:]
        if witness(y) is None:
            yield j,y[:-1]

def closure(seed,start):
    seen={seed}
    todo=deque([seed])
    edges=0
    while todo:
        for _,v in outgoing(todo.popleft(),start):
            edges+=1
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen, edges

def no_return():
    states={''}
    for _ in range(11):
        states={s+c for s in states for c in "123" if witness(s+c) is None}
    graph={s:list(outgoing(s,2)) for s in states}
    certified=0
    for s,edges in graph.items():
        for cut,dest in edges:
            if cut!=2:
                continue
            seen,_=closure(dest,2)
            check(s not in seen)
            certified+=1
    return dict(words=len(states),moves=sum(map(len,graph.values())),strict_edges=certified)

def main():
    w='1'
    for n in range(2,273):
        cut,w=next_word(w)
        check(cut>=1)
        if n==208:
            prefix=w[:-1]
        if n>208:
            check(cut>=207)
    start=w
    check(len(prefix)==207 and start.startswith(prefix))
    trial=prefix[:179]+'3'+prefix[179:]
    D=trial[179:]
    check(D=='32131231321231213123212312132')
    check(witness(trial) is None)
    A,r=closure(start[196:229],11)
    B,t=closure(start[231:272],11)
    check((len(A),r,len(B),t)==(31,63,30,71))
    follows=no_return()
    counts=Counter()
    tested=0
    survivors=[]
    # Enumerate by period then start, comparing only the known letters.
    for p in range(1,208):
        for a in range(max(0,180-2*p),min(180,208-p)):
            tested+=1
            h=a+p
            check(a<=179<a+2*p and h<208)
            if any(trial[j]!=trial[j+p] for j in range(a,min(h,208-p))):
                continue
            check(h+p>208)
            # Complete only those positions forced by equality of the halves.
            old=(trial+trial[208-p:h])
            check(len(old)==h+p and old[a:h]==old[h:])
            old=old[:179]+old[180:]
            check(old.startswith(prefix))
            if witness(old) is not None:
                counts['old_square']+=1
                continue
            if len(old)>=214 and old[196:214] not in {s[:18] for s in A}:
                reason='first_window'
            else:
                check(len(old)>=268 and old[:250]==start[:250])
                check(old[231:268] not in {s[:37] for s in B})
                reason='second_window'
            counts[reason]+=1
            survivors.append([p,a,len(old),reason])
    check(counts==dict(old_square=107,first_window=6,second_window=7))
    print(json.dumps(dict(marker=D,seed=start,steps=271,no_return=follows,
        first=[len(A),r],second=[len(B),t],tested=tested,
        compatible=counts,extensions=survivors),indent=2))
if __name__=='__main__':
    main()
