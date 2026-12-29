"""Check threshold streams for the positive-gap statement and the two graph tests.

Input for each k is an initial segment of the ordered set T >= k, with one
annotation bit for T > k. Only the set is used for the graph predictions.
The annotation bits are verified separately against the ordered square rule.
Run with ordinary Python (assertions enabled) or pass --self-test.
"""
from collections import defaultdict
from itertools import groupby
import argparse
import json
from pathlib import Path

def triangle(a,b):
    return (a,b) if a >= b else (b,a)

class Projection:
    def __init__(self):
        self.first={}
        self.hit=None

    def add(self,e):
        x,y=e
        g=x-y
        if not g or g in self.first:
            return
        if self.hit is None:
            for h in self.first:
                more=[2*g-h,2*h-g]
                if (g+h)%2==0:
                    more.append((g+h)//2)
                for r in more:
                    if r in self.first:
                        a,b,c=sorted((g,h,r))
                        assert 0<a<b<c and a+c==2*b
                        self.hit=(e,(a,b,c))
                        break
                if self.hit:break
        self.first[g]=e

def graph(k, rows):
    # All predecessor sets are complete when their tip is reached.
    S=set()
    I=set()
    A=set()
    H=set()
    true=set()
    columns=defaultdict(list)
    top,actual,upper,raw=Projection(),Projection(),Projection(),Projection()
    first_conflict=None
    square=certificate=None
    last=(-1,-1)
    corners_count=0
    first_weak=None
    for count,(x,y,annotation) in enumerate(rows,1):
        e=x,y
        assert e>last and 0<=y<=x and annotation in (0,1)
        last=e
        prev=[]
        for z in columns[x]:
            d=y-z
            u=x-d
            t=(triangle(u,y),(x,z),(u,z))
            if t[0] in S and t[2] in S:
                assert 1<=d<=min(x,y) and t[1] in S and all(v<e for v in t)
                prev.append((d,t))
        corners_count+=len(prev)
        possible=False
        if x==y:
            if not any(z in I and (x,z) in A for z in columns[x]):
                I.add(x)
                for z in columns[x]:
                    if z in I and (x,z) not in H and first_conflict is None:
                        first_conflict=(x,z)
            else:
                H.add(e)
        else:
            if not prev:
                A.add(e)
            else:
                raw.add(e)
            def suitable(u):
                a,b=u
                return a!=b or a in I
            def low(u):
                return u[0] in I if u[0]==u[1] else u in A
            if any(all(map(suitable,t)) for _,t in prev):
                upper.add(e)
                possible=True
                if any(all(map(low,t)) for _,t in prev):
                    H.add(e)
                elif first_weak is None:
                    first_weak=e
        if e in H and certificate is None:
            for d,t in prev:
                if d>=x-y and all(u in H for u in t):
                    certificate=(e,d)
                    break
        # Reconstruct the true next layer without looking at the annotation.
        if any(not any(u in true for u in t) for _,t in prev):
            true.add(e)
            if square is None:
                for d,t in prev:
                    if all(u in true for u in t):
                        square=(e,d)
                        break
                if square is None:
                    top.add(e)
            actual.add(e)
        assert bool(annotation)==(e in true), (k,e,annotation)
        if first_conflict is None:
            if x==y:assert (x in I)==(e not in true)
            if e in H:assert e in true
            if x>y and e in true:assert possible
        columns[x].append(y)
        S.add(e)
        if certificate and square and actual.hit and upper.hit:
            break
    assert S
    # Both conditional claims are settled for this k as soon as the
    # certified square appears with neither earlier forbidden event.
    timing = bool(certificate and (upper.hit is None or certificate[0]<=upper.hit[0]))
    stable = bool(certificate and (first_conflict is None or
                   certificate[0]<(first_conflict[0],first_conflict[0])))
    return dict(m=k+1, examined=count, last=last, triples=corners_count, square=square,
                gaps=sorted(top.first),positions=sorted(top.first.items()),
                true_ap=actual.hit,raw_ap=raw.hit,upper_ap=upper.hit,weak=first_weak,
                certificate=certificate,conflict=first_conflict,timing=timing,stable=stable)

def stream(file):
    with open(file,encoding="ascii") as h:
        for k,batch in groupby((tuple(map(int,r.split())) for r in h),lambda v:v[0]):
            yield k,[t[1:] for t in batch]

def direct(n):
    # Full square, including both orientations, in antidiagonal order.
    t={}
    for s in range(2*n-1):
        for a in range(max(0,s-n+1),min(n,s+1)):
            b=s-a
            forbidden={t[a-d,b] for d in range(1,min(a,b)+1)
                       if t[a-d,b]==t[a,b-d]==t[a-d,b-d]}
            val=0
            while val in forbidden:
                val+=1
            t[a,b]=val
    return t

def selftest():
    for seq,expect in [([],False),([1,2],False),([1,1,2,4],False),
                       ([44,4,24],True),([11,16,21],True),([23,24,22],True)]:
        p=Projection()
        for x in seq:p.add((x,0))
        assert bool(p.hit)==expect
    t=direct(130)
    assert [i for i in range(130) if t[i,i]==max(t[j,j] for j in range(i+1))
            and (i==0 or t[i,i]>max(t[j,j] for j in range(i)))]==[0,1,3,6,12,22,28,47,102,118]
    assert all((v==0)==(a&b==0) and t[b,a]==v<=min(a,b) for (a,b),v in t.items())
    for k in range(9):
        rows=sorted((x,y,int(v>k)) for (x,y),v in t.items() if y<=x and v>=k)
        r=graph(k,rows)
        nextone=next((x,y) for x,y,v in rows if t[x,y]>=k+2) if k<8 else None
        if nextone is not None:assert r['square'][0]==nextone
    print("Self-test passed")

def main():
    if not __debug__:raise RuntimeError("Enable Python assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stream",nargs="?",type=Path)
    p.add_argument("--self-test",action="store_true")
    p.add_argument("--json",type=Path)
    args=p.parse_args()
    if args.self_test:selftest()
    if args.stream is None:return
    results=[]
    for k,rows in stream(args.stream):
        r=graph(k,rows)
        results.append(r)
        print(r["m"],r["gaps"],r["square"],r["certificate"],r["upper_ap"],r["true_ap"],
              "PASS" if r["timing"] and r["stable"] else "CHECK",r["conflict"],r["weak"])
    if args.json:args.json.write_text(json.dumps(results,indent=1)+"\n",encoding="utf-8")

if __name__=="__main__":main()
