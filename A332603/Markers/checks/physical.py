"""Origin audit using a letter-labelled directed acyclic graph.

Input is the 1000-line OEIS table, regenerated from the definition.
All positions are zero based. Unknown continuations after boundary 990
are retained, not treated as impossible.
"""
from collections import defaultdict, deque, Counter
from hashlib import sha256
import json
import sys

def require(condition):
    if not condition:
        raise ValueError("unexpected certificate")

def squarefree(text):
    n=len(text)
    for p in range(1,1+n//2):
        # Consecutive equalities at distance p.
        length=0
        for j in range(p,n):
            if text[j]==text[j-p]:
                length+=1
                if length==p:
                    return False
            else:
                length=0
    return True

def all_words():
    todo=['']
    while todo:
        s=todo.pop()
        if len(s)==22:
            yield s
        else:
            for a in '123':
                t=s+a
                if (not s or s[-1]!=a) and squarefree(t):
                    todo.append(t)

def expansions():
    words=list(all_words())
    E={s:{''} for s in words}
    rules=defaultdict(list)
    parents=defaultdict(set)
    for s in words:
        for j in range(1,22):
            a,=set('123')-set(s[j-1:j+1])
            t=s[:j]+a+s[j:]
            if not squarefree(t):
                continue
            if j==11:
                x,y=t[:-1],t[1:]
                rules[s].append((x,a,y))
                parents[x].add(s)
                parents[y].add(s)
            else:
                x=t[1:] if j<11 else t[:-1]
                rules[s].append((x,'',None))
                parents[x].add(s)
    queue=deque(words)
    while queue:
        s=queue.popleft()
        add=set()
        for x,a,y in rules[s]:
            if y is None:
                add |= E[x]
            else:
                add.update(u+a+v for u in E[x] for v in E[y])
        if not add<=E[s]:
            require(all(len(x)<=4 for x in add))
            E[s] |= add
            queue.extend(parents[s])
    require(len(E)==4146 and sum(map(len,rules.values()))==13932)
    for s in E:
        for x,a,y in rules[s]:
            require(all(u+a+v in E[s] for u in E[x]
                        for v in (E[y] if y is not None else [''])))
    return E

def main():
    data=sys.stdin.buffer.read()
    require(sha256(data).hexdigest()=='6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5')
    V=data.decode('ascii').splitlines()[999].split()[1]
    D='3'+V[179:207]
    require(D=='32131231321231213123212312132')
    E=expansions()
    # A boundary j is immediately before the possible insertions
    # preceding original character j. Internal nodes retain this j.
    origin={j:j for j in range(207,991)}
    after=defaultdict(list)
    before=defaultdict(list)
    serial=991
    for j in range(207,990):
        for v in sorted(E[V[j-11:j+11]]):
            q=j
            for offset,c in enumerate(v+V[j]):
                if offset<len(v):
                    r=serial
                    serial+=1
                    origin[r]=j
                else:
                    r=j+1
                after[q].append((c,r))
                before[r].append((c,q))
                q=r
    # Include starts in the middle of an inserted string.
    hits=set()
    open_ends=set()
    pairs={(r,r) for r in origin if r!=990}
    for m,c in enumerate(D,1):
        pairs={(u,b) for u,r in pairs for a,b in after[r] if a==c}
        if m<29:
            open_ends.update((origin[u],m) for u,v in pairs if v==990)
    for u,v in pairs:
        require(v<=990)
        hits.add((origin[u],v-1))
    require(open_ends=={(984,8),(985,8),(986,5)})
    require(len(hits)==7)
    report=[]
    for k,e in sorted(hits):
        # Count original letters consumed by any backwards suffix of
        # V[:179] ending where D starts. A partial gap is permitted.
        here={u for u,v in pairs if origin[u]==k and v==e+1}
        lo=k
        for c in V[:179][::-1]:
            here={t for r in here for a,t in before[r] if a==c}
            if not here:
                break
            lo=min(lo,min(map(origin.get,here)))
        # The part before this suffix must repeat directly after D.
        reach={(207,e+1)}
        hi=207
        symbols=0
        while reach:
            require(all(x!=990 and y!=990 for x,y in reach))
            hi=max(hi,max(origin[x] for x,y in reach))
            reach={(a,b) for x,y in reach for i,a in after[x]
                   for j,b in after[y] if i==j}
            if reach:
                symbols+=1
        require(hi<lo)
        report.append(dict(start=k,end=e,backwards=k-lo,forwards=hi-207,
                           matched=symbols,needed=k-207,deficit=lo-hi))
    require(min(v['deficit'] for v in report)>0)
    # Does a path starting from physical letter j and ending with
    # physical letter 989 spell a factor of the marked prefix Q?
    Q=V[:179]+D
    def suffix_factors(j):
        possible={(t,j+1) for t,z in enumerate(Q) if z==V[j]}
        intervals=set()
        for step in range(1,209):
            intervals.update((a,a+step) for a,q in possible if q==990)
            possible={(a,r) for a,q in possible for c,r in after[q]
                      if a+step<len(Q) and Q[a+step]==c}
            if not possible:
                break
        return sorted(intervals)
    require(suffix_factors(948)==[(54,96)])
    require(suffix_factors(947)==[])
    print(json.dumps(dict(suffix947=suffix_factors(947),suffix948=suffix_factors(948),
        minimum_copy=1+948-179,minimum_old_length=984+1+948-179,entries=sum(map(len,E.values())),gap_counts=dict(sorted(
        Counter(max(map(len,x)) for x in E.values()).items())),
        graph_nodes=len(origin),graph_edges=sum(map(len,after.values())),
        origins=report,unfinished=sorted(open_ends),minimum_period=984-178),indent=2))

if __name__=='__main__':
    main()
