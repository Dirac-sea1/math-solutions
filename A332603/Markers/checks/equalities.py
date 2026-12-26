"""Independent verification of the finite obligations in the one-factor argument.

Supply the regenerated two-column OEIS A332603 table on standard input.
Word indices are 1-based. Letter positions and cuts start at zero.
Uses reverse mismatch runs for square checks and a different enumeration
by midpoint for partly visible blockers. Only the Python standard library is needed.
"""
from hashlib import sha256
import json
import sys

def require(ok):
    if not ok:
        raise ValueError("inconsistent certificate")

def square(w):
    """Return a first witness, or None for a square-free word."""
    for k in range(1,len(w)//2+1):
        run=0
        for j in range(len(w)-1,k-1,-1):
            if w[j] != w[j-k]:
                run=0
            else:
                run+=1
                if run==k:
                    return j-k,k
    return None

def insert(w,i,c):
    return w[:i]+c+w[i:]

def ordered_trials(w):
    for i in range(len(w),-1,-1):
        for c in '123':
            yield i,c,insert(w,i,c)

def main():
    raw=sys.stdin.buffer.read()
    require(sha256(raw).hexdigest()=='6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5')
    data=[s.split() for s in raw.decode('ascii').splitlines() if s and s[0].isdigit()]
    F='321312313212312131232'
    require(len(F)==21)
    w='1'
    trace=[]
    misses=0
    require(data[0]==['1',w])
    for n in range(2,209):
        for i,c,v in ordered_trials(w):
            if square(v) is None:
                break
            misses+=1
        else:
            raise ValueError("no successor")
        require(data[n-1]==[str(n),v] and i>0 and len(v)==n)
        require(F not in v)
        trace.append([n,i,c])
        w=v
    P=w[:-1]
    require(len(P)==207 and P!=data[206][1])
    legal=[]
    blocked=[]
    for i,c,t in ordered_trials(P):
        if i<179 or i==207:
            continue
        hit=square(t)
        if hit is None:
            legal.append((i,c))
        else:
            a,k=hit
            require(t[a:a+k]==t[a+k:a+2*k] and a<=i<a+2*k<=208)
            blocked.append([i,c,a,k])
    require(legal==[(179,'3')] and len(blocked)==83)
    Q=insert(P,179,'3')
    require(Q[179:200]==F)
    checked=0
    candidates=[]
    for h in range(1,200):
        for p in range(1,h+1):
            if not h-p<=179<h+p:
                continue
            checked+=1
            if all(Q[j]==Q[j-p] for j in range(h,min(h+p,208))):
                candidates.append((h-p,p))
    require(checked==11700)
    require(candidates==[(a,144) for a in range(36,56)])
    for a,p in candidates:
        # Give each unknown old letter its own equivalence class. Identify
        # equal known letters and the forced half-word equalities, then test
        # the old square directly without assuming a split at j=55.
        m=a+2*p-1
        parent=list(range(m+3))
        def representative(j):
            while parent[j]!=j:
                j=parent[j]
            return j
        def equate(j,t):
            parent[representative(j)]=representative(t)
        def old(j):
            return j if j<179 else (m+2 if j==179 else j-1)
        for j,x in enumerate(P):
            equate(j,m+int(x)-1)
        for j in range(a,a+p):
            equate(old(j),old(j+p))
        require(len(set(map(representative,range(m,m+3))))==3)
        require(m>=286 and all(representative(j)==representative(j+143) for j in range(143)))
        require(55>=a and 142<a+p and 55+p>179)
    require(P[:55]==P[143:198])
    print(json.dumps(dict(table=sha256(raw).hexdigest(),terms=len(trace)+1,
        minimum_cut=min(t[1] for t in trace),rejections=misses,last_moves=trace[-3:],
        marker=F,prefix=P,trial=Q,valid=legal,blocked=blocked,checked=checked,
        survivors=candidates,forced_old_squares=len(candidates)),indent=2))
if __name__=='__main__':
    main()
