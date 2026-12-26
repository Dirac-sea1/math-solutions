"""Independently test projected transitions after the marked prefix is adopted.
Read the regenerated two-column table on standard input. All offsets are zero based.
"""
from hashlib import sha256
import json
import sys


def require(condition):
    if not condition:
        raise ValueError('inconsistent proof data')


def masks(w):
    return tuple(sum((ch == d) << t for t,ch in enumerate(w)) for d in '12')


def full(w):
    x,y = masks(w)
    for p in range(1, len(w)//2+1):
        # A zero run of length p means the halves of a square agree.
        same = ~((x ^ (x >> p)) | (y ^ (y >> p))) & ((1 << (len(w)-p))-1)
        width = 1
        while same and width < p:
            shift = min(p-width, width)
            same &= same >> shift
            width += shift
        if same:
            return False
    return True


def visible(w,k):
    x,y = masks(w)
    n = len(w)
    # For a fixed p and start s at most k, compare every known pair
    # in the putative square. Enumerate by period, not by starting cut.
    for p in range(1,n+1):
        mismatch = ((x ^ (x >> p)) | (y ^ (y >> p))) & ((1 << (n-p))-1)
        span = (1 << p)-1
        for s in range(max(0,k+1-2*p), min(n-p,k)+1):
            if not ((mismatch >> s) & span):
                yield p,s+p


def main():
    data = sys.stdin.buffer.read()
    require(sha256(data).hexdigest()=='6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5')
    p = data.decode('ascii').splitlines()[207].split()[1][:207]
    q = p[:179]+'3'+p[179:]
    require(full(q))
    states = {q}
    todo = [q]
    arcs = set()
    while todo:
        u = todo.pop()
        for k in range(177,208):
            c, = set('123')-set(u[k-1:k+1])
            v = u[:k]+c+u[k:]
            if full(v):
                arcs.add((u,k,c))
                if v[:-1] not in states:
                    states.add(v[:-1])
                    todo.append(v[:-1])
    require(len(states)==11 and len(arcs)==16 and min(k for _,k,_ in arcs)>=196)
    rows = []
    for k in [1,17,20,33,36,67,88,91]:
        trials = set()
        periods = []
        midpoints = []
        for u in states:
            c, = set('123')-set(u[k-1:k+1])
            trials.add(c)
            v = u[:k]+c+u[k:]
            require(full(v))
            for period,midpoint in visible(v,k):
                periods.append(period)
                midpoints.append(midpoint)
        c, = trials
        rows.append([k,c,min(periods+[210-k]),min(midpoints+[210])])
    require([r[1] for r in rows]==list('32233222'))
    require([(r[2],r[3]) for r in rows]==[(199,200),(190,199),(180,181),(169,191),
                                           (144,144),(133,181),(119,181),(109,181)])
    H = min(r[3] for r in rows)
    K = max(r[0] for r in rows)
    v = [min(r[2] for r in rows)]
    while len(v)<len(rows):
        v.append(v[-1]+max(v[-1],H)-K)
    require(2*v[-1]-1==9269)
    print(json.dumps(dict(states=len(states),edges=len(arcs),trials=rows,
                          periods=v,minimum_old_length=2*v[-1]-1),indent=2))


if __name__=='__main__':
    main()
