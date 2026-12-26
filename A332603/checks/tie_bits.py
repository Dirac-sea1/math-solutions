"""Independent exact comparisons on ternary word histories, using bit planes."""
from hashlib import sha256
from itertools import product
import json
import sys

if not __debug__ or not sys.flags.isolated or not sys.dont_write_bytecode:
    raise SystemExit("Run with python -I -B without optimization.")

def masks(s):
    return tuple(int(''.join('1' if a == x else '0' for a in s[::-1]), 2)
                 for x in '12')

def legal(a, b, n, i, letter):
    # Before insertion the word is square-free. In the trial,
    # all potential squares have the inserted position in one half.
    low = (1 << i) - 1
    def put(x, z):
        return ((x & ~low) << 1) | (int(letter == z) << i) | (x & low)
    u, v = put(a, '1'), put(b, '2')
    N = n+1
    for p in range(1, 1 + N//2):
        # Bit q is 1 exactly at unequal pairs q,q+p in the valid range.
        different = (u ^ (u >> p)) | (v ^ (v >> p)) | (1 << (N-p))
        for q in (i, i-p):
            if 0 <= q < N-p:
                rest = different >> q
                if rest & 1:
                    continue
                left = (different & ((1 << q) - 1)).bit_length()
                right = q + (rest & -rest).bit_length() - 1
                if right-left >= p:
                    return False
    return True

def exact(s):
    return all(s[q:q+p] != s[q+p:q+2*p] for p in range(1,1+len(s)//2)
               for q in range(len(s)+1-2*p))

def moves(s):
    a, b = masks(s)
    for i in range(len(s),-1,-1):
        for c in '012':
            if legal(a,b,len(s),i,c):
                yield (i,c)

def follow(s, stop, ties, frozen=None):
    path = []
    while len(s) < stop:
        candidates = moves(s)
        i, c = next(candidates)
        n = len(s)
        assert i > 0
        if n in ties:
            j, z = next(candidates)
            assert i == j == n and (c,z) == ties[n]
            c = z
        if frozen:
            assert i <= n-len(frozen) and s.endswith(frozen)
        s = s[:i]+c+s[i:]
        path.append((i,c))
    return s, path

def check(data):
    assert sha256(data).hexdigest() == '6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5'
    rows = {int(n):s.translate(str.maketrans('123','012')) for n,s in
            (x.split() for x in data.decode().splitlines() if x and x[0].isdigit())}
    a, b = rows[1000], rows[75]
    assert len(a)==1000 and a.startswith(b)
    assert exact(a)
    for n in range(1,10):
        for x in product('012', repeat=n):
            s=''.join(x)
            if exact(s):
                assert list(moves(s)) == [(j,c) for j in range(n,-1,-1) for c in '012'
                                          if exact(s[:j]+c+s[j:])]
    print('All square-free inputs of lengths 1 through 9 agree with direct tests.',flush=True)
    changes={1040:('0','1'),1044:('0','1'),1056:('1','2'),1063:('0','1'),1068:('1','2')}
    lock='12010210120212010210121020102101202120102101202'
    assert list(moves(lock))==[(0,'0'),(0,'2')]
    results=[]
    def finish(w,k):
        terminal,cuts=follow(w,k,{},lock)
        assert list(moves(terminal))==[(0,'1'),(0,'2')]
        assert exact(terminal)
        result=dict(end=k,strict_after_lock=len(cuts),maximum_cut=max(i for i,c in cuts),
                    digest=sha256(terminal.encode()).hexdigest(),terminal_moves=list(moves(terminal)))
        print(json.dumps(result),flush=True)
        results.append(result)
    w, _ = follow(a,1069,changes)
    finish(w,1244)
    y, _ = follow(b,104,{k-965:v for k,v in changes.items()})
    x = b[5:71]
    for i,c,t in [(79,'0','102'),(91,'1','0212012'),(98,'0','12021020121012'),(103,'1','0212012102')]:
        x = t+x+y[:i]+c+t+x
    p = a+'0102012'
    u = p+x+b
    assert len(u)==3628 and exact(u)
    v, seq = follow(u,3657,{})
    assert v==p+x+y and len(seq)==29
    finish(v,4242)
    return results

if __name__ == '__main__':
    check(sys.stdin.buffer.read())
