"""Finite verification of the linear entrance criterion by parity masks.
The traversal consumes positive labels in a linked list of unused values.
The horizon covers all tested entries. No asymptotic assertion is made.
"""
from collections import Counter
from array import array

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and -OO.")

LIMIT = 205_000_000
LAST = 151


def tri(i):
    return i * (i + 1) // 2


def rows():
    # Rows are computed in full up to the same cut in partial-sum space.
    # No later decision can introduce a smaller sum.
    occupied = bytearray(LIMIT+1)
    for r in range(LAST+1):
        seq = array("I")
        sums = array("I")
        used = set()
        next_unused = {}
        total = 0
        while total < LIMIT:
            prior = 0
            trial = next_unused.get(0,1)
            while total+trial <= LIMIT and occupied[total+trial]:
                prior = trial
                trial = next_unused.get(prior,prior+1)
            if total+trial > LIMIT:
                break
            next_unused[prior] = next_unused.pop(trial,trial+1)
            assert trial > 0 and trial not in used
            total += trial
            assert not occupied[total]
            occupied[total] = 1
            used.add(trial)
            seq.append(trial)
            sums.append(total)
        assert total <= LIMIT and len(used)==len(seq) and len(seq) > 0
        yield r,seq,sums,used


def check():
    bits=0
    previous=20
    end=1008
    used=0
    fmax=0
    observed=Counter()
    tests=[]
    for r,a,s,_ in rows():
        f=a[0]
        assert f>=tri(r)+1
        if r>=40:
            h=r//8
            bad=0
            for shift in range(3-h,2*h+1):
                bad |= (bits>>shift) if shift>=0 else (bits<<(-shift))
            # Bits 0,2,4,...,2*f-2 are 1 before selecting the parity.
            parity=((1<<(2*f))-1)//3 << (f%2)
            start=previous+2*h
            possible=parity & ~bad & ~((1<<start)-1)
            assert possible
            b=(possible & -possible).bit_length()-1
            rejected=(b-start)//2
            first=start+(f-start)%2
            assert b==first+2*rejected
            mask=((1<<(b-first))-1)<<first
            assert not mask & used
            used |= mask
            assert used.bit_count()<=r*(3*h-1)
            assert not bits & (((1<<(3*h-2))-1)<<(b+3-h))
            assert 8*b<=4*r*r+r-1712 and f-b>=2*h
            i=(f+b-4)//2
            assert 2*i+4==f+b and end<=i and i+h<=f-2
            assert i+h<len(s)
            e=s[i]-f-tri(i)
            observed[e]+=1
            assert 0<=e<=h
            # The next h actual choices should be the h unused numbers.
            missing=sorted(set(range(1,i+h+1)).difference(a[1:i+1]))
            assert len(missing)==h and list(a[i+1:i+h+1])==missing
            assert s[i+h]==f+tri(i+h)
            tests.append((r,f,h,b,i,e,used.bit_count()//2))
            end=i+h
            previous=b
            fmax=max(fmax,s[end])
        if f>=11:
            bits |= 1<<f
    assert len(tests) == 112 and observed == {0: 112}
    print("through partial sum",LIMIT,"maximum needed",fmax)
    print("rows tested",len(tests),"excess",sorted(observed.items()))
    print("r f h B I E cumulative_rejections")
    for v in tests:
        if v[0] in (40,41,50,60,80,100,120,140,151):
            print(*v)
    print("PASS checked selected positions and all following h positions only")
    return tests


if __name__=="__main__":
    check()
