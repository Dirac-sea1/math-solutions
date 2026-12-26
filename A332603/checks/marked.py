"""Finite audit of the three marked prefixes in the paper."""
from itertools import product
from collections import Counter

N = 11
alphabet = "012"
marks = ("012101","012102010","0121020121")


def square(w):
    for j in range(len(w)):
        for m in range(1,(len(w)-j)//2+1):
            if w[j:j+m] == w[j+m:j+2*m]:
                return w[j:j+2*m]
    return ""


def check_deletions():
    rows = [
        ("?", "11", "?"),
        ("2020", "1212", "00", "210210", "00", "?"),
        ("2020", "1212", "00", "2121", "0202", "11", "?")
    ]
    for w, parts in zip(marks, rows):
        assert not square(w)
        assert len(parts) == len(w)-3
        for i, tag in enumerate(parts,3):
            u=w[:i]+w[i+1:]
            if tag=="?":
                assert not square(u)
            else:
                assert tag in u and tag[:len(tag)//2]==tag[len(tag)//2:]
    example_squares=[("010202","0202"),("012012","012012"),
                     ("0120101","0101"),("01020102","01020102"),
                     ("01212","1212"),("0102102","102102"),
                     ("0121010","1010"),("01210121","01210121"),
                     ("01210202","0202"),("0121012012","012012"),
                     ("01210201020","10201020"),("01210201201","201201"),
                     ("012102012102","012102012102")]
    for w, expected in example_squares:
        assert square(w),w
        if expected!="?":
            assert expected in w and expected[:len(expected)//2]==expected[len(expected)//2:], (w,expected,square(w))


def main():
    check_deletions()
    # Enumerate via all binary choices of a nonprevious symbol.
    states=[]
    for signs in product([1,2], repeat=N-2):
        w="01"
        for t in signs:
            w+=str((int(w[-1])+t)%3)
        if not square(w):
            states.append(w)
    assert len(states)==34
    edges=[]
    remarks=Counter()
    for w in states:
        for i in range(2,N):
            for c in alphabet:
                v=w[:i]+c+w[i:]
                if square(v):
                    continue
                z=v[:N]
                assert z in states
                if i==2:
                    assert {v[2],w[2]}=={"0","2"}
                    if w[2]=="2":
                        assert w.startswith(marks[0])
                        remarks["2 to 0"]+=1
                    else:
                        assert not v.startswith(marks)
                        remarks["0 to 2"]+=1
                elif v.startswith(marks):
                    assert w.startswith(marks)
                    remarks["marked predecessor checks"]+=1
                edges.append((w,z,i))
    # A deeper cut yields a zero-cost identity transition on prefixes.
    # Maximum number of cut-2 steps along any projected path.
    counts={w:0 for w in states}
    for k in range(1,len(states)+2):
        old=counts.copy()
        for w,v,i in edges:
            counts[w]=max(counts[w],old[v]+int(i==2))
        if counts==old:
            break
    else:
        raise AssertionError("positive cycle")
    assert all(counts[w]>=counts[v]+int(i==2)for w,v,i in edges)
    assert max(counts.values())<=2
    print("length",N,"normalized states",len(states),"nontrivial transitions",len(edges))
    print("deletion table and square tests PASS",dict(sorted(remarks.items())))
    print("maximum projected cut-2 visits",max(counts.values()),"fixed point",k)
    print("counts by source maximum",sorted(Counter(counts.values()).items()))
    print("No survival or stabilization of the first two positions inferred.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main()
