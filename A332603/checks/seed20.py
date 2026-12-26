"""Independent verification of the normalized length-20 prefix table.

Generate all admissible 21-words with leading digit zero. Delete one
symbol to obtain the predecessor, then compute the least closed set
by synchronous rounds. No insertion routine or input code is used.
"""
import re
import sys
from collections import defaultdict

if not __debug__:
    raise SystemExit("Enable assertions")

doc="""
| 0 | 0102012021012 | 3 |
| 1 | 0210201202101 | 2 |
| 2 | 0121020120210 | 1 |
| 3 | 0120102012021 | 1 |
| 4 | 0120210201202 | 1 |
| 5 | 0212010201202 | 0 |
| 6 | 0212021020120 | 0 |
| 7 | 0212012102012 | 0 |
    (0,1,1)  (1,1,2)  (2,3,3)  (3,1,5)
    (3,4,4)  (4,1,6)  (5,5,6)  (6,5,7)
"""
digits = [(int(i), name, int(left)) for i, name, left in
          re.findall(r"(?m)^\| (\d) \| ([012]{13}) \| (\d) \|$", doc)]
assert len(digits)==8 and len(set(x[1] for x in digits))==8
classes = {v:(a,c) for a,v,c in digits}
clauses = set(tuple(map(int,tr)) for tr in re.findall(r"\((\d),(\d),(\d)\)",doc))
assert len(clauses)==8
seed = sys.stdin.buffer.read().decode("ascii").splitlines()[19].split()[1].translate(str.maketrans("123","012"))
assert seed=="01020120210120102012"

def extend(ws):
    for w in ws:
        for v in "012":
            t=w+v
            if not any(t.endswith(t[-2*m:-m]*2) for m in range(1,len(t)//2+1)):
                yield t

def run():
    words={"0"}
    for _ in range(19):
        words=set(extend(words))
    assert seed in words
    extensions=set(extend(words))
    restricted=defaultdict(set)
    for w in extensions:
        for i in range(1,20):
            u=w[:i]+w[i+1:]
            if u in words:
                restricted[u].add((i,w[:20]))
    found={seed}
    while True:
        enlarged=found|{b for a in found for _,b in restricted[a]}
        if enlarged==found:
            break
        found=enlarged
    assert len(found)==17 and set(x[:13] for x in found)==set(classes)
    assert classes[seed[:13]]==(0,3)
    ed={(x,i,y)for x in found for i,y in restricted[x]}
    assert len(ed)==28
    changes=set()
    for x,i,y in ed:
        a,first=classes[x[:13]]
        b,second=classes[y[:13]]
        assert first>=second+(i==1)
        if a==b:
            assert i>=16
        else:
            assert a<b
            changes.add((a,i,b))
    assert changes==clauses
    print("all normalized by first letter only",len(words),"predecessors and",len(extensions),"extensions")
    print("reachable",len(found),"transitions",len(ed),"prefix classes",len(classes))
    print("changing triples",sorted(changes))
    print("PASS conditional on cuts staying positive after the length-20 word.")
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run()
