"""Exact finite obligations for the 207-prefix, including hidden squares."""
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")

DATA = sys.stdin.buffer.read().decode("ascii")
F = "321312313212312131232"


def free(w):
    return all(w[i:i+p] != w[i+p:i+2*p] for p in range(1,len(w)//2+1)
               for i in range(len(w)+1-2*p))


def compatible(v):
    count = 0
    survive = []
    for s in range(180):
        for p in range(1,200-s):
            if s+2*p <= 179:
                continue
            count += 1
            r = min(p,len(v)-s-p)
            if v[s:s+r] == v[s+p:s+p+r]:
                survive.append((s,p))
    return count, survive


def check():
    table = DATA.splitlines()
    words = [x.split()[1] for x in table[:208]]
    assert words[0] == "1"
    for u,w in zip(words,words[1:]):
        hit = next((i,v) for i in range(len(u),-1,-1) for a in "123"
                   if free(v := u[:i]+a+u[i:]))
        assert hit[1] == w and hit[0] > 0
    P = words[207][:207]
    assert len(P) == 207 and words[206] != P
    print("V208[:207]", P)
    trials = [(i,c) for i in range(179,207) for c in "123"
              if free(P[:i]+c+P[i:])]
    assert trials == [(179,"3")]
    v = P[:179]+"3"+P[179:]
    assert v[179:200] == F and P[:55] == P[143:198]
    count,hits = compatible(v)
    assert count == 11700 and hits == [(s,144) for s in range(36,56)]
    print("internal trials", 28*3, "eligible", trials)
    print("partial tests", count, "survivors", len(hits), hits[0], hits[-1])
    for s,p in hits:
        h = s+p
        trial = v[:h]+v[s:h]
        assert trial.startswith(v)
        old = trial[:179]+trial[180:]
        assert old[:143] == old[143:286]
    print("PASS")


if __name__ == "__main__":
    check()
