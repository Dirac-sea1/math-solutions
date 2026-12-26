"""Upper bounds for a rightmost-insertion excursion after a prepend."""
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled, without -O or -OO.")


def free(w):
    for p in range(1, len(w)//2+1):
        for start in range(len(w)+1-2*p):
            if w[start:start+p] == w[start+p:start+2*p]:
                return False
    return True


def solve(k):
    # Fix the first two letters of the immutable word by renaming.
    # No move below relies on a particular order of the alphabet.
    states = [(c+s, ()) for tail in product("012", repeat=k-2)
              for s in ["01"+"".join(tail)] if free(s)
              for c in "12" if free(c+s)]
    sizes = [len(states)]
    max_cut = 0
    while states:
        nxt = []
        for w, rejected in states:
            assert len(w) == k+len(sizes)
            skipped = []
            for i in range(len(w)-k, 0, -1):
                (a,) = set("012") - {w[i-1], w[i]}
                v = w[:i]+a+w[i:]
                if not free(v) or v.endswith(rejected):
                    continue
                max_cut = max(max_cut, i)
                nxt.append((v, rejected+tuple(skipped)))
                skipped.append(v)
        states = nxt
        sizes.append(len(states))
    return sizes, max_cut


if __name__ == "__main__":
    for k, expect in [(6, 36), (11, 32)]:
        sizes, max_cut = solve(k)
        print("width", k, "layers", sizes)
        print("gap bound", len(sizes)-1, "maximum cut", max_cut)
        assert len(sizes)-1 == expect and max_cut == 8
