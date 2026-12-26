"""Independent unnormalized exhaustive check of the prepend excursion claim.

Use all six labelings, encode words as tuples and branch on a successful
cut in increasing order. Every intervening higher-priority trial contributes
a constraint, even if visibly blocked. Keep only a prefix antichain after
reversal of the variable part. The final 11 letters are constant.
"""
from collections import Counter,defaultdict
from itertools import product

A=(0,1,2)
layers=(44,15,9,7,10,13,11,9,17,21,21,27,25,26,13,15,
        16,25,23,23,30,27,28,13,14,14,21,15,12,19,14,14,0)


def ok(w):
    # Use a dot string for each distance, tracking length of an equality run.
    for step in range(1,len(w)//2+1):
        same=0
        for left,right in zip(w,w[step:]):
            if left!=right:
                same=0
            else:
                same+=1
                if same==step:
                    return False
    return True


def roots():
    # All adjacent-different words, without normalizing any colors.
    for a in A:
        for changes in product((1,2),repeat=11):
            state=[a]
            for delta in changes:
                state.append((state[-1]+delta)%3)
            if ok(tuple(state)):
                yield tuple(state[:1]),tuple(state[1:])


def test():
    by_color=defaultdict(Counter)
    depth=Counter()
    steps=Counter()
    def visit(x,s,forbidden):
        depth[len(x)]+=1
        by_color[s[:2]][len(x)]+=1
        assert len(s)==11 and ok(x+s)
        assert not any(x[::-1][:len(v)]==v for v in forbidden)
        trial=[]
        for i in range(1,len(x)+1):
            a=3-x[i-1]-(x[i] if i<len(x) else s[0])
            assert a in A
            w=x[:i]+(a,)+x[i:]
            trial.append(w)
        for j,u in enumerate(trial):
            if not ok(u+s):
                continue
            if any(u[::-1][:len(v)]==v for v in forbidden):
                continue
            assert len(x)<32 and j+1<=8
            steps[j+1]+=1
            add={w[::-1] for w in trial[j+1:]
                 if not any(w[::-1][:len(v)]==v for v in forbidden)}
            visit(u,s,forbidden|add)
    for x,s in roots():
        visit(x,s,set())
    assert len(by_color)==6
    for start,n in by_color.items():
        assert tuple(n[i] for i in range(1,34))==layers
    assert max(steps)==8 and max(depth)==32
    print("initial 12-words",depth[1],"total paths across all layers",sum(depth.values()))
    print("maximal depth incl first prepend",max(depth),"maximum positive cut",max(steps))
    print("steps by cut",sorted(steps.items()))
    print("all labelings agree",len(by_color),"first pairs")
    print("PASS finite over-approximation only. No common hidden suffix is required.")
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    test()
