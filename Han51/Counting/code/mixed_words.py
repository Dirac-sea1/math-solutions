"""Finite 14-bit matching check and an illustrative mixed-coefficient test."""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

a = run_path(str(Path(__file__).with_name("word_checks.py")))
act,step_word,Jet = a["act"],a["step_word"],a["Jet"]
identity = (0,1,2,3)
tangent_identity = (1,2,4,8,16,32)


def graph():
    states = a["base_graph"](3)
    assert len(states)==502
    index = {s:i for i,s in enumerate(states)}
    engine = Jet(4,5)
    edges = []
    for r,base in states:
        pair = []
        for bit in (0,1):
            t,child,M = step_word(engine,r,base,str(bit),3)
            A,B,C,D = M
            perm = tuple(act(M,z,4) for z in range(4))
            assert sorted(perm) == list(identity)
            pair.append((index[t,child],perm,(A*D-B*C)%4,a["columns"][r][bit]))
        edges.append(pair)
    return edges


@lru_cache(None)
def tangent(left,right):
    return tuple(a["matrix_action"](left,x) for x in right)


@lru_cache(None)
def compose(left,right):
    return tuple(left[i] for i in right)


def follow(sig,edge):
    _,p,d,L = sig
    state,q,e,R = edge
    return state,compose(q,p),e*d%4,tangent(R,L)


def other(sig):
    state,p,d,L = sig
    return state,tuple((z+2)%4 for z in p),d,L


def initial(state):
    return state,identity,1,tangent_identity


def matched(edges,state):
    paths = Counter({initial(state):1})
    for _ in range(14):
        nxt = Counter()
        for sig,count in paths.items():
            for edge in edges[sig[0]]:
                nxt[follow(sig,edge)] += count
        paths = nxt
    assert sum(paths.values()) == 2**14
    return sum(min(count,paths[other(sig)]) for sig,count in paths.items())


def one_pair(edges,state):
    seen = {}
    for j in range(2**14):
        word = format(j,"014b")
        sig = initial(state)
        for digit in word:
            sig = follow(sig,edges[sig[0]][int(digit)])
        if other(sig) in seen:
            return (seen[other(sig)],word),sig[0]
        seen[sig] = word
    raise AssertionError("No matching pair")


def mobius(values,m):
    v = values.copy()
    for j in range(m):
        for i in range(2**m):
            if i&(1<<j):
                v[i] -= v[i^(1<<j)]
    return v


def sample(edges):
    # Illustrative checks, not a substitute for the Taylor and Boolean proofs.
    m,bits = 6,9
    state,pairs = 0,[]
    for _ in range(m):
        pair,state = one_pair(edges,state)
        pairs.append(pair)
    engine = Jet(bits+1,bits+2)
    nodes = [(2,engine.initial(),0)]
    for pair in pairs:
        new = []
        for word in pair:
            for t,b,z in nodes:
                r,c,M = step_word(engine,t,b,word,bits)
                new.append((r,c,act(M,z,2**(bits-1))))
        nodes = new
    assert len({r for r,_,_ in nodes})==1
    for c in zip(*(g for _,g,_ in nodes)):
        for i,v in enumerate(mobius(list(c),m)):
            if i:
                assert v%(2**(i.bit_count()+2)) == 0
    z = [item[2] for item in nodes]
    assert all((v-z[0])%2==0 for v in z)
    f = [((v-z[0])//2)%(2**(bits-2)) for v in z]
    for i,v in enumerate(mobius(f,m)):
        j = i.bit_count()
        if j==1:
            assert v%2==1
        if j>1:
            assert v%(2**max(2,j-1))==0
    for k in range(1,m+1):
        poly = mobius([comb(v,k)%2 for v in f],m)
        for i,t in enumerate(poly):
            if i.bit_count()>=k:
                assert t%2 == int(i.bit_count()==k)
    print("PASS: 64 switch choices at nine-bit state precision, Boolean top forms 1..6.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    a["check_parity"]()
    a["check_tangent"]()
    edges = graph()
    counts = [matched(edges,j) for j in range(len(edges))]
    assert min(counts)>=12288 and all(c%2==0 for c in counts)
    print("PASS: matched words among 16384, over",len(edges),"starts. Min/max:",
          min(counts),max(counts))
    sample(edges)
