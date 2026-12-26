"""Verify the block construction, including all large witness repetitions.

Input is the independently regenerated two-column OEIS table. A long
finite check corroborates the witnesses. The proof of infinite extension
uses the synchronization argument in the accompanying note.
"""
from hashlib import sha256
from itertools import product
import json
import sys


def check(c):
    if not c:
        raise ValueError("block audit failed")


def squarefree(w):
    # Store positions in two masks. A square of period p has p
    # consecutive agreeing pairs of letters at distance p.
    a,b=(sum((v==c)<<k for k,v in enumerate(w)) for c in '12')
    for p in range(1,len(w)//2+1):
        agree=~((a^(a>>p))|(b^(b>>p))) & ((1<<(len(w)-p))-1)
        r=1
        while r<p and agree:
            d=min(r,p-r)
            agree &= agree>>d
            r+=d
        if agree:
            return False
    return True


def main():
    data=sys.stdin.buffer.read()
    check(sha256(data).hexdigest()=='6de30f2439a64b8941321e938a2fddbd4867e50c850ee8d6ad0c6cb0905469b5')
    P=data.decode("ascii").splitlines()[207].split()[1][:207]
    Q=P[:179]+'3'+P[179:]
    check(len(P)==207 and squarefree(Q))
    candidates=[]
    for i in range(1,208):
        for c in '123':
            if squarefree(Q[:i]+c+Q[i:]):
                candidates.append((i,c))
    check(len(candidates)==16)
    tail='1232131213231'
    base=Q+tail
    blocks={0:base,-1:'3'+P+tail}
    for j,(i,c) in enumerate(candidates+[(208,'3')],1):
        blocks[j]=base[1:i]+c+base[i:]
    check(len(set(blocks.values()))==19)
    check(all(len(x)==221 for x in blocks.values()))
    check(blocks[-1][1:]==base[:179]+base[180:])
    for j,(i,c) in enumerate(candidates+[(208,'3')],1):
        check(all(u[i-1:]!=blocks[j][i-1:] for k,u in blocks.items() if j!=k))
        check(all(u[:i]!=blocks[j][:i] for k,u in blocks.items() if j!=k and k>0))
    edges=[(k,1) for k in (0,-1)]+[(x,y) for x,y in product(range(1,18),repeat=2) if x!=y]
    check(len(edges)==274)
    split=0
    for x,y in edges:
        t=blocks[x]+blocks[y]
        check(squarefree(t))
        check([i for i in range(438) if t[i:i+5]=='13121']==[212,433])
        # Enumerate starts in the first block. If the square extends
        # into the third and cuts the one complete marker at its
        # midpoint, then its known parts must already disagree.
        for start in range(221):
            for middle in range(434,438):
                p=middle-start
                if p>224 or p==221:
                    continue
                check(start+2*p>442)
                check(any(t[k]!=t[k-p] for k in range(middle,442)))
                split+=1
    check(split==9316)
    # Binary carries construct the label string in segments.
    labels=''
    for j in range(1,17):
        labels=labels+chr(j)+labels
    check(all(ord(c)==(n&-n).bit_length() for n,c in enumerate(labels,1)))
    prefix=base+''.join(blocks[ord(c)] for c in labels)
    check(len(prefix)==221*(1<<16))
    periods=[]
    for r,(i,c) in enumerate(candidates):
        length=221<<r
        left=prefix[1:i]+c+prefix[i:length]
        check(left==prefix[length:2*length])
        periods.append(length)
    print(json.dumps(dict(cuts=candidates,periods=periods,blocked_trials=621,
                          tested_prefix_length=len(prefix),split_tests=split,
                          prefix_digest=sha256(prefix.encode('ascii')).hexdigest()),indent=2))


if __name__=='__main__':
    main()
