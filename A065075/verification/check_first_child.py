"""Check the no-loss identity and cap counting on finite input."""
from collections import defaultdict
from random import Random


def s(x):
    return sum(map(int,str(x)))


def orbit():
    end = 10**7
    cross = [1]
    x = 1
    while x<end:
        x += s(x)
        if x>=len(cross)*100:
            cross.append(x)
    exits=defaultdict(set)
    zeros=defaultdict(set)
    pairs=equal=passed=0
    for k in range(2,7):
        power=10**k
        for P in range(1,end//power):
            d=s(P)
            e=cross[(P+1)*power//100]-(P+1)*power
            assert e<d+9*k<95
            exits[d,k].add(e)
            if P%10==0:
                zeros[d,k].add(e)
                assert s((P+1)*power+e)==d+1+s(e)
                passed+=1
        if k>=3:
            for d in range(1,9*(7-k)+1):
                a=exits[d,k]
                b=exits[d,k-1]
                c=zeros[d,k-1]
                assert a and len(a)<=len(c) and c<=b
                assert a<=exits[d+9,k-1]
                if len(a)==len(b):
                    assert c==b
                    equal+=1
                pairs+=1
    assert equal>0
    print("PASS child-zero prefixes, comparisons, equalities",passed,pairs,equal)


def caps():
    rng = Random(908613)
    for W in (0,1,8,9,26):
        U=1000
        F=list(range(950,1001))
        kmax=200000
        C=20*kmax
        k0=len(str(C-1))
        assert 10**k0>=C>U+9*kmax
        upper=sum(d+9*k0-1 for d in F)
        size=9*kmax-(U+9*k0)+1
        assert size>(W+1)*(1+upper)
        excluded=set()
        for d in F:
            for k in rng.sample(range(k0,kmax),d+9*k0-1):
                B=d+9*k
                if U+9*k0<=B<=9*kmax:
                    excluded.add(B)
        assert len(excluded)<=upper
        sentinels=[U+9*k0-1]+sorted(excluded)+[9*kmax+1]
        assert max(j-i-1 for i,j in zip(sentinels,sentinels[1:]))>=W+1
    print("PASS cap counts",5)


if __name__=="__main__":
    orbit()
    caps()
