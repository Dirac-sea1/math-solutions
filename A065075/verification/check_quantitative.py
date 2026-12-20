"""Elementary checks for the logarithmic block size in QuantitativeDensity."""
from math import gcd
from random import Random


def strip_base(j):
    d=1
    for p in (2,5):
        while j%p==0:
            j//=p
            d*=p
    a=b=0
    v=d
    while v%2==0:
        a+=1
        v//=2
    while v%5==0:
        b+=1
        v//=5
    return j,d,a-b


def label_check():
    rng=Random(20261220)
    cases = roots = touched = maxload = 0
    for prime in (7,11,13,19,29,43,53,73,101,149):
        J=6*prime
        h=len(str(J-1))
        D=4*h
        r0=10*h
        Q=10**r0
        assert 100*(J+1)**5 < Q
        assert r0+49*(4*D+5)<=1039*h
        assert 10**(1100*h) > 10*(1+J*(J+1)//2)*10**(1039*h)
        assert {p*prime%6 for p in range(1,7)}==set(range(6))
        pars=[None]+[strip_base(j) for j in range(1,J+1)]
        for u in range(1,7):
            n=u*prime
            w,d,delta=pars[n]
            assert w in (prime,3*prime) and d<=5
            assert sum(gcd(w,pars[j][0]) for j in range(1,n))<=4*n
            for E in (0,1,10**65-1,10**128//9,rng.randrange(10**200)):
                a=rng.randrange(1000)
                b=rng.randrange(1000)
                def offsets(j):
                    return E+((a+j*b)//1000 if E>1 else 0)
                def active(j):
                    z,d,_=pars[j]
                    start=offsets(j)//d+1
                    inv=pow(z,-1,Q)
                    return {(-(start+i)*inv)%Q for i in range(z)}
                labels=active(n)
                assert len(labels)==w
                load={l:0 for l in labels}
                blocked=set()
                for j in range(1,n):
                    hits=active(j) & labels
                    assert len(hits)<=gcd(w,pars[j][0])
                    for l in hits:
                        load[l]+=1
                    if pars[j][-1]==delta:
                        blocked.update(hits)
                good=labels-blocked
                assert len(good)*12>=n and sum(load.values())<=4*n
                best=min(load[l] for l in good)
                assert best<=48
                maxload=max(best,maxload)
                cases+=1
                roots+=len(labels)
                touched+=sum(load.values())
    print("PASS labels",cases,roots,touched,maxload)


def exponent_checks():
    # Check the exponents of J after replacing t by its lower bound J^12000.
    assert (12000-2500)//2 > 12000//3+2
    assert (12000-2500)//2 > 2*100+2
    for h in (12,13,51,81):
        assert 1100*h<=1200*(h-1)
        assert 1203+1206+10<2500
        q=100*(h+1)
        p=(12000-2500)*(h-1)//2-3
        assert p>=2*q and h+p//2+10<p
        assert h+4000*(h-1)+50 < p
    print("PASS growth margins")


if __name__=="__main__":
    label_check()
    exponent_checks()
