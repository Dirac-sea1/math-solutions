"""Direct checks of the local formulas and counting margins in Density."""
from math import comb
from random import Random


def s(t):
    return sum(map(int,str(t)))


def exact_local():
    rng=Random(19573)
    positions=compatible=hits=examples=0
    J=19
    for k in (31,64,111):
        Q=10**len(str(k**3))
        for e in (0,1,10**(3*k)-3,10**(5*k)-2, rng.randrange(10**(4*k))):
            if (e+1)%3==0:
                e+=1
            for _ in range(4):
                # A larger power in small tests keeps a substantial guard set.
                low=Q*10000
                for _ in range(1000):
                    m=rng.randrange(10**(k-1),10**k)
                    pairs=[divmod(e+j*m,low) for j in range(J+1)]
                    if m%3 and all(200*J*k<r<low-200*J*k for _,r in pairs[1:]):
                        break
                else:
                    raise AssertionError("no guarded entry")
                hs=[s(top) for top,_ in pairs]
                rs=[r for _,r in pairs]
                for c in range((m-1)%9,100*k+1,9):
                    y=e
                    D=m-c
                    sigma=0
                    for j in range(J+1):
                        v=rs[j]-j*c+sigma
                        assert 0<=v<low and v==y%low
                        total=hs[j]+s(v)
                        assert total==s(y)
                        phase=pow(2,j,9)*(1+e)%9
                        assert (total+D)%9==phase
                        if phase==m%9:
                            compatible+=1
                            assert (c-s(v)-hs[j])%9==0
                            assert (total+D==m)==(c-s(v)==hs[j])
                            hits+=int(total+D==m)
                        positions+=1
                        sigma+=total
                        y+=D+total
                examples+=1
    assert examples==60 and hits>0
    print("PASS local data, positions, compatible, hits",examples,positions,compatible,hits)


def bounds():
    for J in (1,6,10,31,170,10**6,10**20):
        q=len(str((J+10)**100-1))
        # sum_(w>=q)(8J+504w+254)10^(-w)
        assert 100*(90*(8*J+504*q+254)+5040) < 81*10**q
        for p in (2*q,2*q+1,3*q,10*q):
            w=p//2
            assert 252*p<10**w and J*(10**p+126*p)<10**(14*w)
    for J in range(120,900):
        for r in range(6):
            assert sum(j%6==r and j%10!=0 for j in range(1,J+1))>=J//10
    for t in (400,900,1600,2500,3600,10000):
        # Test every end of the central range, with a rational lower bound.
        for j in range(t//2-int(t**0.5),t//2+int(t**0.5)+1):
            assert 1000*int(t**0.5)*comb(t,j) >= 2**t
    print("PASS subdivision, phase counts, binomial margins")


if __name__=="__main__":
    bounds()
    exact_local()
