"""Check the two high-score choices in UniformGaps at arbitrary offsets."""
from random import Random


def s(x):
    return sum(map(int,str(x)))


def v10(x):
    assert x>0
    return len(str(x))-len(str(x).rstrip("0"))


def run(k,m,e):
    X=10**(k+1)
    assert len(str(m))==k and 0<=e<X+9*X**4 and (e+1)%3
    ell=len(str(2*k))
    b=3*ell+4
    Q=10**b
    T=500*k*k
    assert 4*(k+5)*T<Q and 300*ell+8<=37*k
    data={}
    ordinary=carried=exceptional=trials=0
    for j in range(1,k+6):
        x=e+j*m
        u=(x+T)//Q
        if u*Q>=x-T:
            data[j]=(u,v10(u))
        else:
            data[j]=(None,0)
    for n in range(k,k+6):
        r=pow(2,n,9)*(1+e)%9
        boundary,delta=data[n]
        if boundary is None:
            ordinary+=1
        else:
            carried+=1
            earlier=[j for j in range(1,n) if data[j][1]>=delta+4*ell]
            assert len(earlier)<=1, (k,m,e,n,Q,delta,ell,earlier[:4],[data[j] for j in earlier[:2]],data[n])
            exceptional+=len(earlier)
            assert sum(data[j][1] for j in range(1,n))<=n*(delta+4*ell)+7*k

        def try_D(value):
            D=value+(1-value)%9
            assert abs(D-m)<=100*k and D%9==1
            y=e
            for j in range(n):
                assert y<X**6 and abs(y-e-j*m)<T
                y+=D+s(y)
            assert abs(y-e-n*m)<T
            jump=D+s(y)
            assert jump%9==r
            return y,jump

        for sign in (1,-1):
            M=m+sign*200*ell
            if boundary is None:
                y,jump=try_D(M-s((e+n*m)//Q))
            else:
                y1,f1=try_D(M-s(boundary-1)-100*ell)
                y2,f2=try_D(M-s(boundary)+100*ell)
                assert y2>y1
                jump=f1 if y1<boundary*Q else f2
            assert abs(jump-M)<200*ell
            assert 0<sign*(jump-m)<400*ell
            trials+=1
    return [ordinary,carried,exceptional,trials]


def main():
    rng=Random(85422)
    counts=[0]*4
    for k in (100,101,149,203):
        base=8*10**(k-1)
        for j0 in (1,k//3,k-1,k+3):
            for div in (1,3,7):
                m=base//div+rng.randrange(-10*k,10*k)
                e=10**(2*k)-j0*base//div+rng.randrange(-100*k,100*k)
                e+=int((1+e)%3==0)
                counts=[a+b for a,b in zip(counts,run(k,m,e))]
        for _ in range(4):
            m=rng.randrange(10**(k-1),10**k)
            e=rng.randrange(10**(4*k))
            e+=int((1+e)%3==0)
            counts=[a+b for a,b in zip(counts,run(k,m,e))]
    assert all(counts)
    print("PASS ordinary, boundary, exceptional index, both signs",*counts)


if __name__=="__main__":
    main()



