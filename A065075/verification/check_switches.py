"""Local mixed differences and jointly assembled affine digit-sum switches."""
from decimal import Decimal
from itertools import product
from math import gcd
from random import Random


def digit(n):
    assert n>=0
    return sum(Decimal(n).as_tuple().digits)


def factor(j):
    w=j
    a=b=0
    while w%2==0:
        w//=2
        a+=1
    while w%5==0:
        w//=5
        b+=1
    return a,b,w,j//w


def make_switch(n, offsets):
    J=len(offsets)-1
    assert 1<=n<=J and n%10
    factors=[None]+[factor(j) for j in range(1,J+1)]
    D=max(1,max(max(f[:2]) for f in factors[1:]))
    a,b,w,d=factors[n]
    labels=[]
    for j in range(1,n+1):
        u,v,r,s=factors[j]
        for h in range(1,j+1):
            y=offsets[j]+h
            if y%s==0:
                labels.append((j,h,y//s,r,u-v))
    assert sum(j==n for j,*_ in labels)==w
    r=len(str(100*(J+1)**5))
    def roots(depth):
        M=10**depth
        return [(-val*pow(mul,-1,M))%M for _,_,val,mul,_ in labels]
    small=roots(r)
    # Exhaust the candidate labels instead of using the rational construction.
    candidates=[i for i,t in enumerate(labels)
                if t[0]==n and not any(j!=i and x==small[i] and labels[j][4]==a-b
                                        for j,x in enumerate(small))]
    assert candidates
    chosen=candidates[0]
    for _ in range(len(labels)+1):
        large=roots(r+4*D+5)
        if len(set(small))==len(set(large)):
            break
        small=large
        r+=4*D+5
    else:
        raise AssertionError("unstable")
    m=r+4*D+5
    base=large[chosen]+0
    x=[base+2**(r+D+b+i)*5**(r+D+a+j)
       for i,j in ((0,0),(1,1),(0,1),(1,0))]
    assert len(set(x+[z+1 for z in x]))==8
    g=m+4+2*len(str(J))
    B=10**g
    for shift in range(1+J*(J+1)):
        inputs=[z+shift*10**m for z in x]
        if all((offsets[j]+j*min(inputs))//B==(offsets[j]+j*(max(inputs)+1))//B
               for j in range(1,J+1)):
            break
    else:
        raise AssertionError("no carry interval")
    assert max(inputs)+1<B
    def scores(j,z):
        return digit((offsets[j]+j*z)%B)
    for j in range(1,n+1):
        changes=[scores(j,z+1)-scores(j,z) for z in inputs]
        assert sum(changes[:2])-sum(changes[2:])==(-9 if j==n else 0)
    return g,inputs


def isolated():
    rng=Random(112975)
    tests=0
    for J in (6,13,24,35):
        B=10**300
        for n in range(1,J+1):
            if n%10==0:
                continue
            for E in (0,1,10**50-1,B//3,B-1,rng.randrange(B)):
                for choose in (0,1,2):
                    offsets=[E+(0 if choose==0 else j if choose==1 else rng.randrange(j+1))
                             for j in range(J+1)]
                    make_switch(n,offsets)
                    tests+=1
    print("PASS local switches",tests)


def assembled():
    J=7
    b=12
    M=10**8
    changes=[]
    position=b
    for n in range(1,J+1):
        g,x=make_switch(n,[0]*(J+1))
        assert J*(max(x)+1)<10**g
        low=high=0
        for j,z in enumerate(x):
            low+=(z+int(j<2))*10**position
            high+=(z+int(j>=2))*10**position
            position+=g
        assert (high-low)%9==0
        M+=low
        changes.append(high-low)
    table={}
    for bits in product((0,1),repeat=J):
        value=M+sum(delta*b for b,delta in zip(bits,changes))
        assert value%9==M%9 and value%10**b==10**8
        assert all(value*j%10**b==10**8*j for j in range(J+1))
        table[bits]=[digit((value*j)//10**b) for j in range(J+1)]
    count=0
    for bits,scores in table.items():
        for n in range(1,J+1):
            if bits[n-1]:
                continue
            other=bits[:n-1]+(1,)+bits[n:]
            assert table[other][:n]==scores[:n]
            assert table[other][n]==scores[n]+9
            count+=1
    print("PASS joint options, individual bit changes",len(table),count)


if __name__=="__main__":
    isolated()
    assembled()
