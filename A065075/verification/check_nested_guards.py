"""Scaled checks for the candidate intervals and guard order in NestedGuards."""
from random import Random


def s(z):
    assert z>=0
    return sum(map(int,str(z)))


def depth(B,U):
    return U+len(str(B**4-1))


def check_sizes():
    total=0
    for U in (30,100,120):
        for B in (10*U+1,10**30,10**300,10**1000):
            while B>10*U:
                d=depth(B,U)
                assert d<=B//2
                assert 10**(d-U)>=B**4
                assert 10**(d-d//2) >= 10**(U//2)*B*B
                B=d
                total+=1
    assert total>12
    print("PASS decreasing depths",total)


def check_cells():
    rng=Random(650751)
    count=trials=0
    U,R=30,1000
    assert R<=10**(U//10)
    for b in (400,601):
        d=depth(b,U)
        assert d<=b//2
        Q=10**b
        V=10**d
        span=10**(d//2)
        for J in (2,5,7):
            for _ in range(3):
                m=rng.randrange(Q//10,Q)
                e=rng.randrange(Q)
                A=rng.randrange(1000,2000)
                scores=[s((e+i*m)//Q)+rng.randrange(500,5000)
                        for i in range(J+1)]
                E=J*(18*b+R)
                left=m-m%span
                right=left+span-1
                residues=[(e+j*left)%Q for j in range(J+1)]
                high=[(residues[j]-j*A+sum(scores[:j]))//V for j in range(J+1)]
                for j in range(1,J+1):
                    ref=residues[j]-j*A+sum(scores[:j])
                    assert E<ref%V<V-E-J*span
                    assert E<ref<Q-E-J*span
                g=s(high[J])
                lo=A+g
                hi=lo+9*d+R
                assert A<=lo<=hi<=A+9*b+R
                for a in (left,m,right):
                    values=[A,A+9*b+R-1,lo,hi-1,lo+R-1]
                    values.extend(rng.randrange(lo,lo+R) for _ in range(6))
                    for c in values:
                        for j in range(J+1):
                            if j==0:
                                prev=0
                            v=(e+j*a)%Q-j*c+prev
                            assert v//V==high[j]
                            assert abs(v-((e+j*a)%Q-j*A+sum(scores[:j])))<=E
                            prev+=scores[j]+s(v)
                        if lo<=c<lo+R:
                            assert abs(c-s(v)-A)<=2*R
                            trials+=1
                        count+=1
    print("PASS localized cells and terminal candidates",count,trials)


if __name__=="__main__":
    check_sizes()
    check_cells()
