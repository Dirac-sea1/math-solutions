"""Audit the constants and finite prefixes of the dyadic feedback claim."""
from bisect import bisect_right, insort
from fractions import Fraction as Q


def audit_constants():
    assert __debug__
    us = (Q(3,2), Q(21,10), Q(117,50), Q(5,2))
    fs = (Q(1,2), Q(1,4), Q(1,8), Q(1,8))
    for i in (1,2):
        assert 2*us[i] == 3 + Q(4,5)*us[i-1]
        assert us[i] >= Q(1,2)
    for c,b,rho in [(Q(4,5),Q(1,2),Q(2,9)),(Q(7,9),4,Q(9,40))]:
        rate = sum(f/(3+c*u) for f,u in zip(fs,us))
        assert rho < rate < Q(1,4) and 4+b*rate < 5
        print("coefficient",c,"lower density",rate,"above",rho,"by",rate-rho)
    c = 2*rho/(1-rho)
    assert c == Q(18,31)
    assert 1-c > 0 and 1-2*c < 0
    hh = Q(3,2)+(1-2*c)/2, Q(13,2)+(1-2*c)/2-(1-c)+4*c,5
    assert hh == (Q(44,31),Q(258,31),5) and 2*c-1 == Q(5,31)
    leading,linear,fixed = Q(4,11),5,Q(11,19)
    assert (leading + Q(1,2))*fixed == Q(1,2)
    assert leading*fixed**2+(1-fixed)**2/2 == Q(4,19)
    assert Q(11,2)*fixed - Q(1,2) == Q(51,19) < 3
    assert (leading+Q(1,2))/4 + Q(11,4) == Q(261,88) < 3
    k = 2*c-1
    a,b,d = hh[0]+k*Q(4,19),hh[1]+3*k,hh[2]+3*k
    assert (a,b,d) == (Q(856,589),Q(273,31),Q(170,31))
    assert 4*leading-a == Q(8,6479) > 0
    assert 2*linear-b == Q(37,31) > 0 and (2*linear-b)*5 > d
    for n in range(10):
        assert n*(n-1)//2 <= leading*n*n + linear*n
    print("exact feedback coefficients and induction margins PASS")


def audit_terms(N=4097):
    a = [0,1]
    birth = {1:1}
    old_odd = []
    h,K,H,T,A,D = [[0] for _ in range(6)]
    extra_loss = 0
    classes = [0]*4
    for i in range(1,N+1):
        d = a[i]
        x = 1
        failed = 0
        while x in birth or x+d in birth:
            failed += x not in birth
            x += 1
        y = x+d
        assert 1 <= x < 3*i and 2*d <= 5*i and 10*y <= 30*i + 8*d + 5
        s = min(3,((i+1)&-(i+1)).bit_length()-1)
        classes[s] += 1
        assert d <= (Q(3,2), Q(21,10), Q(117,50), Q(5,2))[s]*i
        q = bisect_right(old_odd,d)
        # Test the exact lower envelope at the left limits of its jumps and the end.
        for k,val in enumerate(old_odd):
            if val > 3*i:
                break
            assert 40*(k+5) >= 9*val
        assert 40*(bisect_right(old_odd,3*i)+5) >= 27*i
        incoming = direct = losses = 0
        for j in range(1,i):
            jx,jy = a[2*j],a[2*j+1]
            a_lost = jx<=d or jx-d in birth
            b_lost = jy<=d or jy-d in birth
            assert a_lost or b_lost
            losses += a_lost and b_lost and jy>d
            if jx>x:
                incoming += 1
                assert h[j] >= failed+1
                stamp = birth[x + a[j]]
                assert 1 < stamp < 2*j
                direct += stamp%2 and a[stamp-1] < x
        R_x = bisect_right(old_odd,x)
        assert x == failed+i+1-incoming+R_x
        assert failed+incoming <= i-1 and failed+q+losses <= i-1
        if i%2 == 0:
            j = i//2
            assert d == a[2*j] and losses >= T[j]-T[j-1]
            extra_loss += T[j]-T[j-1]
        h.append(failed)
        for L,inc in ((K,incoming),(H,failed),(T,direct),(A,x),(D,d)):
            L.append(L[-1]+inc)
        S = i*(i+1)//2-K[i]
        assert H[i] <= S-i and 31*A[i] >= 40*(H[i]+S-4*i)
        assert 11*H[i] <= 4*i*i+55*i and 19*K[i] <= 4*i*i + 57*i+57
        if i%2:
            m = i//2
            assert D[i] == 1+2*A[m]+D[m]
            assert 31*(H[i]+T[m]-T[m//2]) <= 44*m*m+5*K[m]+258*m+155
        a.extend((x,y))
        birth[x],birth[y] = 2*i,2*i+1
        insort(old_odd,y)
    assert extra_loss == T[N//2]
    print("through",N,"H K T",H[-1],K[-1],T[-1],"forced later losses",extra_loss,"classes",classes)
    print("PASS finite recurrence including base m=0 and both parities")


if __name__ == "__main__":
    audit_constants()
    audit_terms()
