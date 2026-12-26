"""Small exact inputs and negative controls for the registered rise tests.

Local partial evidence only. No finite maximum is extrapolated.
"""

if not __debug__:
    raise SystemExit("Enable assertions")

Q = [0, 0, 28]
for k in range(3, 18):
    Q.append((1 << k) * (Q[-1] + 1))


def direct(limit):
    a = bytearray([0, 1, 1])
    for j in range(3, limit+1):
        left = (j-2)//a[j-2]
        right = (j-1)//a[j-1]
        assert 0 < left < j and 0 < right < j
        a.append(a[left]+a[right])
    return a


def strip(k, i):
    if k == 2:
        assert 28 <= i <= 32
        return int(i in (29,30,32))
    assert Q[k] <= i < Q[k] + Q[k-1]+1
    phase = (i-Q[k])%3
    return 0 if phase == 0 else strip(k-1, (i-phase)//(1 << k))


def certificate(k,y):
    p = 1 << k
    P = 2*p
    d = P+1
    c = 2 if k%4 == 0 else 1
    N = p*y+c
    b = (N-2)//d
    t = N-b
    x = d*t
    n = x-2
    H = x-P*N
    z = t//p
    assert k%4 in (0,2,3) and (c == 2 or b%3 == 0)
    assert (y-Q[k-1])%3 == 1
    assert strip(k-1,y) == 1 and strip(k-1,z) == 1
    assert (t-1-Q[k])%3 == 0 and Q[k]+12 < t < N
    assert N < Q[k]+Q[k-1]+1 and x <= (P+2)*(Q[k]+1)
    assert 6 <= t%p <= p-6 and 8 <= H <= P-4
    assert x//P == n//P == N
    assert [strip(k,i) for i in range(t-4,t+1)] == [0,1,1,0,1]
    if c == 2:
        assert [strip(k,i) for i in range(N-5,N+1)] == [0,0,0,0,1,1]
    else:
        assert [strip(k,i) for i in range(N-1,N+1)] == [0,1]
    # Re-evaluate the actual two possible active options from two
    # guaranteed zero samples at the start of the local certificate.
    start = d*(t-4) if c == 2 else P*N-2
    assert P*(Q[k]+1) <= start and start+4 < x
    assert all(strip(k,j//P) == strip(k,j//d) == 0
               for j in [start,start+1])
    h = [0,0]
    for j in range(start+2,x):
        v = h[-1]+h[-2]
        h.append(strip(k,j//(P+v)) if v <= 1 else 0)
    assert h[-3:] == [0,1,0]
    print("certified early witness", k, t-1, x)


def controls(a):
    def rises(r,upper):
        return [q for q in range(upper) if a[q]==r and a[q+1]==r+1]
    def lift(q,r,d):
        x = d*(q+1)
        return (a[q]==r and a[q+1]==r+1 and a[x-1]==a[x]==d)

    low = rises(10,2048)
    assert len(low)==18 and not any(lift(q,10,21) for q in low)
    assert lift(3779,16,33) and (33*3780-2)//32 < Q[4]+Q[3]+1
    # The first omitted exponent class already has late witnesses.
    rs = rises(32,2*(1<<21))
    cutoff = Q[5]+Q[4]+1
    early = [q for q in rs if (65*(q+1)-2)//64 < cutoff]
    assert len(early)==312 and not any(lift(q,32,65) for q in early)
    assert lift(122880,32,65)
    assert (65*122881-2)//64 >= cutoff
    print("r=10 outside range",len(low),"r=32 early rises",len(early),
          "valid later q",122880)
    # Verify distinct obstructions to naive converses in the merged domain.
    short = spurious = None
    for j in range(1,500000):
        d = a[j]
        if d < 22 or d%2 or a[j+1]!=d or a[j+2]!=d+1:
            continue
        r = d//2
        if r & (r-1)==0:
            continue
        assert (j+1)%d == 0
        q = (j+1)//d-1
        if lift(q,r,d):
            if a[j-1]!=d and not short:
                short = (r,q,j)
        elif not spurious:
            spurious = (r,q,j,a[q],a[q+1])
    assert short == (13,1265,32915) and spurious == (13,1121,29171,14,13)
    print("successful even pair without preceding equal term",short)
    print("unbalanced even pair end",spurious)



if __name__=="__main__":
    a = direct(8000000)
    controls(a)
    for k in range(3,7):
        for i in range(Q[k],Q[k]+Q[k-1]+1):
            assert a[i] == (1<<k)+strip(k,i)
    for k,y in [(6,120292),(7,7667867),(8,979460261)]:
        certificate(k,y)
