"""Rational-label and margin checks for PartitionSigns and PartitionLift.

The finite subcover for all real slopes is an analytic argument.
Here T and rho are symbolic in the proof, and trial values in the
margin check are inputs to inequalities only.
"""
from fractions import Fraction
from random import Random

if not __debug__:
    raise RuntimeError("enable assertions")


def ds(x):
    return sum(map(int,str(x)))


def factor(n):
    q = n
    a = b = 0
    while q%2 == 0:
        a += 1
        q //= 2
    while q%5 == 0:
        b += 1
        q //= 5
    return n//q,q,max(a,b)


def labels(A,u,signs):
    work = []
    D = 0
    for a,b,s in zip(A,u,signs):
        d,w,f = factor(b)
        D = max(D,f)
        j = (-a)%d or d
        for t in range(j,b+1,d):
            work.append(((a+t)//d,w,s))
    assert sum(s for a,w,s in work) == factor(u[0])[1]

    def classes(l):
        base = 10**l
        inverses = {w:pow(w,-1,base) for w in set(w for a,w,s in work)}
        sums = {}
        for a,w,s in work:
            z = -a*inverses[w]%base
            sums[z] = sums.get(z,0)+s
        return sums

    l = 1
    steps = 0
    while True:
        steps += 1
        low = classes(l)
        high = classes(l+D+3)
        if len(low) == len(high):
            break
        l += D+3
    assert steps <= len(work)
    v0,cnt = next((v,c) for v,c in high.items() if c != 0)
    modulus = 10**(l+D+3)
    differences = []
    for translate in (0,7*modulus):
        row = []
        for k in (0,1):
            x = v0+10**(l+D+k)+translate
            dx = sum(s*(ds(a+b*(x+1))-ds(a+b*x)) for s,a,b in zip(signs,A,u))
            row.append(dx)
        assert row[1]-row[0] == -9*cnt
        assert any(row)
        differences.append(row)
    assert differences[0] == differences[1]
    return len(work),steps


def rational():
    rng = Random(65075)
    cases = nlabels = repeat = 0
    for neg,pos in [([1,1,1],[3]),([7,7]+[1]*7,[21]),
                    ([11]*6+[3]+[7]*20+[1]*22,[231]),
                    ([3]+[1]*7,[1]*3+[7])]:
        for p,q in [(1,10),(1,1),(2,9),(5,9),(8,9),(9,10),(10,11),(25,27)]:
            assert sum(neg) == sum(pos)
            u = [q]+[p*k for k in neg+pos]
            signs = [1]+[-1]*len(neg)+[1]*len(pos)
            for baseline in (0,1,10**50-1,10**80,10**13):
                A = [baseline if baseline != 10**13 else rng.randrange(10**64)
                     for _ in u]
                size,reps = labels(A,u,signs)
                nlabels += size
                repeat = max(repeat,reps)
                cases += 1
    print("PASS rational groups, active labels, maximum refinement checks",
          cases,nlabels,repeat)


def margins():
    # Check the constants with exact rationals, not approximate logarithms.
    assert Fraction(6**3,10**5) > Fraction(4,100)**2
    assert Fraction(1,100)**4 > Fraction(10**5,10**20)
    cases = 0
    for a in (4,8,32,282,1000):
        L = 100*a
        # crude integer comparisons suffice for the excluded intervals
        assert 8*a**7*10**10 < 10**(L//2)
        assert 40*a*(a+3) + a*(a+3)+2 < 10**(L//2)
        assert 50*a+2*a+2 < 10**L
        for T in (1,10,100000,10**70):
            B = 1000*a*(T+L+1)
            C = 10**5*a**3*(T+L+1)
            assert 9*B-18*a*T >= 2*(27*L+1)
            assert 9*B+18*a*T <= 18*(B-3*L-1)+2
            assert 9*a*(10*a+10)+1 < 200*a*a
            assert B > 2*L+10
            for n in (B,B+1,100*B):
                m = C*n-n-B
                assert m-T > T*200*a*a*n
                assert 81*a*C*n+10*a*C*n+1+14*a*n < 200*a*C*n
                assert 200*a*C*n*10*a <= 10**4*a*a*C*n
                for x in (Fraction(1,100),Fraction(1,10**57)):
                    err = x/(10*a)
                    assert a*err/(1-err) <= x
                cases += 1
    print("PASS symbolic margin samples",cases)


if __name__ == "__main__":
    rational()
    margins()
