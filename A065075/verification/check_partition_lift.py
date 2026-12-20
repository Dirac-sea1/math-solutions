"""Check the affine congruences, nested quotient selection and literal paths.

The monotone test uses prescribed slowly varying Z increments. The
literal test builds legitimate starting offsets for shorter digit
blocks, then follows the original local rule without interpolation.
Neither is a numerical estimate of the asymptotic sign constants.
"""
from fractions import Fraction

if not __debug__:
    raise RuntimeError("enable assertions")


def ds(x):
    assert x >= 0
    return sum(map(int,str(x)))


def digit_word(s):
    a, b = divmod(s,9)
    return (b+1)*10**a-1


def residue(t, V):
    return t.numerator * pow(t.denominator,-1,V)%V


def pattern(A):
    # Each residue class mod d is (d,h). Build the 231 partition by
    # removing classes from a pool of uncovered integers.
    if A == 3:
        pairs = [(3,i) for i in range(3)]
    elif A == 21:
        pairs = [(21,i) for i in range(0,21,3)]+[(3,1),(3,2)]
    elif A == 231:
        pairs = [(77,0)]+[(21,i) for i in range(3,21,3)]
        pairs += [(33,i) for i in range(33) if i%3 and i%11]
        used = [j for d,h in pairs for j in range(h,A,d)]
        assert len(used) == len(set(used))
        pairs += [(A,i) for i in sorted(set(range(A))-set(used))]
        assert len(pairs) == 49
    else:
        raise ValueError(A)
    return [(-1,A//d,Fraction(-h,d)) for d,h in pairs]+[(1,A,Fraction(0))]


def parameters(terms,G,h,u,d,B,R):
    U = 10**u
    e = 0
    while 10**e*d < G*U:
        e += 1
    V = 10**(B+e)
    H = [10**h]
    P = 0
    for j,t in enumerate(R):
        H.append(H[-1]*10**t)
        if terms[j][0]<0:
            P += t
    assert max(B+e,u) < min(R)
    A = G*sum(s*c*H[j] for j,(s,c,t) in enumerate(terms))
    assert A%9 == 0 and A > 0
    S = sum(s for s,c,t in terms)
    assert S%2 == 0
    m = h-u-B
    center = 9*((1+S)*m+B)//2
    D = A-9*P-9*(B+e)*(S//2)+d-center
    return V,H,A,P,S,m,center,D


def literal_paths():
    cases = steps = 0
    for top in (3,21,231):
        terms = pattern(top)
        h,u,d,B = 23,5,137,6
        r = len(terms)-1
        R = [h+1+j for j in range(1,r+1)]
        U = 10**u
        W = 10**(2*(h+sum(R))-1)
        for G in (1,70,10**5):
            V,H,A,P,S,m,center,D = parameters(terms,G,h,u,d,B,R)
            # Put the top clock at one. All the lower signs are negative.
            z0 = pow(top,-1,V)
            base = H[0]//10+U
            need = 2-center
            x = H[-1]+base
            for j,(s,c,t) in enumerate(terms[:-1]):
                assert s == -1
                low = (c*z0+residue(t,V))%V
                assert low+c*G*(U//d+3)<V
                room = R[j]-(len(str(V))-1)
                take = min(9*room,need)
                q = digit_word(take)*V+low
                need -= take
                assert 0 <= q < 10**R[j]
                x += H[j]*(10**R[j]-1-q)
            assert need == 0
            for z in (1,d//2,d-4):
                t = z+int((D+x-z)%3 == 0)
                x0 = x-t
                assert 0 <= x0 < D+9*(2*(h+sum(R))-1) < W
                assert (D+x0)%3
                first = D+ds(x0)
                assert first == A+d-1+ds(U-t)
                y = first-A-t
                assert 0 <= y < d+9*u and (d+y)%3
                xi = x0+first
                i = 1
                while y < U:
                    assert xi == x0+i*A+y+t and xi < W
                    jump = D+ds(xi)
                    assert jump == A+d+ds(y)
                    assert jump%3
                    xi += jump
                    y += d+ds(y)
                    i += 1
                    steps += 1
                cases += 1
    print("PASS literal paths and matched jumps",cases,steps,flush=True)


def ceildiv(x,y):
    return -((-x)//y)


def inverse_cell(aa,bb,dd,q):
    # Integral times with q <= (aa+bb*i)/dd < q+1, either sign of bb.
    if bb > 0:
        return ceildiv(q*dd-aa,bb), ((q+1)*dd-1-aa)//bb
    return ceildiv(aa-(q+1)*dd+1,-bb), (aa-q*dd)//(-bb)


def nested_intervals():
    seen = [0,0,0]
    cases = levels = samples = 0
    mixed = [(-s,c,t) for s,c,t in pattern(3)] + pattern(21)
    for terms in (pattern(3),pattern(21),pattern(231),mixed):
        n,h,u,d,B = 4,16,4,149,4
        r = len(terms)-1
        a = r+2+max(c for s,c,t in terms)
        R = [h+10*j*n for j in range(1,r+1)]
        for G in (1,10**n):
            V,H,A,P,S,m,center,D = parameters(terms,G,h,u,d,B,R)
            Q = a*G+3
            lower = [0]
            for j,(s,c,t) in enumerate(terms[:-1]):
                lower.append(lower[-1]+G*s*c*H[j])
            for zstart in (0,A//2,A-1):
                # Independent Z(i)=zstart+d*i+floor(i/17).
                # gamma_j is the quotient of the whole lower signed
                # polynomial plus Z by H_j. Invert it directly.
                start, stop = 0, 10**R[-1]
                gamma = [None]*(r+1)
                for j in range(r,-1,-1):
                    s,c,t = terms[j]
                    aa,bb,dd = 17*zstart,17*(lower[j]+d)+1,17*H[j]
                    q = (aa+bb*((start+stop)//2))//dd
                    if j == r:
                        z0 = (q-residue(t,V))*pow(c,-1,V)%V
                    else:
                        need = s*(c*z0+residue(t,V)+int(s<0))
                        q += (need-q+V//2)%V-V//2
                    gamma[j] = q
                    seen[1+(q>0)-(q<0)] += 1
                    lo,hi = inverse_cell(aa,bb,dd,q)
                    assert start < lo <= hi < stop or j == r
                    start,stop = max(lo,start),min(hi,stop)
                    if j:
                        assert 4*Q*(stop-start+1) >= 10**R[j-1]
                    else:
                        assert stop-start >= 10**(h-1)//d
                    levels += 1

                for i in (start,(start+stop)//2,stop):
                    Z = zstart+i*d+i//17
                    x = i*A+Z
                    # Check the simultaneous solution independently using
                    # direct Euclidean splits of x and the recursive carries.
                    v = Z%H[0]
                    assert x%H[0] == v
                    block = x//H[0]
                    carry = Z//H[0]
                    score = 0
                    for j,(s,c,t) in enumerate(terms):
                        assert carry == gamma[j]
                        z = s*c*G*i+carry
                        if j < r:
                            N = 10**R[j]
                            carry,w = divmod(z,N)
                            block,w0 = divmod(block,N)
                            assert w0 == w
                            q = w if s > 0 else N-1-w
                        else:
                            q = z
                            assert 0 <= q == block
                        assert q%V == (c*(G*i+z0)+residue(t,V))%V
                        score += s*ds(q%V)
                    assert score == 9*(len(str(V))-1)*(S//2)
                    samples += 1
                cases += 1
    assert seen[0] and seen[2]
    print("PASS nested selections, levels, simultaneous samples",cases,levels,samples)
    print("PASS negative/zero/positive carries",*seen)


if __name__ == "__main__":
    literal_paths()
    nested_intervals()
