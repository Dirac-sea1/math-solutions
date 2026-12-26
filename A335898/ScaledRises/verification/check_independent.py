"""Independent arithmetic checks for the late placement note.

Enumerate all transitions of the two low-level sample offsets. For the
upper sample use the time index itself, then independently compose the
fixed transition functions by binary exponentiation. These checks do
not prove the global selection of good floors.
"""

if not __debug__:
    raise SystemExit("Enable assertions")
from itertools import product

def pair_encode(a,b):
    return 3*a+b

def one(state,A,B,C):
    a,b=divmod(state,3)
    v=a+b
    return pair_encode(b, A if v==0 else B if v==1 else C if v==2 else 0)

low=0
for x,last in product([0,1], repeat=2):
    for bits in [0,4,7]:
        state=pair_encode(x,0)
        rows=[]
        for i in (2,1,0):
            state=one(state,(bits>>i)&1,last,0)
            rows.append(state%3)
        assert state in (0,3)
        if bits==7 and last==1:
            assert rows==[1,1,0]
        low+=1

identity=tuple(range(9))
def transition(a,c):
    return tuple(one(i,a,0,c) for i in identity)
def comp(u,v):
    return tuple(v[x] for x in u)
def power(t,n):
    assert n>=0
    result=identity
    while n:
        if n&1:
            result=comp(result,t)
        t=comp(t,t)
        n//=2
    return result

for a,c in product((1,2),(0,1)):
    step=transition(a,c)
    assert power(step,6)==power(step,18)
    for r in range(12):
        lo=r if r>=6 else r+12
        for periods in (0,1,7,31,10**80):
            assert power(step,lo)==power(step,lo+12*periods)

def by_index(P,H):
    states=identity
    trace=[]
    for j in range(-12*P,P+1):
        A=2 if (j//P)%3==2 else 1
        C=0 if (1+(j+H)//(P+2))%3==0 else 1
        states=comp(states,transition(A,C))
        if j+1 in (0,P+2-H,P-1,P,P+1):
            assert len(set(states))==1
            trace.append(divmod(states[0],3))
    return trace

def by_composition(P,H):
    # H and P are the independent length parameters here.
    assert P%12==4 and H%12==0 and min(H,P+2-H)>100
    states=identity
    for i in range(-12,0):
        a=1+int(i%3==2)
        for ix,count in ((i,P+2*(i+1)-H),(i+1,H-2*(i+1))):
            assert count>=6
            states=comp(states,power(transition(a,int((ix+1)%3!=0)),count))
    assert states==(2,)*9
    for a,c,n,target in [(1,1,P+2-H,0),(1,1,H-3,0),(1,1,1,1),(1,1,1,3)]:
        states=comp(states,power(transition(a,c),n))
        assert states==(target,)*9

pairs=0
for P in (220,232,244,256,268,400,496,1024):
    for H in range(108,P-98,12):
        if P+2-H<=100:continue
        assert by_index(P,H)==[(0,2),(0,0),(0,0),(0,1),(1,0)]
        by_composition(P,H)
        pairs+=1
for k in (9,13,17,33,85,201,401):
    P=2**(k+1)
    for h0 in (108,P//4,P//2,P-110):
        by_composition(P,h0//12*12)
print('PASS',low,'lower triples, 36 map identities,',pairs,'paired replays, 28 further large parameter checks')
