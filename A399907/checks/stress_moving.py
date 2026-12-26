"""Check the linear recovery window against actual earlier rows and
all endpoint sets of small excess, including states not observed in the data.

The alternative starts are local test inputs. They are not asserted to be
attained in the original construction. Scope is zero-based rows 40..151.
"""
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and -OO.")

source = Path(__file__).resolve().with_name("check_moving.py")
assert sha256(source.read_bytes()).hexdigest() == "7db2a51dbe2fd226e4f8b2bd52c4c6f4ecd765b374ac5d7ac527e0efd9c618c5"
checker = run_path(str(source))
rows,T = checker["rows"],checker["tri"]


def partitions(n,largest):
    if n == 0:
        yield ()
    for m in range(min(n,largest),0,-1):
        for rest in partitions(n-m,m):
            yield (m,)+rest


def vacant(y,earlier):
    for sums in earlier:
        at=bisect_left(sums,y)
        if at<len(sums) and sums[at]==y:
            return False
    return True


def run():
    assert __debug__
    starts=[]
    earlier=[]
    empty_tests=0
    cases=Counter()
    opening_conflicts=0
    previous=20
    height=0
    maximum=0
    optimal=0
    for r,a,s,_ in rows():
        f=a[0]
        if r>=40:
            h=r//8
            b=previous+2*h
            b+=(f-b)%2
            while any(b+3-h<=x<=b+2*h for x in starts[3:]):
                b+=2
            i=(f+b-4)//2
            assert h<=i and i+h<=f-2 and 2*i+4==f+b
            previous=b
            # This uses membership in actual earlier partial sums, not
            # the proposed model for settled and unsettled collisions.
            free=set()
            for t in range(1,h+1):
                for e in range(h-t+1):
                    y=f+T(i+t)+e
                    assert 0<y<=checker["LIMIT"]
                    assert vacant(y,earlier),(r,i,t,e)
                    free.add(y)
                    height=max(height,y)
                    empty_tests+=1
            assert len(free)==T(h)
            for e in range(h+1):
                # Sorted elements l_j have nondecreasing differences l_j-j.
                # Every nonnegative nondecreasing difference vector is
                # the reverse of a partition, padded by leading zeros.
                admissible=vacant(f+T(i)+e,earlier)
                for mu in partitions(e,e):
                    if not admissible:
                        opening_conflicts+=1
                        continue
                    assert len(mu)<=h
                    # The common initial [1,i-h] does not change.
                    values={i-j+(mu[j] if j<len(mu) else 0) for j in range(h)}
                    potential=set(range(i-h+1,i+h+1))
                    assert len(values)==h and values<=potential
                    assert sum(values)+T(i-h)==T(i)+e
                    gaps=sorted(potential-values)
                    assert len(gaps)==h and gaps[-1]<f-1
                    P=f+T(i)+e
                    for t,x in enumerate(gaps,1):
                        P+=x
                        assert P in free
                        assert 0<=P-f-T(i+t)<=h-t
                    assert P==f+T(i+h)
                    cases[e]+=1
                    maximum=max(maximum,e)
                    optimal+=int(e==h)
        starts.append(f)
        earlier.append(s)
    print("rows",len(starts)-40,"actual earlier-row vacancy tests",empty_tests,"maximum queried sum",height)
    print("allowed endpoint sets",sum(cases.values()),"nonzero",sum(cases.values())-cases[0],"at limit",optimal)
    print("excluded by their initial sums",opening_conflicts,"largest tested excess",maximum)
    print("by excess",sorted(cases.items()))
    print("PASS in the checked windows only. No universal entrance inferred.")


if __name__=="__main__":
    run()
