"""Direct embedding checks, with no assumption on the common jump set."""
if not __debug__:
    raise RuntimeError("assertions required")


def ds(x):
    return sum(map(int, str(x)))


def local(d, u, t):
    while t < 10**u:
        yield t, d + ds(t)
        t += d + ds(t)


def embedding():
    cases = crossings = steps = 0
    for u in (2, 3):
        for v in range(u+1,5):
            for a in (1,5,9,17,54,64,100):
                U = 10**u
                if a+9*v > U:
                    continue
                for diff in range(1,9*(v-u)+1):
                    d = a+diff
                    q = next(i for i in range(1,10**(v-u)) if ds(i)==diff)
                    assert max(ds(i) for i in range(q)) < diff
                    cases += 1
                    for t in range(a+9*v):
                        if (a+t)%3 == 0:
                            continue
                        path = local(a,v,t)
                        x,j = next(item for item in path if item[0] >= q*U)
                        z = x-q*U
                        assert 0 <= z < d+9*u and (d+z)%3
                        assert j == d+ds(z)
                        low = local(d,u,z)
                        assert next(low) == (z,j)
                        for y, jump in low:
                            assert next(path) == (q*U+y,jump)
                            steps += 1
                        crossings += 1
    print("PASS row cases, entrances, later steps",cases,crossings,steps)


def congruences():
    # Test all residues of the adjustment, without constructing the
    # astronomical exponents or claiming a numerical threshold for n0.
    tests = 0
    for k in (100, 101, 199, 200, 201, 900):
        b = 10**k
        u = 10**((99*k+99)//100)
        for g in range(1,10):
            for c in range(9):
                d = g*b-9*(k+1)-55
                d -= (d-c)%9
                assert g*b-u <= d <= g*b-9*(k+1)-55
                assert (d-c)%9 == 0
                assert g*b+8*u <= d+9*u <= 20*b
                tests += 1
    print("PASS adjusted row residues",tests)


if __name__ == "__main__":
    embedding()
    congruences()
