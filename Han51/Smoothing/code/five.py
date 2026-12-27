"""Finite certificates for tangent switches in the shifted Stern determinant.
Standard library only. Use Python 3.13 with assertions enabled.
"""
if not __debug__:
    raise RuntimeError("Enable assertions")

P = "100"
DEST = (0, (7, 1, 4, 5, 5, 0, 6, 4, 0), 0)
WORDS = {"B": ("0000100", "0010000"), "Z": ("0000101", "0001000"),
         "R": ("0010001", "0011100"), "A": ("100100", "111010"),
         "J": ("00001", "01011")}
NEUTRAL = ((7, 31), (7, 31), (5,), (5,))
A = (0, 3, 4, 4, 4, 32)
B = (58, 58, 5, 4, 4, 32)
C = (27, 31, 4, 4, 0, 32)
D = (0, 47, 5, 4, 0, 32)
COLS = ((A, B), (B, A), (C, D), (D, C))


def ring(bits):
    # One extra degree before shifting, one extra bit before halving.
    width = bits + 2
    m = 1 << (bits+1)

    def add(*args):
        return tuple(sum(v) % m for v in zip(*args, strict=True))

    def mul(p, q):
        r = [0] * width
        for i, c in enumerate(p):
            if c:
                for j, d in enumerate(q[:width-i]):
                    r[i+j] += c*d
        return tuple(c % m for c in r)

    def scale(k, p):
        return tuple((k*c) % m for c in p)

    def shift(p):
        return (0,) + p[:-1]

    def inverse(p):
        r = [pow(p[0], -1, m)]
        for i in range(1, width):
            r.append(-r[0]*sum(p[j]*r[i-j] for j in range(1, i+1)) % m)
        return tuple(r)

    zero = (0,)*width

    class Pair:
        # A + B*x with x^2+x+1=2u.
        def __init__(self, a=zero, b=zero):
            self.a, self.b = a, b

        def __add__(self, rhs):
            if isinstance(rhs, int):
                rhs = const(rhs)
            return Pair(add(self.a, rhs.a), add(self.b, rhs.b))

        __radd__ = __add__

        def __neg__(self):
            return (-1)*self

        def __sub__(self, rhs):
            return self + (-rhs)

        def __rsub__(self, lhs):
            return lhs + (-self)

        def __mul__(self, rhs):
            if isinstance(rhs, int):
                return Pair(scale(rhs, self.a), scale(rhs, self.b))
            ac, bd = mul(self.a, rhs.a), mul(self.b, rhs.b)
            product = mul(add(self.a, self.b), add(rhs.a, rhs.b))
            return Pair(add(ac, scale(-1, bd), scale(2, shift(bd))),
                        add(product, scale(-1, ac), scale(-2, bd)))

        __rmul__ = __mul__

        def inv(self):
            conjugate = Pair(add(self.a, scale(-1, self.b)), scale(-1, self.b))
            norm = self*conjugate
            assert norm.b == zero
            reciprocal = inverse(norm.a)
            return Pair(mul(reciprocal, conjugate.a), mul(reciprocal, conjugate.b))

    def const(t):
        return Pair((t % m,) + zero[1:])

    x = Pair(zero, const(1).a)
    u = Pair(shift(const(1).a))
    w = u*(u-x)
    xsq = x*x
    powers = [const(1)]
    for _ in range(bits):
        powers.append(powers[-1]*w)

    def half(t):
        assert t % 2 == 0
        return t//2

    def extract(r, v, f):
        a = f.a[1]
        ell = half(f.b[1]+(r>=2)*a)
        seq = [v, a, ell]
        for j in range(1, bits+1):
            seq.extend((f.a[j+1] << (j-1), f.b[j+1] << (j-1)))
        return tuple(c % (m//2) for c in seq)

    first = (2, extract(2, -1, (1+x-u).inv()), 0)

    def step(state, digit):
        r, g, Z = state
        v, a, ell = g[:3]
        h = a+(2*ell-(r>=2)*a)*xsq
        for j, (c, d) in enumerate(zip(g[3::2], g[4::2], strict=True), 1):
            if c or d:
                h += (2*powers[j])*(c+d*xsq)
        H = (u-x)*h
        Y = (1+(r>=2))*v + H
        if digit == "0":
            f = (lambda: (1-2*v)*Y*(1-2*Y).inv(),
                 lambda: 2*v+v*Y.inv(),
                 lambda: v+v*Y.inv(),
                 lambda: (1-2*v)*Y*(1-Y).inv())[r]()
            e = f.b[0]-f.a[0]
            scalar = (lambda: (Z-2)*pow(1-2*v+e*(Z-2), -1, m),
                      lambda: e-1-v*Z,
                      lambda: Z*pow(v+(v+e)*Z, -1, m),
                      lambda: e-1+(1-2*v)*Z*pow(1-Z, -1, m))[r]()
        else:
            assert digit == "1"
            f = (lambda: x-v*Y.inv(),
                 lambda: H*(1+2*Y).inv(),
                 lambda: x-(1+2*v)*(1+Y).inv(),
                 lambda: -v*Y.inv())[r]()
            c = f.b[0]-f.a[0]
            scalar = (lambda: c-v*Z,
                      lambda: ((1+2*c-2*v)*Z-2-4*v)*pow(1+2*v+(v-c)*Z, -1, m),
                      lambda: c-1-2*v+(1+2*v)*Z*pow(1+Z, -1, m),
                      lambda: ((1+2*c)*Z-2*v)*pow(v-c*Z, -1, m))[r]()
        assert scalar%2 == 0
        child = (2*r-int(digit)) % 4
        value = f.b[0] if child < 2 else half(f.b[0]-int(digit == "0"))
        return child, extract(child, value, f), scalar % (m//2)

    def apply(state, word):
        for digit in word:
            state = step(state, digit)
        return state

    return first, apply


def graph():
    seed, run = ring(3)
    states, edges = [seed], {}
    seen = {seed}
    for state in states:
        edges[state] = tuple(run(state, d) for d in "01")
        for t in edges[state]:
            if t not in seen:
                seen.add(t)
                states.append(t)
    assert len(states) == 1002
    assert DEST in seen
    layer, sizes = {DEST}, []
    for _ in range(13):
        layer = {s for s in states if any(t in layer for t in edges[s])}
        sizes.append(len(layer))
    assert layer == seen
    assert sizes == [2, 4, 10, 20, 34, 63, 124, 220, 397, 652, 881, 995, 1002]
    print("Reverse layers:", sizes)


def tangent():
    def push(r, mask, word):
        for digit in word:
            i = int(digit)
            new = 0
            for j, v in enumerate(COLS[r][i]):
                if mask >> j & 1:
                    new ^= v
            r, mask = (2*r-i) % 4, new
        return r, mask

    for r in range(4):
        for mask in NEUTRAL[r]:
            for digit in "01":
                rr, mm = push(r, mask, digit)
                assert mm in NEUTRAL[rr]
        for mask in range(64):
            rr, mm = push(r, mask, "00"+P)
            assert rr == 0 and mm & 31 in (0, 31)
    assert [push(0, 1 << j, P)[1] for j in range(6)] == [0, 0, 31, 31, 31, 32]
    assert [push(0, 1 << j, "01100")[1] for j in range(6)] == [0, 0, 31, 31, 31, 32]
    print("Neutral directions and resets: PASS")


def extra_bits():
    _, run = ring(4)
    r, g, Z = DEST
    start = (r, g+(0, 0), Z)
    Q = "01100"
    for j in (2, 3):
        left = P*(j+5*2**(j-2))+Q*j
        right = P*j+Q*(j+3*2**(j-2))
        assert len(left) == len(right) == {2: 31, 3: 54}[j]
        a, b = run(start, left), run(start, right)
        assert a[:2] == b[:2] and a[0] == 0
        assert (a[-1], b[-1]) == {2: (12, 8), 3: (0, 8)}[j]
        print("Toggle bit", j, "->", (a[-1], b[-1]))


def switches(bits):
    modulus = 1 << bits
    inc = 1 << (bits-4)
    assert bits >= 9
    _, run = ring(bits)
    r, small, z = DEST
    g = small+(0,)*(2*bits+3-len(small))
    t, base, Z = run((r, g, z), P)
    assert t == 0
    n = len(base)+1
    neutral = (1,)*5 + (0,)*(n-5)
    expected_W = {"B": 0, "Z": 8, "R": 4, "A": 0, "J": 4}
    masks = {}
    for kind, pair in WORDS.items():
        words = [P*3+w+"00"+P*4 for w in pair]
        assert len(words[0]) == len(words[1])
        assert 44 <= 13+len(P)+len(words[0]) <= 46

        def delta(y):
            values = []
            for word in words:
                r1, b, v = run((t, y[:-1], y[-1]), word)
                assert r1 == 0
                values.append((*b, v))
            return tuple((a-b) % modulus for a, b in zip(*values, strict=True))

        for offset in (0, 8):
            center = tuple(c+offset*d for c,d in zip((*base, Z), neutral, strict=True))
            value = delta(center)
            expected = [0]*n
            if kind == "B":
                expected[:5] = [16]*5
            if kind == "Z":
                expected[-1] = 16
            assert [v%32 for v in value] == expected, (kind, offset, value)

            def derivative(direction):
                other = tuple(c+inc*d for c,d in zip(center, direction, strict=True))
                changes = tuple(a-b for a,b in zip(delta(other), value, strict=True))
                assert all(c % inc == 0 for c in changes)
                return tuple((c//inc)%16 for c in changes)

            def unit(i):
                return tuple(int(j == i) for j in range(n))

            jac = [derivative(unit(i)) for i in range(n)]
            assert all(not any(v%8 for v in col[:-1]) for col in jac)
            assert all(col[-1]%4 == 0 for col in jac)
            direction = derivative(neutral)
            assert all(direction[i] == (8*neutral[i] if kind != "B" else 0)
                       for i in range(n-1))
            assert direction[-1] == expected_W[kind], (kind, offset, direction)
            assert jac[-1][-1]%8 == (4 if kind in "ZJ" else 0)
            assert all(sum(jac[j][i] for j in range(5))%16 == direction[i]
                       for i in range(n))
            b, z = value[2]//16%2, value[-1]//16%2
            a, w, j = direction[2]//8%2, direction[-1]//4%2, jac[-1][-1]//4%2
            masks[kind] = (b,z,a,w,j)
            isolated = (b,z,a^w^z,w^j^z,j^z)
            assert isolated == tuple(int(key == kind) for key in "BZARJ"), (kind, isolated)
    print("Precision", bits, "increment", inc, "singleton masks", masks)


if __name__ == "__main__":
    graph()
    tangent()
    extra_bits()
    switches(9)
    switches(11)
    print("All checks passed.")
