"""Han51 exact binary maps on residue jets and a scalar. Pure Python 3.13."""

class Jet:
    """a(u)+x b(u), x^2=2u-1-x. Truncate at d. Arithmetic modulo M."""

    def __init__(self, d, bits):
        self.d = d
        self.M = 1 << bits
        self.one = (1, 0) + (0, 0)*d
        self.x = (0, 1) + (0, 0)*d
        self.u = (0, 0, 1, 0) + (0, 0)*(d-1)
        self.t = self.sub(self.u, self.x)
        self.w = self.shift(self.t)
        self.x2 = self.mul(self.x, self.x)

    def const(self, c):
        return (c % self.M, 0) + (0, 0)*self.d

    def add(self, a, b):
        return tuple((i+j) % self.M for i, j in zip(a, b, strict=True))

    def sub(self, a, b):
        return tuple((i-j) % self.M for i, j in zip(a, b, strict=True))

    def scale(self, c, a):
        return tuple((c*i) % self.M for i in a)

    def shift(self, a):
        return (0, 0) + a[:-2]

    def mul(self, a, b):
        out = [0]*(2*self.d+4)
        for i in range(0, 2*self.d+2, 2):
            c, d = a[i:i+2]
            if not c and not d:
                continue
            for j in range(0, 2*self.d+2-i, 2):
                e, f = b[j:j+2]
                out[i+j] += c*e - d*f
                out[i+j+1] += d*e + (c-d)*f
                out[i+j+2] += 2*d*f
        return tuple(t % self.M for t in out[:-2])

    def inv(self, a):
        m = self.M
        c, d = a[:2]
        norm = (c*c-c*d+d*d) % m
        alpha = pow(norm, -1, m)
        s, t = (c-d)*alpha % m, -d*alpha % m
        q = [s, t]
        for i in range(2, 2*self.d+2, 2):
            e, f = 0, 0
            for j in range(0, i, 2):
                u, v = q[j:j+2]
                h, k = a[i-j:i-j+2]
                e -= u*h - v*k + 2*v*a[i-j-1]
                f -= u*k + v*(h-k)
            q += [(e*s-f*t) % m, (e*t+f*(s-t)) % m]
        return tuple(q)

    def reduced(self, a):
        return (a[1]-a[0]) % self.M

    def core(self, r, v, jet):
        tau = int(r >= 2)
        a, b = jet[2:4]
        assert (b + tau*a) % 2 == 0
        tail = [2**(i//2-2)*jet[i] for i in range(4, 2*self.d+2)]
        return (v, a, (b+tau*a)//2, *tail)

    def initial(self):
        denom = self.sub(self.add(self.one, self.x), self.u)
        return self.core(2, -1, self.inv(denom))

    def transition(self, r, state, bit):
        """bit 0 for n -> 2n, bit 1 for n -> 2n-1."""
        v, a, ell, *tail = state
        b = 2*ell - int(r>=2)*a
        H = self.const(0)
        for i in range(len(tail)-2, -1, -2):
            term = self.add(self.const(2*tail[i]), self.scale(2*tail[i+1], self.x2))
            H = self.add(term, self.mul(self.w, H))
        H = self.mul(self.t, self.add(self.add(self.const(a), self.scale(b, self.x2)), self.mul(self.w, H)))
        Y = self.add(self.const(v if r < 2 else 2*v), H)
        if r == 0:
            if bit:
                out = self.sub(self.x, self.scale(v, self.inv(Y)))
                c = self.reduced(out)
                assert c % 2 == 0
                matrix = (-v, c//2, 0, 1)
            else:
                out = self.scale(1-2*v, self.mul(Y, self.inv(self.sub(self.one, self.scale(2, Y)))))
                delta = 2*self.reduced(out)
                matrix = (1, -1, delta, 1-2*v-delta)
        elif r == 1:
            if bit:
                out = self.mul(H, self.inv(self.add(self.one, self.scale(2,Y))))
                c = 1 + 2*self.reduced(out)-2*v
                matrix = (c, -1-2*v, 1-c, 1+2*v)
            else:
                out = self.add(self.const(2*v), self.scale(v, self.inv(Y)))
                delta = self.reduced(out)
                assert delta % 2 == 1
                matrix = (-v, (delta-1)//2, 0, 1)
        elif r == 2:
            if bit:
                out = self.sub(self.x, self.scale(1+2*v, self.inv(self.add(self.one, Y))))
                c = self.reduced(out)-1-2*v
                assert c % 2 == 0
                matrix = (c+1+2*v, c//2, 2, 1)
            else:
                out = self.add(self.const(v), self.scale(v, self.inv(Y)))
                delta = 2*self.reduced(out)
                matrix = (-1, 0, -2*v-delta, -v)
        else:
            if bit:
                out = self.scale(-v, self.inv(Y))
                c = 1 + 2*self.reduced(out)
                matrix = (c, -v, 1-c, v)
            else:
                out = self.scale(1-2*v, self.mul(Y, self.inv(self.sub(self.one, Y))))
                delta = self.reduced(out)
                assert delta % 2 == 1
                matrix = (2-2*v-delta, (delta-1)//2, -2, 1)
        r1 = (2*r-bit) % 4
        if r1 < 2:
            v1 = out[1]
        else:
            assert (out[1] - (1-bit)) % 2 == 0
            v1 = (out[1] - (1-bit))//2
        state1 = self.core(r1, v1, out)
        A, B, C, D = matrix
        assert C % 2 == 0 and A*D % 2 == 1
        return r1, state1, matrix


def reduce_mod(state, m):
    return tuple(t % m for t in state)


def act(matrix, z, m):
    a, b, c, d = matrix
    return (a*z+b)*pow(c*z+d, -1, m) % m


def multiply(left, right, m):
    a, b, c, d = left
    e, f, g, h = right
    return reduce_mod((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h), m)


def step_word(engine, r, base, word, bits):
    """Return base modulo 2^bits, scalar matrix modulo 2^(bits-1)."""
    assert bits >= 2 and engine.d >= bits+1 and engine.M >= 2 << bits
    m = 1 << bits
    base = reduce_mod(base, m)
    matrix = (1, 0, 0, 1)
    for bit in word:
        r, base, L = engine.transition(r, base, int(bit))
        base = reduce_mod(base, m)
        matrix = multiply(L, matrix, m//2)
    return r, base, matrix


def prefix(n):
    """The bits of n-1 after its initial 1, complemented."""
    return ''.join('1' if x == '0' else '0' for x in bin(n-1)[3:])
