"""Standalone finite checks for the greedy binary sequence A364201.

Run with Python 3.13, with assertions enabled. Both constructions start empty.
No file downloads, stored terms, external modules or writes are needed.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate, permutations
import json


if not __debug__:
    raise SystemExit("Run with assertions enabled")

LENGTH = 10000
# SHA-256 of the table by Scott R. Shannon, https://oeis.org/A364201/b364201.txt.
TABLE = "ea64f5cbd38b7f6f89e0f24649286ea99096c1490ad162401d7c3ead97879874"


class Substrings:
    """A suffix automaton for the old digits only."""

    def __init__(self):
        self.length = [0]
        self.link = [-1]
        self.go = [{}]
        self.end = 0

    def add(self, digit):
        p = self.end
        cur = len(self.link)
        self.end = cur
        self.link.append(0)
        self.length.append(self.length[p] + 1)
        self.go.append({})
        while p != -1 and digit not in self.go[p]:
            self.go[p][digit] = cur
            p = self.link[p]
        if p == -1:
            return
        q = self.go[p][digit]
        if self.length[q] == self.length[p] + 1:
            self.link[cur] = q
            return
        clone = len(self.link)
        self.link.append(self.link[q])
        self.length.append(self.length[p] + 1)
        self.go.append(self.go[q].copy())
        while p != -1 and self.go[p].get(digit) == q:
            self.go[p][digit] = clone
            p = self.link[p]
        self.link[q] = self.link[cur] = clone

    def contains(self, text):
        state = 0
        for digit in text:
            state = self.go[state].get(digit)
            if state is None:
                return False
        return True


def can_finish(tape, total, m):
    """Try every possible end within the new term, including its last bit."""
    size = total.bit_length()
    length = m.bit_length()
    for q in range(1, length + 1):
        if total & ((1 << q) - 1) != m >> (length - q):
            continue
        if size == q or tape.endswith(format(total >> q, "b")):
            return True
    return False


def automaton():
    index = Substrings()
    tried = total = 0
    lower = 1
    tape = ""
    values, used, crossings = [], set(), []
    for n in range(1, LENGTH + 1):
        for m in range(lower, total + 2):
            if m in used:
                continue
            tried += 1
            new = total + m
            if not index.contains(format(new, "b")):
                if not can_finish(tape, new, m):
                    continue
                crossings.append([n, m])
            values.append(m)
            total = new
            used.add(m)
            while lower in used:
                lower += 1
            digits = format(m, "b")
            for digit in digits:
                index.add(digit)
            tape += digits
            break
        else:
            raise AssertionError(("no eligible term", n))
    return values, tried, crossings


def length_index():
    """Compare integer factors by length and test a literal word at the boundary."""
    text = ""
    seen, starts = {}, {}
    tested = literal = total = 0
    # Grow an ordered list of currently missing labels as needed.
    missing = []
    ceiling = 0
    values, required = [], []
    for n in range(1, LENGTH + 1):
        for k in list(seen):
            if k < (total + 1).bit_length():
                del seen[k], starts[k]
        i = 0
        while True:
            if i == len(missing):
                top = min(total + 1, ceiling + 1024)
                if top <= ceiling:
                    raise AssertionError(("search exhausted", n))
                missing.extend(range(ceiling + 1, top + 1))
                ceiling = top
            m = missing[i]
            s = total + m
            r = s.bit_length()
            factors = seen.setdefault(r, set())
            stop = max(0, len(text) - r + 1)
            for pos in range(starts.get(r, 0), stop):
                if text[pos] == "1":
                    factors.add(int(text[pos:pos + r], 2))
            starts[r] = stop
            tested += 1
            old = s in factors
            suffix = text[max(0, len(text)-r+1):]
            eligible = old or bin(s)[2:] in suffix + bin(m)[2:]
            if n <= 300 or n % 419 == 0 or (eligible and n % 97 == 0):
                assert eligible == (bin(s)[2:] in text + bin(m)[2:])
                literal += 1
            if eligible:
                if not old:
                    required.append([n, m])
                del missing[i]
                values.append(m)
                text += bin(m)[2:]
                total = s
                break
            i += 1
    return values, tested, required, literal


def compute():
    terms, count, cross = automaton()
    values, tested, crossings, literal = length_index()
    assert values == terms and count == tested and cross == crossings
    table = "".join(f"{i} {m}\n" for i, m in enumerate(terms, 1)).encode("ascii")
    digest = sha256(table).hexdigest()
    assert digest == TABLE
    used = set(terms)
    assert len(terms) == len(used) == LENGTH and min(terms) == 1
    least = next(k for k in range(1, len(terms)+2) if k not in used)
    record = dict(terms=len(terms), sha256=digest, sum=sum(terms), maximum=max(terms),
                  tape_bits=sum(m.bit_length() for m in terms), least_missing=least,
                  candidate_tests=count, literal_checks=literal, require_new_digits=cross)
    return terms, record


def bits(v):
    return format(v, 'b')


def trailing(v):
    assert v > 0
    return len(bits(v)) - len(bits(v).rstrip('0'))


def check(tape, s, last, labels, full_range, count):
    """Every proposed suffix rule is tested against a literal ending position."""
    count['lists'] += 1
    matches = {}
    for m in labels:
        z = bits(m)
        y = bits(s + m)
        total = tape + z
        count['candidates'] += 1
        for q in range(1, len(z) + 1):
            right = len(tape) + q
            literal = right >= len(y) and total[right-len(y):right] == y
            c = m - int(z[:q], 2)
            u, remainder = divmod(s + c, 2**q)
            predicted = remainder == 0 and u > 0 and tape.endswith(bits(u))
            assert literal == predicted
            count['q_tests'] += 1
            if literal:
                count['witnesses'] += 1
                assert trailing(s+c) == q + trailing(last)
                assert trailing(s+c-last) == trailing(last)
                if m <= s+1:
                    matches.setdefault(q, []).append((m,c,u))
    whole = []
    extras = []
    for q, items in matches.items():
        assert len({u for _,_,u in items}) == 1
        if items[0][1] == 0:
            whole.append(q)
            assert q == trailing(s)-trailing(last)
            assert all(len(bits(m)) == q for m,_,_ in items)
            if full_range:
                assert [m for m,_,_ in items] == list(range(2**(q-1),2**q))
        else:
            assert len(items) <= 2
            if len(items) == 2:
                assert items[1][0] == items[0][0]+1
                count['doubletons'] += 1
            extras.extend(m for m,_,_ in items)
    assert len(whole) <= 1
    assert len(set(extras)) <= 2*((s+1).bit_length()-1)
    count['whole_events_seen'] += len(whole)


def suffixes(terms):
    small = Counter()
    for k in range(1, 6):
        for items in permutations(range(1,9), k):
            s = sum(items)
            check(''.join(map(bits,items)), s, items[-1], range(1, s+6), True, small)
    sample = Counter()
    s = 0
    tape = ''
    for n, m in enumerate(terms, 1):
        s += m
        tape += bits(m)
        # A longer old suffix than any word used in the tested windows.
        tests = set(range(1,33)) | {s, s+1, s+2}
        if n < len(terms):
            tests.add(terms[n])
        assert max(map(int.bit_length, (s+m for m in tests))) < 100
        check(tape[-100:], s, m, sorted(tests), False, sample)
    return dict(short_lists=small, source_prefix=sample)


def positive_windows(terms):
    """Check two descriptions of the same choice of a single positive offset."""
    a = [0] + terms
    position = {v: i for i, v in enumerate(a) if i}
    total = list(accumulate(a))
    def prescribed(j,n):
        # Integer arithmetic only. Select the source only from the completed prefix.
        h, residue = divmod(total[j], n)
        divisor = (2 if j*j < 2*n*n else 4)
        value = h + (residue*divisor*n > j*j)
        i = position.get(value, j)
        L = n.bit_length()-1
        if i >= j or a[i+1].bit_length() < L:
            return None
        b = a[i+1] >> (a[i+1].bit_length()-L)
        d = n*a[i]+b-total[j]
        if not (1 <= d <= n and d < a[j+1]):
            return None
        return i,d


    def literal(j,n,lookup):
        # Select by the fractional-part rule, and read a literal string of bits.
        x = Fraction(j,n)
        phi = x*x/2
        if phi >= 1:
            phi /= 2
        y = Fraction(total[j], n)
        coarse = -int((phi-y)//1)
        if coarse not in lookup:
            return None
        i,word = lookup[coarse]
        d = int(word,2)-total[j]
        if 0 < d <= n and d < a[j+1]:
            assert format(total[j]+d,'b') == word
            return i,d
        return None


    def scale(L):
        n = 1 << L
        hits = []
        lookup = {}
        for j in range(2,2*n):
            s = format(a[j],"b")
            if len(s) >= L:
                lookup[a[j-1]] = (j-1, format(a[j-1],"b")+s[:L])
            if j<n:
                continue
            v = prescribed(j,n)
            assert v == literal(j,n,lookup)
            if v:
                i,d = v
                assert 0 < i < j and d in position and position[d] <= j
                hits.append((j,i,d))
        k = len(hits)
        values = sorted(set(d for _,_,d in hits))
        extended = [0] + values + [n+1]
        return dict(N=n, D=sum(abs(a[i]-i) for i in range(1,2*n+1)),
                    qualifying_times=k, distinct_offsets=len(values),
                    first_quarter_hits=sum(d<=n//4 for j,i,d in hits),
                    max_unhit_interval=max(y-x-1 for x,y in zip(extended, extended[1:])),
                    selected_max_multiplicity=max((sum(d==v for _,_,d in hits) for v in values),default=0),
                    midband_times=sum(5*n<=4*j and 3*j<=4*n for j,_,_ in hits),
                    sha256=sha256(''.join(f'{j} {i} {d}\n' for j,i,d in hits).encode('ascii')).hexdigest())

    return [scale(L) for L in range(1, 13)]


def main():
    terms, prefix = compute()
    results = dict(prefix=prefix, appended_bits=suffixes(terms), windows=positive_windows(terms))
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
