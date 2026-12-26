"""One deliberately nongreedy legal choice in zero-based row 53.

All previous rows and all other choices use the actual greedy rule.
Use a row-wise bitset and an independent chronological distance scan.
"""
from hashlib import sha256
from itertools import accumulate
from json import dumps
from pathlib import Path
from runpy import run_path

R = 53
POS = 1657
FORCED = 1661
HEIGHT = 3400 * 3401 // 2
F = 3317
I = 1783
HOLES = (1658, 1659, 1660)


def by_row():
    used_sums = set()
    history = []

    def build(change):
        labels = []
        total = 0
        mask = (1 << 3400) - 1
        while total < HEIGHT:
            options = mask
            if change and len(labels) == POS:
                assert mask & (1 << (FORCED-1)) and total+FORCED not in used_sums
                assert [(total+x not in used_sums) for x in range(POS, FORCED+1)] == [
                    False, True, True, True, True]
                options = 1 << (FORCED-1)
            while options:
                first = options & -options
                jump = first.bit_length()
                if total+jump not in used_sums:
                    break
                options -= first
            if not options:
                assert total + 3400 >= HEIGHT
                break
            total += jump
            if total > HEIGHT:
                break
            labels.append(jump)
            mask ^= first
        return labels

    for _ in range(R):
        labels = build(False)
        sums = set(accumulate(labels))
        assert len(sums) == len(set(labels)) == len(labels)
        assert not (used_sums & sums)
        used_sums.update(sums)
        history.append(labels)
    real, changed = build(False), build(True)
    assert not (used_sums & set(accumulate(changed)))
    return history, real, changed


def by_site():
    # At a free site, consider two mutually exclusive alternatives for row 53.
    # Neither participates as an earlier row of the other alternative.
    labels = [[] for _ in range(R+2)]
    seen = [set() for _ in labels]
    last = [0] * len(labels)
    for y in range(1, HEIGHT+1):
        for r in range(R):
            x = y-last[r]
            if x not in seen[r]:
                seen[r].add(x)
                last[r] = y
                labels[r].append(x)
                break
        else:
            for r in (R, R+1):
                x = y-last[r]
                if r == R+1 and len(labels[r]) == POS and x < FORCED:
                    continue
                if x not in seen[r]:
                    seen[r].add(x)
                    last[r] = y
                    labels[r].append(x)
    return labels[:R], labels[R], labels[R+1]


def tri(i):
    return i*(i+1)//2


def verify():
    history, real, alt = by_row()
    assert (history, real, alt) == by_site()
    all_rows = history+[real]
    for r, row in enumerate(all_rows):
        if r < 3:
            continue
        f = row[0]
        assert len(row) >= f-1 and set(row[1:f-1]) == set(range(1, f-1))
    assert real[:POS] == alt[:POS] and real[POS] == 1658 and alt[POS] == FORCED
    assert real[0] == alt[0] == F
    assert set(real[1:POS]) == set(range(1, POS))
    source = Path(__file__).resolve().with_name("check_linear.py")
    assert sha256(source.read_bytes()).hexdigest() == "d2a705b017dacf5d57db3627119d59d270ae9a7eb2eb2f664e19d27891b42200"
    witness = run_path(str(source))
    f = [row[0] for row in all_rows]
    (b, _) = witness["enumeration"](f)[-1]
    assert b == 253 and 2*I+4 == F+b
    normal = sum(real[:I+1])-F-tri(I)
    excess = sum(alt[:I+1])-F-tri(I)
    assert normal == 0 and excess == 378 and R//8 == 6
    assert set(alt[1:I+1]) == set(range(1, I+4))-set(HOLES)
    assert [alt.index(x) for x in HOLES] == [1928,1929,1927]
    prior = [set(accumulate(row)) for row in history[:3]]
    totals = list(accumulate(alt))
    blocked = 0
    for i in range(1658,1926):
        k = i+3
        assert totals[i] == tri(k)-1660
        if i < 1925:
            assert alt[i+1] == k+1
        else:
            assert alt[i+1] == k+2
            assert any(totals[i]+k+1 in set(accumulate(row)) for row in history)
        for offset in range(3):
            assert totals[i]+1660-offset == tri(k)-offset
            assert tri(k)-offset in prior[offset]
            blocked += 1
    assert len(set(alt)) == len(alt)
    assert set(alt[1:F-1]) == set(range(1, F-1))
    assert alt[F-1:] == list(range(F+1, len(alt)+2))
    return dict(zero_based_row=R,first=F,limit=HEIGHT,prior_labels=sum(map(len, history)),
                position=POS,greedy=real[POS],legal_alternative=alt[POS],
                B=b,I=I,h=R//8,actual_excess=normal,altered_excess=excess,
                unfilled_at_I=list(HOLES),explicit_blockers=blocked,
                return_positions=[alt.index(x) for x in HOLES],
                packed_count=F-2,omitted_at_packing=F-1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(dumps(verify(), separators=(",", ":")))
