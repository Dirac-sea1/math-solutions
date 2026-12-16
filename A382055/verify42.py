"""Check the finite minimum for A382055 at base 42.

Run with no options for the witness and stored coverage checks.
Use --test smoke for the last 32 prefixes or --test both to reproduce
both entire searches. See Base42.md for the mathematical argument.
"""
from __future__ import annotations
import argparse
import hashlib
from itertools import islice, permutations
import json
from math import isqrt, perm
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / 'results'
M = 46113341807998386308985972720559
B = 42
Q = B**5
FIXED = tuple(range(1, 11))
STOP = 2649956
SPLIT = 1140048
SPACE = 600
END_CELL = 1589973014
RUNS = [('search42', 0, STOP), ('replay42', 0, SPLIT), ('replay42', SPLIT, STOP)]


def check(test, label):
    if not test:
        raise ValueError(label)


def value(digits):
    x = 0
    for d in digits:
        x = x*B+d
    return x


def digits(x):
    ds = []
    while x:
        x, d = divmod(x, B)
        ds.append(d)
    return ds[::-1]


def rank(ds):
    r = 0
    pool = list(range(1, 41))
    for x in ds:
        r = r*len(pool)+pool.index(x)
        pool.remove(x)
    return r+1


def forward(start, stop):
    stride = B**25
    fixed = value(FIXED)*B**5
    mask = (1 << 64)-1
    for ds in islice(permutations(range(11, 41), 5), start, stop):
        lower = (fixed+value(ds))*stride
        a = (isqrt(4*lower-3)+1)//2
        r = a*(a+1)-lower
        check(0 <= r < 2*a, 'Forward endpoint')
        flags = sum(1 << (x-11) for x in ds)
        yield f'{a>>64} {a&mask} {r>>64} {r&mask} {flags}\n'.encode('ascii')


def parents(start, stop):
    def walk(parent, pool, n, offset):
        if not n:
            yield parent, pool
            return
        count = perm(len(pool)-1, n-1)
        for j in reversed(range(len(pool))):
            left = offset+j*count
            if left+count <= start or left >= stop:
                continue
            yield from walk(B*parent+pool[j], pool[:j]+pool[j+1:], n-1, left)
    yield from walk(value(FIXED), list(range(11, 41)), 5, 0)


def reverse(start, stop):
    stride = B**25
    limb = 2**64
    for p, pool in parents(start, stop):
        upper = (p+1)*stride-1
        a = (isqrt(4*upper+1)-1)//2
        e = upper-a*(a+1)
        check(0 <= e <= 2*a+1, 'Reverse endpoint')
        remaining = sum(1 << (40-d) for d in pool)
        yield f'{remaining} {a//limb} {a%limb} {e//limb} {e%limb}\n'.encode('ascii')


def stem(program, start, stop):
    return f'{program}_{start}_{stop}'


def answer_checks(data):
    ds = digits(M*(M+1))
    check(data['entry'] == 'A382055' and data['base'] == B, 'Sequence')
    check(str(M) == data['least_m_decimal'], 'Root')
    check(str(M*(M+1)) == data['product_decimal'], 'Multiplication')
    check(ds == data['digits_most_significant_first'], 'Decimal transcription')
    check(sorted(ds) == list(range(1, 41)), 'Permutation')
    check(tuple(ds[:10]) == FIXED, 'Initial run')
    check([r for r in range(41) if (r*(r+1)-sum(ds)) % 41 == 0] == [0, 40],
          'Congruence classes')
    check(M % 41 == 40 and Q % 41 == 1 and 41*(Q-(Q-1)//41) % Q == 1, 'Residues')
    lower = (isqrt(4*value(range(1, 41))-3)+1)//2
    check(str(lower) == data['lower_bound_decimal'], 'Initial lower bound')
    check([rank(ds[:j]) for j in range(10, 18)] == data['one_based_ranks_10_to_17'],
          'Ranks')
    check(rank(ds[:15]) == STOP and rank(ds[:17]) == END_CELL, 'Final cell')
    check(SPACE == perm(25, 2) and END_CELL <= STOP*SPACE, 'Cell count')
    last = next(parents(STOP-1, STOP))[0]
    check(last == value(ds[:15]), 'Reverse rank')
    check(next(parents(SPLIT-1, SPLIT))[0] < next(parents(SPLIT, SPLIT+1))[0],
          'Split order')
    print('Verified product, digits, ranks, lower bound and both residue classes.')
    # Check the whole winning cell directly, independently of the C filters.
    K = B**23
    p = value(ds[:17])
    lo = (isqrt(4*p*K-3)+1)//2
    hi = (isqrt(4*(p+1)*K-3)+1)//2
    hits = []
    for k in range(lo,hi):
        y = k*(k+1)
        mask = 0
        while y:
            y, digit = divmod(y, B)
            if digit not in range(1,41) or (mask >> digit) & 1:
                break
            mask |= 1 << digit
        else:
            if mask == (1 << 41)-2:
                hits.append(k)
    check(hi-lo == 234357 and hits == [M], 'Direct final cell')
    print('Direct Python test of all 234357 roots in the final cell found only m.')


def limb_value(row, keyword):
    key, a, b = row.split()
    check(key == keyword and 0 <= int(b) < 1 << 64, keyword)
    return (int(a) << 64)+int(b)


def inspect(program, start, stop, text):
    rows = text.splitlines()
    forward_mode = program == 'search42'
    check(rows[0] == ('# entries 12273718' if forward_mode else '# lifted 12273718'),
          'Five-digit index size')
    high = stop == STOP
    result = M if high else 0
    check(limb_value(rows[-1], 'root') == result, 'Root mismatch')
    cells = END_CELL-start*SPACE if forward_mode and high else SPACE*(stop-start)
    row = rows[-2].split()
    labels = ['anchors', 'cells', 'window', 'classes'] if forward_mode else [
        'parents', 'intervals', 'positions', 'tests', 'hits']
    check(row[0] == '#' and row[1::2] == labels, 'Summary format')
    counts = list(map(int, row[2::2]))
    check(counts[:2] == [stop-start, cells], 'Wrong prefix count')
    checkpoints = []
    hits = []
    for s in rows[1:-2]:
        if s.startswith('hit '):
            hits.append(limb_value(s, 'hit'))
        else:
            checkpoints.append(s)
    expected = []
    for j in range(20000, stop-start+1, 20000):
        if forward_mode and high and j == stop-start:
            break
        line = f'# checked {j} cells {SPACE*j}'
        if not forward_mode:
            line += f' hits {int(high)}'
        expected.append(line)
    check(checkpoints == expected, 'Progress records')
    if forward_mode:
        check(not hits and 165000*cells <= counts[2] <= 167000*cells, 'Trimmed widths')
        check(abs(41*counts[3] - 2*counts[2]) <= 82*cells, 'Residue count')
        if start == 0 and high:
            check(counts[2:] == [263622724977825, 12859645123522], 'Forward totals')
    else:
        check(hits == ([M] if high else []) and counts[4] == len(hits), 'Reverse hits')
        check(cells*234356 <= counts[2] <= cells*234357, 'Untrimmed widths')
        check(0 < counts[3] <= counts[2], 'Reverse survivors')
    return dict(zip(labels, counts))


def compile_one(opt, program):
    d = opt.build.resolve()
    check(d != ROOT and d != RESULTS, 'Use a separate scratch directory')
    d.mkdir(parents=True, exist_ok=True)
    exe = d/(program+('.exe' if os.name == 'nt' else '.bin'))
    args = [opt.cc, '-std=c11', '-O3', '-Wall', '-Wextra', '-ftrapv']
    if opt.sysroot:
        args += ['--sysroot', str(opt.sysroot.resolve())]
    subprocess.run(args+[str(ROOT/(program+'.c')), '-o', str(exe)], check=True)
    return exe


def execute(opt, exe, program, start, stop):
    log = opt.build/(stem(program, start, stop)+'.log')
    generate = forward if program == 'search42' else reverse
    h = hashlib.sha256()
    n = 0
    t0 = time.monotonic()
    print('Running', log.name, flush=True)
    with log.open('wb') as out, subprocess.Popen([str(exe)], stdin=subprocess.PIPE,
                                                 stdout=out) as proc:
        with proc.stdin as stream:
            for line in generate(start, stop):
                h.update(line)
                stream.write(line)
                n += 1
        code = proc.wait()
    check(code == 0 and n == stop-start, 'Executable or generator failed')
    print(f'Processed {n} prefixes in {time.monotonic()-t0:.2f} seconds.')
    return log.read_text(encoding='ascii'), h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--test', choices=['saved','smoke','forward','reverse','both'],
                   default='saved')
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--build', type=Path, default=Path('scratch'))
    p.add_argument('--sysroot', type=Path)
    opt = p.parse_args()
    data = json.loads((RESULTS/'answer42.json').read_text(encoding='ascii'))
    answer_checks(data)
    searches = {}
    for program, start, stop in RUNS:
        name = stem(program, start, stop)
        rec = data['records'][name]
        s = (RESULTS/(name+'.log')).read_text(encoding='ascii')
        check(hashlib.sha256(s.encode('ascii')).hexdigest() == rec['sha256_lf'], name)
        check(inspect(program, start, stop, s) == rec['counters'], 'Stored counters')
        searches[name] = s
    print('Verified saved coverage and hit lists for both methods.')
    for program, mode in [('search42','forward'), ('replay42','reverse')]:
        if opt.test not in [mode,'both','smoke']:
            continue
        exe = compile_one(opt, program)
        if opt.test == 'smoke':
            text, _ = execute(opt, exe, program, STOP-32, STOP)
            print('Final 32 prefixes:', inspect(program, STOP-32, STOP, text))
            continue
        for prog, start, stop in RUNS:
            if prog != program:
                continue
            s, h = execute(opt, exe, prog, start, stop)
            name = stem(prog, start, stop)
            check(s == searches[name], 'Rerun differs from published log')
            inspect(prog, start, stop, s)
            check(h == data['records'][name]['input_sha256'], 'Input digest')
            print('Matched', name)
    print('m =', M)
    if opt.test == 'both':
        print('Both finite exclusions repeated successfully.')
    else:
        print('Use --test both for a full repetition of both exclusions.')


if __name__ == '__main__':
    main()
