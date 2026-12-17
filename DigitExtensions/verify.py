"""Recheck the A382055 and A379603 results offline with Python 3.10+.

Run with --lean in a matching Mathlib environment for the formal proofs.
Use --search to reconstruct four witnesses from partial parameter hints.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import secrets
import time

HERE = Path(__file__).resolve().parent
MODULES = (
    'PronicRange', 'UnitEdits', 'OddBenchmark', 'ValidAlphabet', 'PronicSummary',
    'DecimalZeroBlock', 'CarryStrip', 'BlockFacts', 'PrefixTests', 'LowWindows',
    'DecimalSeven', 'DecimalFour', 'DecimalPrefix', 'DigitBands', 'Decimal96',
    'DecimalSummary',
)
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def check(ok, why):
    if not ok:
        raise ValueError(why)


def manifest():
    files = set()
    for line in (HERE/'SHA256SUMS').read_text('utf8').splitlines():
        digest, name = line.split('  ', 1)
        check(name == Path(name).name and name not in files, 'Invalid manifest entry')
        check(hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
        files.add(name)
    expected = {m+'.lean' for m in MODULES}
    expected.update(('README.md', 'DigitExtensions.pdf', 'verify.py', 'search.py', 'witnesses.json', 'verification.json'))
    check(files == expected, 'Manifest file list')
    print(f'Checked SHA-256 for {len(files)} files.')


def audit(module, lines):
    src = (HERE/(module+'.lean')).read_text('utf8')
    names = re.findall(r'^#print axioms (\w+)$', src, re.MULTILINE)
    check(names and len(lines) == len(names), (module, 'Missing declarations'))
    for expected, line in zip(names, lines):
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        check(hit and hit[1].split('.')[-1] == expected, (module, line))
        check(set(hit[2].split(', ')) <= ALLOWED, (module, line))


def compile_lean(compiler, build, recorded=None):
    exe = shutil.which(compiler)
    check(exe, 'Select a Lean 4.33.1 compiler with --compiler.')
    exe = str(Path(exe).absolute())
    version = subprocess.check_output([exe, '--version'], text=True).strip()
    check('version 4.33.1,' in version, version)
    build = build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    target = build/('digits-'+secrets.token_hex(6))
    target.mkdir()
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join([str(target)] + paths)
    print('Fresh build at', target, flush=True)
    logs = {}
    for mod in MODULES:
        src = mod+'.lean'
        code = (HERE/src).read_bytes()
        (target/src).write_bytes(code)
        cmd = [exe, '-DwarningAsError=true', '-DautoImplicit=false',
               '-DrelaxedAutoImplicit=false', '-o', mod+'.olean', src]
        begin = time.monotonic()
        p = subprocess.run(cmd, cwd=target, env=env, capture_output=True, encoding='utf8')
        if p.returncode:
            raise RuntimeError(p.stdout+p.stderr)
        lines = [s for s in p.stdout.splitlines() if 'depends on axioms:' in s]
        audit(mod, lines)
        check((target/(mod+'.olean')).is_file(), f'Missing object for {mod}')
        if recorded is not None:
            check(lines == recorded[mod], ('Axiom report mismatch', mod))
        logs[mod] = lines
        print(f'PASS {mod}  {time.monotonic()-begin:.1f} s', flush=True)
    return version, logs


def digits(x, b):
    check(b >= 2 and x >= 0, 'Nonnegative digit input required')
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out


def pronic():
    data = json.loads((HERE/'witnesses.json').read_text('utf8'))
    roots = {int(b): int(m) for b, m in data['roots'].items()}
    lean = (HERE/'PronicRange.lean').read_text('utf8')
    rows = re.findall(r'^  \| (\d+) => (\d+)$', lean, re.MULTILINE)
    check(len(rows) == 36 and {int(b): int(m) for b, m in rows} == roots, 'Lean roots')
    check(set(roots) == {b for b in range(3, 52) if b % 4 != 3}, 'Missing base')
    for b, root in roots.items():
        expected = list(range(1, b-1))
        check(root >= 1 and sorted(digits(root*(root+1), b)) == expected, b)
    for b in range(3, 52, 4):
        check(sum(range(1, b-1)) % 2 == 1 and b % 2 == 1, b)
    check(roots[46] == 45*(46**22-1)//47-46**11, 'Previously known base-46 formula')
    rows = data['discovery']
    check(sorted(rows) == ['44', '48', '49', '50'], 'Discovery list')
    for key, row in rows.items():
        b, h, D, p, rho, e = (row[k] for k in ('b', 'h', 'D', 'p', 'rho', 'e'))
        a, H, L, T, t, m, value = (int(row[k]) for k in ('a', 'H', 'L', 'T', 't', 'm', 'value'))
        B = b**h
        check(str(b) == key and 0 <= t <= T and m == roots[b] == a+D*t, b)
        check(a % (b-1) == rho and D % (b-1) == 0 and e >= 0, b)
        check(t % b**4 == row['prefix4'] and D*(2*a+1) == p*B+e, b)
        check(divmod(a*(a+1), B) == (H, L) and L+e*T+D*D*T*T < B, b)
        check(divmod(value, B) == (H+p*t, L+e*t+D*D*t*t), b)
        check(m*(m+1) == value and digits(value, b)[::-1] == row['word'], b)
    print('Verified 36 examples, 13 parity obstructions and four search certificates.')
    return data


def trials(limit=1024):
    from collections import Counter
    checked = 0
    for b in range(4, limit+1):
        if b % 4 == 3:
            continue
        h = b//2-1
        if b % 4 == 0:
            m = (b-1)*b**h//(b+1)
            edits = [] if b == 4 else [(0, 2, 3), (h, 6, 5)]
        elif b % 2 == 0:
            q = b**(h//2)
            m = (b-1)*(q*q-1)//(b+1) + (q if b % 8 == 2 else -q)
            edits = [(0, 2, 1), (h, b-2, b-3)] if b % 8 == 2 else []
        elif b < 17:
            m = {5: 6, 9: 924, 13: 431493}[b]
            edits = []
        else:
            r = b//4
            m = (b**(2*r)-1)//(b-1)+r-1
            edits = [(0, (r % 4+1)*r-r//4, 2*r), (1, 2*r+1+r//4, 2*r+1)]
        ds = digits(m*(m+1), b)
        wanted = list(range(1, b-1))
        counts = Counter(ds)
        check(m > 0 and len(ds) == b-2 and min(ds) >= 1 and max(ds) <= b-2, b)
        check(max(counts.values()) <= 2 and len(set(wanted)-set(ds)) == len(edits), b)
        for j, old, new in edits:
            check(ds[j] == old and counts[old] == 2 and not counts[new], b)
            ds[j] = new
        check(sorted(ds) == wanted, b)
        checked += 1
    print(f'Replayed the uniform construction for {checked} allowed bases through {limit}.')


def high_pairs(k, width):
    states = [(0, 0)]
    p = 1
    for _ in range(width):
        p *= 10
        states = [(y, w) for a, c in states
                  for y in range(10*a, 10*a+4)
                  for w in range(10*c, 10*c+(1 if p <= 100 else 4))
                  if 250*y*y+100*p*w <= k*p*p and
                  9*k*p*p <= 250*(3*y+1)**2+300*p*(3*w+1)+9]
    return states


def small(x):
    return x >= 0 and max(str(x)) <= '3'


def check89():
    from itertools import product
    for d, expected in [(3, 4), (4, 6)]:
        N = 10**d
        inv = pow(3, -1, N)
        words = [sum(u*10**i for i, u in enumerate(v)) for v in product(range(4), repeat=d)]
        hits = []
        for x in words:
            if not small(-(x+9)*inv % N):
                continue
            for y in words:
                if not small(-(50*x+y+1)*inv % N):
                    continue
                for r in (1, 2, 16, 17):
                    if small(-(75*x*x+50*y+r)*inv % N):
                        hits.append((x, y, r))
        check(len(hits) == expected and all(y >= 200 for x, y, r in hits), ('89 trail', d))
        if d == 4:
            check(all(r == 1 and y % 100 == 0 and x % 10 == 2 for x, y, r in hits), '89 carry')
    states = [(k, 0, 0, 0, 0) for k in (3, 4, 23)]
    for d in range(1, 14):
        p = 10**d
        new = []
        for k, a, b, c, e in states:
            for y in range(10*a, 10*a+4):
                for w in range(10*e, 10*e+(1 if p <= 100 else 4)):
                    if 250*y*y+100*p*w > k*p*p:
                        continue
                    if 9*k*p*p > 250*(3*y+1)**2+300*p*(3*w+1)+9:
                        continue
                    for x in (10*b, 10*b+3):
                        u = (2*y+x+1)//6
                        if 10*c <= u < 10*c+4 and 2*y+x <= 6*u+2:
                            new.append((k, y, x, u, w))
        states = new
        if d in (3, 9, 13):
            cap = 3 if d == 3 else 33
            check(states and all(k == 23 and x <= cap for k, y, x, u, w in states), d)
    check({(y, x) for k, y, x, u, w in states} ==
          {(3033003000313, 33), (3033003000320, 33)}, '89 survivors')
    print('Verified both suffix tests and the two possible length-13 prefixes for 89.')


def section_words(k, a):
    if k == 0:
        return [0]
    return [d+10*y for d in range(4) for v in range(4)
            if (a+18+3*v-8*d) % 10 == 0
            for y in section_words(k-1, (a+18+3*v-8*d)//10)]


def check96():
    pairs = high_pairs(26, 9)
    check(len(pairs) == 25, '96 high pairs')
    attempts = 0
    for y, _ in pairs:
        for a in range(4):
            for x in section_words(6, a):
                for b in range(20):
                    w = ((8*y+2-50*x-b)*666667) % 10**6
                    check(not small(w), ('96 overlap', y, a, x, b, w))
                    attempts += 1
    total = 0
    for i in range(2, 10):
        xs = section_words(i, 11)
        for j in range(i, min(10, i+4)):
            n = 3*i+j
            if n <= 10:
                continue
            T = 10**i
            for y, _ in high_pairs(26, j-1):
                for e in range(4):
                    for x in xs:
                        z = ((10*y+e)*T+x)*T**2+T//3
                        v = 26*10**(2*n-1)-(25*z*z+14*z+2)
                        check(v < 0 or not small(v//T**3 % 10**(2*n-1-3*i)), ('96 short', i, j, z))
                        total += 1
    check((attempts, total) == (44000, 20520), '96 inventory')
    print('Verified 25 pairs, 44,000 carry checks and 20,520 short cases for 96.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='Compile all 16 Lean files')
    parser.add_argument('--search', action='store_true', help='Run the four hinted searches')
    parser.add_argument('--compiler', default='lean', help='Path to Lean 4.33.1')
    parser.add_argument('--build', default=Path('scratch'), type=Path, help='Parent of the fresh build')
    opt = parser.parse_args()
    manifest()
    meta = json.loads((HERE/'verification.json').read_text('utf8'))
    check(set(meta['reports']) == set(meta['sources']) == set(MODULES), 'Module list')
    for mod in MODULES:
        code = (HERE/(mod+'.lean')).read_bytes()
        check(hashlib.sha256(code).hexdigest() == meta['sources'][mod], mod)
        audit(mod, meta['reports'][mod])
    print(f'Checked recorded axiom lists for {len(MODULES)} Lean modules.')
    data = pronic()
    trials()
    check89()
    check96()
    if opt.search:
        import runpy
        search = runpy.run_path(str(HERE/'search.py'))
        for b, row in data['discovery'].items():
            m, t, nodes = search['recover'](int(b))
            check(str(m) == row['m'] and str(t) == row['t'], ('Search mismatch', b))
            print(f'PASS base {b} in {nodes:,} search nodes', flush=True)
    if opt.lean:
        compile_lean(opt.compiler, opt.build, meta['reports'])
    print('All requested checks passed.')


if __name__ == '__main__':
    main()
