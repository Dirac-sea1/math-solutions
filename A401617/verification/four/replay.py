"""Rebuild the return certificates and check them in an isolated directory."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = [
   # base, bins, charge, down bits, exponent, up bits, exponent, root cap
   (3,4500,635,485,306,1054,665,2000),
   (5,10000,190,1493,643,339,146,2000),
   (6,10800,130,791,306,1719,665,2000),
   (7,15316,87,1603,571,5115,1822,2000),
   (9,18000,51,485,153,2108,665,2000),
   (10,20000,40,2136,643,2621,789,2000),
   (11,22000,33,3411,986,3283,949,2000)
]


def audit_header(b,n,c,h,p,k,q,root):
    """Independently obtain both paths using integer comparisons only."""
    a,z = b**p,b**q
    assert a*100000 < 99999*2**h and z*100000 > 100001*2**k
    assert a*100 > 99*2**h and z*100 < 101*2**k
    assert n % 2 == 0 and 3*n < 200000
    # Common denominator 2**(m+1) at the initial interval.
    m = max(h,k)
    low,mid,high = a<<(m-h),1<<m,z<<(m-k)
    floor_min = (low*n)>>(m+1)
    out = [f'enum {{base={b},grid={n},price={c},bottom={floor_min},ceiling={root}}};']
    for length,lo,hi,end,tag in [(h,mid,high,a,'shorter'),(k,low,mid,z,'longer')]:
        out.append(f'static const int {tag}[][3]={{')
        s=1
        for bit in range(1,length+1):
            den=1<<(m+1+bit)
            t=s*b if hi*s*b<=den else s
            assert hi*t<=den<hi*t*b
            l=lo*t*n//den
            u=(hi*t*n+den-1)//den
            out.append(f'{{{t//s},{l},{u}}},')
            s=t
        assert s==end
        assert lo*s>=low*2**length and hi*s<=high*2**length
        out.append('};')
    return '\n'.join(out)+'\n'


def utc():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources():
    return {p.name:digest(p) for p in sorted(HERE.iterdir()) if p.suffix in ('.c','.py')}


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser=ArgumentParser()
    parser.add_argument('--compiler',required=True,type=Path)
    args=parser.parse_args()
    cc=args.compiler.resolve(strict=True)
    work=ROOT/'build'/('four-'+secrets.token_hex(5))
    work.mkdir(parents=True,exist_ok=False)
    receipt=dict(start=utc(),compiler_sha256=digest(cc),files=sources(),runs=[])
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_', 'MATHLIB_'))}
    env.update(TMP=str(work),TEMP=str(work),TMPDIR=str(work),MATHLIB_CACHE_DIR=str(work))

    def call(path,command):
        r=subprocess.run(command,cwd=path,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
        if r.stdout:
            print(r.stdout.strip(),flush=True)
        if r.returncode:
            raise SystemExit(f'Failure code {r.returncode} at {path.name}')
        return r.stdout.splitlines()

    print('Run',work.name,flush=True)
    for f in ('powers.py','tail.py'):
        receipt[f]=call(work,[sys.executable,'-I','-B',HERE/f])
    for case in CASES:
        b,n,c,h,p,k,q,root=case
        d=work/str(b)
        d.mkdir()
        print('Starting base',b,utc(),flush=True)
        row=dict(start=utc(),case=case)
        call(d,[sys.executable,'-I','-B',HERE/'phase.py',*map(str,(b,n,c,h,k))])
        (d/'audit.h').write_bytes(audit_header(*case).encode('ascii'))
        for fn in ('boxes','check_table'):
            exe=d/(fn+'.exe')
            call(d,[cc,'-O3','-I.',HERE/(fn+'.c'),'-o',exe])
            row[fn]=call(d,[exe])
        row['sha256']={file:digest(d/file) for file in ['phase.h','audit.h','bounds.bin']}
        row['end']=utc()
        receipt['runs'].append(row)
        (d/'checked.json').write_text(json.dumps(row,indent=2)+'\n',encoding='ascii')
    assert sum(x[2] for x in CASES)==1166 and sum(x[7] for x in CASES)<=14000
    assert receipt['files']==sources()
    receipt.update(end=utc(),result='PASS')
    (work/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='ascii')
    print('PASS',work.name,flush=True)


if __name__=='__main__':
    main()
