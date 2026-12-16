"""Reproduce the odd-length calculation for OEIS A379603, lengths 11..125.

Default: arithmetic, control cases, transcripts and checksums.
Use --test both to compile both C11 searches and repeat the exclusions.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import time

HERE = Path(__file__).resolve().parent
HASHES = {
    'overlap': '3c5b4818d95524569c893603c7a79d94fdc2afd7d77bb0fdccd4f74c6e6cff05',
    'mirror': '42ae12815e6048e930f41f881568c572121267d5e5852cf6fe3e379f7cf55b6e',
}
GROUPS = (2,3,22,25,27)


def require(b, reason):
    if not b:
        raise ValueError(reason)


def root_gap(w):
    return (50*10**(w-2)-8)//3


def good(x):
    return all(d in '6789' for d in str(x*x))


def words():
    table = ['digits\tn\tmaximum\tmaximum_squared\tgap_from_power_of_ten']
    for w in range(7,65):
        length = 2*w-3
        M = 10**length
        n = w-2
        y = root_gap(w)
        x = M-y
        require(x == 10*(100**n-(5*10**n+1)//3)+6, 'Candidate formula')
        require(len(str(x)) == length and good(x), 'Attainment')
        q,rem = divmod(y*y,M)
        A = 2*y-q-1
        require(q == 27 and A == (10**w-100)//3, 'Leading value')
        require((M-1-A)*M+rem == x*x, 'Square split')
        pattern = '9'*(n-1)+'6'*n+'99'+'7'*(n-2)+'6'+'8'*n+'96'
        require(str(x*x) == pattern and 6*y+16 == 10**w, 'Uniform witness word')
        require(0 < y and 6*y < 10**w and 1000*M == 10**(2*w), 'Endpoint bound')
        table.append(f'{length}\t{n}\t{x}\t{x*x}\t{y}')
    return '\n'.join(table)+'\n'


def quotient_check():
    found = []
    for q in range(28):
        for a in range(4):
            for b in range(4):
                X = 10*a+b
                r = 250*X*X-10000*q
                if 0 <= r < 10000 and r+180*X+33 >= 6600:
                    found.append((q,X))
    require(found == [(2,10),(3,12),(22,30),(25,32),(27,33)], 'Prefix table')
    print('Surviving (quotient, leading word) pairs:', found)


def transcript(name, text):
    canon = text.replace('\r\n','\n').encode('ascii')
    require(sha256(canon).hexdigest() == HASHES[name], name+' transcript')
    counts, hits, groups = {}, [], []
    for line in text.splitlines():
        key,*fields = line.split()
        xs = list(map(int,fields))
        if key == 'quotient':
            groups.append(xs[0])
        elif key == 'hit':
            q,w,y = xs
            length = 2*w-3
            M = 10**length
            require(0 < y < M and y*y//M == q and good(M-y), 'Full decimal square')
            require(max(str(2*y-q-1)) <= '3', 'Complement')
            hits.append((q,w,y))
        elif key == 'count':
            q,w,low,pairs,passes,accepted = xs
            require((q,w) not in counts and low>0 and pairs>=passes>=accepted>=0,
                    'Counts out of range')
            counts[q,w] = (low,pairs,passes,accepted)
        elif key != 'index':
            raise ValueError('Unknown record')
    require(tuple(groups)==GROUPS,'Quotients')
    expected = {(q,w) for q in GROUPS for w in range(7,65)}
    expected.update((q,w) for q in [2,3] for w in [5,6])
    require(set(counts)==expected,'Missing width or quotient')
    require(sorted(hits)==[(2,5,5167),(3,6,60563)] +
            [(27,w,root_gap(w)) for w in range(7,65)],'Candidate set')
    for (q,w), row in counts.items():
        require(sum(a==q and b==w for a,b,_ in hits) == row[3],'Count differs from hits')
    for q,w,y in hits:
        if w < 7:
            require(y < root_gap(w), 'Control should falsify the shorter-length formula')
    totals = tuple(sum(row[j] for (_,w),row in counts.items() if w>=7) for j in (1,2,3))
    expected_totals = {'overlap':(6440837286,1699063,58), 'mirror':(30518249955,20118734,58)}
    require(totals == expected_totals[name], 'Reported search totals')
    print(name, 'pairs, complete tests, hits in the main range:', totals)
    print(name, 'checked',len(counts),'rows and',len(hits),'hits including two controls.')
    return sorted(hits)


def repeat(name, opt):
    d=opt.build.resolve()
    d.mkdir(parents=True,exist_ok=True)
    require(d!=HERE, 'Use a separate build directory')
    exe=d/(name+('.exe' if os.name=='nt' else '.bin'))
    args=[opt.cc,'-std=c11','-O3','-Wall','-Wextra','-ftrapv']
    if opt.sysroot:
        args+=['--sysroot',str(opt.sysroot.resolve())]
    subprocess.run(args+[str(HERE/(name+'.c')),'-o',str(exe)],check=True)
    log=d/(name+'.log')
    print('Running',name,'with progress in',log.name,flush=True)
    t0=time.monotonic()
    with log.open('wb') as fh:
        subprocess.run([str(exe)],stdout=fh,check=True)
    print(f'{name} ran in {time.monotonic()-t0:.2f} seconds.')
    return log.read_text(encoding='ascii')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--test',choices=['saved','overlap','mirror','both'],default='saved')
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    p.add_argument('--sysroot',type=Path)
    p.add_argument('--build',type=Path,default=Path('scratch'))
    opt=p.parse_args()
    quotient_check()
    require(words()==(HERE/'values.tsv').read_text(encoding='ascii'), 'Decimal table')
    data=[]
    for name in HASHES:
        text=(HERE/(name+'.log')).read_text(encoding='ascii')
        if opt.test in [name,'both']:
            new=repeat(name,opt)
            require(new==text,'Rerun differs from saved log')
            text=new
        data.append(transcript(name,text))
    require(data[0]==data[1],'Independent hit lists differ')
    print('Confirmed all 58 decimal witnesses from 11 to 125 digits, odd lengths only.')
    if opt.test!='both':
        print('Use --test both to repeat both finite exclusions.')
    else:
        print('Exclusions repeated in full. Both computations agree.')


if __name__=='__main__':
    main()
