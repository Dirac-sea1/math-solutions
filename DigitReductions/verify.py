"""Replay the two digit investigations.

The default is a quick, offline consistency check. Run inside a matching
Mathlib environment with --lean to repeat the standalone formal proofs.
Use --upstream DIR for the two reduction proofs against pinned sources.
No network requests or package installation.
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
from time import monotonic

HERE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SOURCES = ('EvenBenchmark','OddBenchmark','PronicCoverage','DecimalGap',
           'DecimalWindows','DecimalTree','DecimalMaxima','DecimalZeroBlock')


def check(ok, why):
    if not ok:
        raise ValueError(why)


def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def audit(lines):
    for line in lines:
        m = re.fullmatch(r"'[^']+' depends on axioms: \[([^]]*)\]", line)
        check(m is not None and set(m[1].split(', ')) <= ALLOWED, line)


def validate():
    paths = set()
    for row in (HERE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = row.split('  ',1)
        check(Path(name).name == name and name not in paths, 'Bad manifest path')
        paths.add(name)
        check(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==digest, name)
    meta = json.loads((HERE/'verification.json').read_text(encoding='utf8'))
    check(set(meta['supplementary_lean_checks'])==set(SOURCES),'Module inventory')
    check(len(meta['local_reduction_checks'])==2,'Expected two reductions')
    for key, row in meta['local_reduction_checks'].items():
        name = key+'.lean'
        b = (HERE/name).read_bytes()
        check(name in paths and row['path']=='reductions/'+name and
              hashlib.sha256(b).hexdigest()==row['sha256'] and blob(b)==row['git_blob'],name)
        check(row['checked'] and row['guard']=='OMA guard: ok',name)
        audit(row['reports'])
    for key, lines in meta['supplementary_lean_checks'].items():
        check(key+'.lean' in paths and lines,key)
        audit(lines)
    print('Manifest, two Git blobs and saved axiom reports agree.')
    return meta


def base_digits(x, b):
    ds=[]
    while x:
        x,a=divmod(x,b)
        ds.append(a)
    return ds


def examples():
    # The finite loop illustrates the formulas. The Lean proofs have no base cutoff.
    tested=0
    for b in range(4,301):
        if b%4==3:
            continue
        if b%2==0:
            h=b//2-1
            m=b**(h+1)//(b+1)
        else:
            r=b//4
            h=2*r
            m=(b**h-1)//(b-1)+r-1
        ds=base_digits(m*(m+1),b)
        missing=set(range(1,b-1))-set(ds)
        check(m>0 and len(ds)==b-2 and missing<={h,h+1},b)
        if b%2==0:
            check(m%(b-1)==0 and sorted(ds+[h,h+1])==list(range(b)),b)
        else:
            check(sorted(ds[2:]+[h,h+1])==list(range(1,b-1)),b)
        tested+=1
    check(tested==223,'Base count')
    for b,m in [(10,3672),(18,2750336517),(26,19463766853506024),
                (34,563492566551957917452709),(42,46113341807998386308985972720559)]:
        check(sorted(base_digits(m*(m+1),b))==list(range(1,b-1)),b)
    print('Checked the formulas on',tested,'bases, plus five full permutations.')
    for n in range(5,25):
        m=10*(100**n-(5*10**n+1)//3)+6
        check(len(str(m))==2*n+1 and min(str(m*m))>='6',n)
    print('Checked all 20 witnesses at odd lengths 11 to 49.')


def tree():
    # Independent traversal using the quadratic with the +1 already
    # included. Generate v by its residue and check the upper block.
    for c,targets in [(13,(249,10722,70276)),(17,(634,29748,199492)),(14,(421,20010,134281))]:
        levels = dict(zip([12,20,24],targets))
        vals = [0]
        p=1
        for n in range(1,25):
            pnew=p*10
            pfull=pnew*p
            nxt=[]
            for z in vals:
                for digit in range(4):
                    x=z+digit*p
                    t=(50*x+c)**2//100+1
                    v=(-t)%pnew
                    if v//p>3:
                        continue
                    nxt.append(x)
                    if n>=5:
                        k,rem=divmod(t-1,pfull)
                        if k in (2,3,22,25):
                            check(max(str(pfull-1-rem))>'3',(c,n,x))
            vals,p=nxt,pnew
            if n in levels:
                check(len(vals)==levels[n],(c,n,len(vals)))
        print('c =',c,'remaining low words at depth 24:',len(vals),'complete hits: 0')


def compile_lean(meta, opt):
    exe=shutil.which(opt.compiler)
    check(exe is not None,'Lean executable not found. Set --compiler.')
    exe=str(Path(exe).resolve())
    v=subprocess.check_output([exe,'--version'],encoding='utf8')
    check(('version '+meta['lean'].lstrip('v')) in v,'Expected '+meta['lean'])
    env=os.environ.copy()
    paths=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    tmp=opt.build.resolve()/('digits-'+secrets.token_hex(5))
    tmp.mkdir(parents=True,exist_ok=False)
    print('Fresh build directory:',tmp)
    env['LEAN_PATH']=os.pathsep.join([str(tmp)]+paths)

    def build(name, data, reports=None):
        src=tmp/(name+'.lean')
        src.parent.mkdir(parents=True,exist_ok=True)
        src.write_bytes(data)
        cmd=[exe]
        if reports is not None:
            cmd+=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
        cmd+=['-o',name+'.olean',name+'.lean']
        print('Checking',name,flush=True)
        start=monotonic()
        r=subprocess.run(cmd,cwd=tmp,env=env,capture_output=True,encoding='utf8')
        if r.returncode:
            raise RuntimeError(r.stdout+r.stderr)
        if reports is not None:
            actual=[s for s in r.stdout.splitlines() if 'depends on axioms:' in s]
            check(actual==reports,('Axiom report mismatch',name,actual))
            audit(actual)
        print(f'  OK in {monotonic()-start:.2f} s',flush=True)

    if opt.lean or opt.zero_block:
        for name in (SOURCES if opt.lean else ('DecimalZeroBlock',)):
            build(name,(HERE/(name+'.lean')).read_bytes(), meta['supplementary_lean_checks'][name])
    if opt.upstream:
        for rel,h in meta['upstream_files'].items():
            data=(opt.upstream/rel).read_bytes().replace(b'\r\n',b'\n')
            check(blob(data)==h,('Pinned source mismatch',rel))
            folder,kind=('OMAReductions','R_') if rel.startswith('reductions/') else ('OMAStatements','S_')
            name=folder+'/'+kind+Path(rel).stem.replace('-','_').replace('.','_')
            build(name,data)
        for ix,(key,row) in enumerate(meta['local_reduction_checks'].items()):
            data=(HERE/(key+'.lean')).read_bytes()
            for s in row['reports']:
                decl = s.split("'")[1]
                data+=('\n#print axioms _root_.'+decl+'\n').encode()
            build('CheckReduction'+str(ix),data,row['reports'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true',help='Compile the eight standalone Mathlib modules')
    p.add_argument('--zero-block',action='store_true',help='Compile the standalone zero-block bound')
    p.add_argument('--compiler',default='lean',help='Lean 4.33.1 executable')
    p.add_argument('--upstream',type=Path,help='Check reductions using a pinned upstream source checkout')
    p.add_argument('--tree',action='store_true',help='Independently repeat the finite digit enumeration')
    p.add_argument('--build', type=Path, default=Path('scratch'), help='Parent of a fresh build directory')
    opt=p.parse_args()
    meta=validate()
    examples()
    if opt.tree:
        tree()
    if opt.lean or opt.upstream or opt.zero_block:
        compile_lean(meta,opt)
    else:
        print('No Lean compiler ran. Use --lean, --zero-block or --upstream to check proofs.')


if __name__=='__main__':
    main()
