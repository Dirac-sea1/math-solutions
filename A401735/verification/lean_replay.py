"""Local strict Lean replay. Requires the pinned OMA files and built Mathlib.
This script never fetches files and does not run a submission client.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess

NAME="oeis-a401735.R3.H2.R1.H1.R1.lean"
SHA256="f5feb578967a273d821e384a91082457f1833d823050ffa8b19d92cb26b8c7e8"
NS="OMA.R_oeis_a401735_R3_H2_R1_H1_R1"
TARGET="OMA.R_oeis_a401735_R3_H2_R1.H1"
FILES=[
    ("statements/oeis-a401735.lean","553afaf1e1dd73ab9ba15585b2e21883a14abe92",
     "OMAStatements/S_oeis_a401735.lean"),
    ("reductions/oeis-a401735.R3.lean","b054f9ec8f5ce79905d90fd313abee7e87ac7c1c",
     "OMAReductions/R_oeis_a401735_R3.lean"),
    ("reductions/oeis-a401735.R3.H2.R1.lean","9c30edebde0f133fc1278d8d4f968bcdfe3b2f5f",
     "OMAReductions/R_oeis_a401735_R3_H2_R1.lean"),
]
GUARD=("tools/oma_guard.lean","b706f59bb5a3532a0bbff16dc0ca4003d4095aa2")

def pinned(root,rel,sha):
    data=(root/rel).read_bytes()
    if hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()!=sha:
        raise ValueError(f"Unexpected Git blob for {rel}. Use the pinned bytes (LF).")
    return data

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("oma","mathlib","lean","out"):
        p.add_argument("--"+name,required=True,type=Path)
    a=p.parse_args()
    lean=a.lean.resolve()
    out=a.out.resolve()
    m=a.mathlib.resolve()
    src=Path(__file__).resolve().parents[1]/"proof"/NAME
    code=src.read_bytes()
    if hashlib.sha256(code).hexdigest()!=SHA256:
        raise ValueError("Unexpected reduction bytes")
    inputs=[(rel,pinned(a.oma,path,blob)) for path,blob,rel in FILES]
    guard=pinned(a.oma,*GUARD).decode("utf-8").removeprefix("import Lean\n")
    out.mkdir(parents=True,exist_ok=False)
    libs=[out,m/".lake/build/lib/lean",*sorted((m/".lake/packages").glob("*/.lake/build/lib/lean"))]
    if not all(d.is_dir() and os.pathsep not in str(d) for d in libs):
        raise ValueError("Expected a built Mathlib and valid search path entries")
    env={key:val for key,val in os.environ.items() if not key.upper().startswith(("LEAN_","LAKE_"))}
    env.update(LEAN_PATH=os.pathsep.join(map(str,libs)),TEMP=str(out),TMP=str(out),
               TMPDIR=str(out),XDG_CACHE_HOME=str(out))
    ver=subprocess.run([str(lean),"--version"],cwd=out,env=env,capture_output=True,
                       timeout=30,check=True).stdout.decode().strip()
    if "version 4.33.1," not in ver:raise ValueError(ver)
    print(ver)

    def compile_one(name,data,stmt=False,make=False):
        f=out/name
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(data)
        args=[str(lean),"-j2","-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
        if not stmt:args.append("-DwarningAsError=true")
        if make:args.extend(["-o",str(f.with_suffix(".olean").relative_to(out))])
        proc=subprocess.run([*args,name],cwd=out,env=env,timeout=600,capture_output=True)
        log=(proc.stdout+proc.stderr).decode("utf-8",errors="replace")
        f.with_suffix(".log").write_text(log,encoding="utf-8")
        print(name,"exit",proc.returncode)
        if proc.returncode:raise ValueError(log[-1500:])
        if stmt and (log.count("warning:")!=1 or "sorry" not in log):
            raise ValueError("Unexpected upstream statement diagnostic")
        return log

    for idx,(rel,data) in enumerate(inputs):
        compile_one(rel,data,stmt=idx==0,make=True)
    compile_one("Reduction.lean",code)
    initial,body=code.decode().split("\n",1)
    check=f"#oma_guard reduction {NS}.main {TARGET} {NS}.H1 {NS}.H2"
    names=re.findall(r"^(?:def|theorem)\s+(\w+)",body,re.M)
    if len(names)!=14:raise ValueError("Unexpected declaration list")
    audit=initial+"\n"+guard+"\n"+body+"\n"+check+"\n"
    audit+="".join(f"#print axioms {NS}.{name}\n" for name in names)
    log=compile_one("Guard.lean",audit.encode())
    if "OMA guard: ok" not in log:raise ValueError("Missing target check")
    results={}
    for name in names:
        row=next(line for line in log.splitlines() if line.startswith(f"'{NS}.{name}'"))
        if "does not depend on any axioms" in row:
            results[name]=[]
        else:
            found=set(row.split("[",1)[1].split("]",1)[0].split(", "))
            if not found<={"propext","Classical.choice","Quot.sound"}:raise ValueError(row)
            results[name]=sorted(found)
    (out/"audit.json").write_text(json.dumps(results,indent=1)+"\n",encoding="utf-8")
    print(f"Strict local replay passed for {len(names)} declarations. Both hypotheses are open.")

if __name__=="__main__":main()
