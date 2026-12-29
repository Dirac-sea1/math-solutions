"""Compare the two saved 52,000-column runs and rederive the boundary table.

Run in the isolated build directory with both streams present.
"""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from check import graph, stream, selftest
import argparse
import csv
import io
import json

N=52000
CAPTURED=65000
HEADER=["m","first_above","gaps_before","order_of_square","side","first_possible_AP",
        "first_actual_AP","actual_triple","cells_examined","comparison"]

def cell(t):
    return "-" if t is None else ",".join(map(str,t))

def first_ap(rows):
    # Minimize the latest among three independent first occurrences. Work
    # directly with the annotation bits and do not use the online detector.
    at={}
    for x,y,flag in rows:
        if flag and x>y:
            at.setdefault(x-y,(x,y))
            if len(at)>=3:
                # Stop once we see the first hit. The new gap may be any term.
                for p,q in combinations(sorted(at),2):
                    if 2*q-p in at:
                        return max(at[p],at[q],at[2*q-p])
    return None

def summaries(one,two):
    a=[line.split() for line in (one/"run.txt").read_text().splitlines()]
    b=[line.split() for line in (two/"run.txt").read_text().splitlines()]
    assert len(a)==len(b)==39
    for m,(f,r) in enumerate(zip(a,b)):
        assert str(m)==f[0]==r[0]
        assert f[1:3]==r[2:4] and f[3]==r[-3]
        assert int(f[4])==(min(CAPTURED,sum(int(u[3]) for u in a[m:])) if m>=10 else 0)
    assert sum(int(u[3]) for u in a)==N*(N+1)//2
    return a,b

def evaluate(one,two):
    a,b=summaries(one,two)
    data=(one/"layers.tsv").read_bytes()
    assert data==(two/"layers.tsv").read_bytes()
    print("Identical annotated streams.",len(data.splitlines()),"records")
    print("SHA-256 of raw stream",sha256(data).hexdigest())
    output=io.StringIO()
    tab=csv.writer(output,delimiter="\t",lineterminator="\n")
    tab.writerow(HEADER)
    records=[]
    keys=[]
    for k,rows in stream(one/"layers.tsv"):
        keys.append(k)
        assert len(rows)==int(a[k][-1])
        assert all(0<=y<=x<N and v in (0,1) for x,y,v in rows)
        assert all(u[:2]<v[:2] for u,v in zip(rows,rows[1:]))
        assert rows[0][:2]==tuple(map(int,a[k-1][1:3]))
        if k==38:
            assert not any(v for x,y,v in rows)
            continue
        m=k+1
        res=graph(k,rows)
        records.append(res)
        end=tuple(map(int,a[m][1:3]))
        first={}
        count=0
        for x,y,v in rows:
            if (x,y)==end:break
            if not v:continue
            count+=1
            if x>y:first.setdefault(x-y,x)
        assert count==int(b[m][5])
        assert [f"{g}@{first[g]}" for g in sorted(first)]==b[m][7:-4]
        assert sorted(first)==res["gaps"]
        assert all(p+r!=2*q for p,q,r in combinations(sorted(first),3))
        assert res["conflict"] is None
        if m==38:
            assert end==(-1,-1) and len(rows)<CAPTURED
            assert not first and count==110 and res["square"] is None
            tab.writerow([m,"unseen","none","-","-","-","-","-",res["examined"],"x<52000 only"])
            continue
        assert 11<=m<=37
        assert res["square"]==res["certificate"] and res["square"][0]==end
        assert res["timing"] and res["stable"]
        assert end<res["upper_ap"][0]<=res["true_ap"][0]
        assert first_ap(rows)==res["true_ap"][0]
        tab.writerow([m,cell(end),cell(sorted(first)),cell(res["certificate"][0]),
                      res["certificate"][1],cell(res["upper_ap"][0]),cell(res["true_ap"][0]),
                      cell(res["true_ap"][1]),res["examined"],"both tests"])
    assert keys==list(range(10,39))
    return output.getvalue(),records

def table_markdown(tsv):
    rows=list(csv.reader(io.StringIO(tsv),delimiter="\t"))
    assert rows[0]==HEADER
    title=["Colour","First above","Earlier gaps","Certified square","Side",
           "Possible AP","Actual AP","Actual triple","Examined","Scope"]
    def render(row):
        return "| " + " | ".join(v.replace(",", ", ") for v in row) + " |"
    return "\n".join([
        "# Boundary table",
        "",
        "A pair denotes (column, smaller coordinate). AP denotes a nonconstant",
        "three-term arithmetic progression of positive gaps. The possible",
        "projection is the upper graph estimate. Examined counts the sites",
        "read from the preceding threshold stream. Both tests means timing and",
        "stability were checked for every cut at that colour.",
        "",
        render(title), "|" + "---|"*len(title),
        *[render(r) for r in rows[1:]], ""
    ])

def main():
    if not __debug__:raise RuntimeError("Enable Python assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("first",type=Path)
    p.add_argument("mirror",type=Path)
    p.add_argument("--table",type=Path)
    p.add_argument("--details",type=Path)
    args=p.parse_args()
    selftest()
    t,details=evaluate(args.first,args.mirror)
    if args.table:args.table.write_bytes(t.encode())
    else:assert table_markdown(t).encode()==Path(__file__).with_name("results.md").read_bytes()
    if args.details:args.details.write_text(json.dumps(details,indent=1)+"\n",encoding="utf-8")
    print("Verified full cuts for m=11..37. For m=38 the range is x<52000.")

if __name__=="__main__": main()
