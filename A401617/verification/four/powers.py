"""Fixed binary automata for four consecutive equal base-2**r digits.
The total binary length is M+1 with M a multiple of 60. Prepend r-1 zeros
so the first group ends at the initial one. All groups have width r.
"""
from collections import deque
W=(0,100000,83928,54369)
def states(r):
    patterns={bin(k)[2:].zfill(r)*4 for k in range(1,2**r-1)}
    good={p[:j] for p in patterns for j in range(4*r)}
    def step(prefix,y):
        t=prefix+y
        found=t in patterns
        while t not in good:t=t[1:]
        return t,found
    def transition(s):
        t,p,j=s
        for bit in ("0","1"):
            u=(1 if bit=="1" else -1)
            v=t+u if u*t>0 else u
            if abs(v)==4:continue
            f,h=step(p,bit)
            yield v,f,(j-1)%r,h and j==1
    start=(1,"0"*(r-1)+"1",0)
    idx={start:1}
    todo=deque([start])
    links=[]
    while todo:
        s=todo.popleft()
        m=[]
        for v,f,j,hit in transition(s):
            if hit:
                m.append(-W[abs(v)])
            else:
                q=(v,f,j)
                if q not in idx:
                    idx[q]=len(idx)+1
                    todo.append(q)
                m.append(idx[q])
        if len(m)<2:m.append(0)
        links.append((W[abs(s[0])],*m))
    return links

def solve(lst,a,lam=16500):
    d=[0]*(1+len(lst))
    for i in range(1200):
        changed=0
        for j,(w,l,r) in enumerate(lst,1):
            v=(d[l] if l>=0 else -l)+(d[r] if r>=0 else -r)
            y=min(w,max(0,(v*10000-a*w+lam-1)//lam))
            if y!=d[j]:changed+=1;d[j]=y
        if not changed or d[1]==100000:return d[1],i+1
    raise RuntimeError('Not stabilized')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    total=0
    for r,a in enumerate((193,51,11,2),2):
        lst=states(r)
        root,steps=solve(lst,a)
        assert root<100000
        print('power',2**r,'states',len(lst),'cost',a,'root',root,'steps',steps)
        total+=root
    assert total<4000
    print('power sum',total,'PASS')
