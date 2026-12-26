import json, itertools, sys
Q=10**45
K=int(sys.argv[2]) if len(sys.argv)>2 else 4096
import sys, os
# usage: python3 gen.py <path to a clone of github.com/toomasb/erdos-169-records>
plan=json.load(open(os.path.join(sys.argv[1],'claude','e169','plan.json')))
ext=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','k3','data','ext_plan.json')))
w=[0,5,8,18,19,23,26,40,43,49,50,56,59,65,66,70,85,88,96,101,103,108,116,119,134,138,139,145,148,154,155,161,164,178,181,185,186,196,199,204]
alph=[]
def aid(P,D):
    key=(P,tuple(D))
    if key not in alph: alph.append(key)
    return alph.index(key)
blocks=[([], [0,1,3,4,9,10,12,13])]
for st in plan: blocks.append(([(P,D) for P,D in st['levels']], st['T']))
dig={'w':(275,w),'c':(3,[0,1])}
for pat in ext:
    L=[dig[ch] for ch in pat]; blocks.append((L[:-1], L[-1][1]))
N=0; tot=0; terms=0; out=[]
for i,(L,T) in enumerate(blocks):
    Bs=[1]
    for P,D in L: Bs.append(Bs[-1]*P)
    top=sum(max(D)*b for (P,D),b in zip(L,Bs))+max(T)*Bs[-1]
    W=top+1
    X= 0 if i==0 else 2*N-1+max(0,W-N)
    levs=[(P,D) for P,D in L]+[(None,T)]
    s=len(levs); tops=1
    while s>0 and tops*len(levs[s-1][1])<=K: s-=1; tops*=len(levs[s][1])
    s=min(s,len(L))
    C=Bs[s]; c=1; sl=0
    for (P,D) in L[:s]:
        pass
    # cnt0/sm0 as in Lean (recursive from the top of L1 down): cnt0 ((P,D)::L)=|D|*cnt0 L; sm0=cnt0 L*sum D+|D|*P*sm0 L
    def cnt0(LL): return 1 if not LL else len(LL[0][1])*cnt0(LL[1:])
    def sm0(LL): return 0 if not LL else cnt0(LL[1:])*sum(LL[0][1])+len(LL[0][1])*LL[0][0]*sm0(LL[1:])
    c=cnt0(L[:s]); sl=sm0(L[:s])
    part=0
    for combo in itertools.product(*[D for P,D in levs[s:]]):
        h=sum(d*b for d,b in zip(combo,[1]+[x//C for x in Bs[s+1:]])) if False else None
        t=sum(d*b for d,b in zip(combo,Bs[s:]))
        assert t%C==0; h=t//C
        S=c*(X+1+C*h)+sl
        part+=(Q*c*c)//S; terms+=1
    tot+=part
    for (P,D) in L: aid(P,D)
    out.append((X,L,T,s))
    N=X+W
print('K',K,'terms',terms,'total',tot, '%.12f'%(tot/Q), file=sys.stderr)
# emit Lean (blocks highest first)
names={}
lines=['module','','public import K3.Blocks','','@[expose] public section','','namespace K3','']
for j,(P,D) in enumerate(alph):
    lines.append(f'def dig{j} : ℕ × List ℕ := ({P}, {list(D)})')
lines.append('def alphabet : List (ℕ × List ℕ) := ['+', '.join(f'dig{j}' for j in range(len(alph)))+']')
lines.append('')
def lev(L): return '['+', '.join(f'dig{aid(P,D)}' for P,D in L)+']'
items=[]
for idx,(X,L,T,s) in enumerate(out):
    lines.append(f'def blk{idx} : Block := ⟨{X}, {lev(L)}, {list(T)}, {s}⟩')
lines.append('')
lines.append('/-- the 45 blocks, highest first -/')
lines.append('def blocks : List Block := ['+', '.join(f'blk{i}' for i in reversed(range(len(out))))+']')
lines.append('')
lines.append(f'/-- value computed by the untrusted generator (re-checked by the kernel) -/')
lines.append(f'def expectedLB : ℕ := {tot}')
lines.append('')
lines.append('end K3')
open('K3/Data.lean','w').write('\n'.join(lines)+'\n')
