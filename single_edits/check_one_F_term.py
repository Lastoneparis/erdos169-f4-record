#!/usr/bin/env python3
# Independent check of E = (A \ Rem) ∪ F, A = K(S,55)+1 (Walker). Part 1: one F-term case (exact carry automaton) + bitmap for part 2.
# usage: python check_one_F_term.py edits_G.txt   (then python check_two_F_terms.py)
import sys, math, time, numpy as np
from multiprocessing import Pool
b=55; S=[0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47]; Ss=set(S)
L=open(sys.argv[1]).read().split('\n'); F=sorted(map(int,L[2].split())); Rem=sorted(map(int,L[3].split()))
def inK(u):
    if u<0: return False
    while u:
        if u%b not in Ss: return False
        u//=b
    return True
inA=lambda n: n>=1 and inK(n-1)
RemS=set(Rem); FS=set(F)
assert len(F)==len(FS) and len(Rem)==len(RemS)
assert all(inA(r) for r in Rem), "Rem not inside A"
assert not any(inA(x) for x in F), "F meets A"
print(f'|F|={len(F)} max={F[-1]}  |Rem|={len(Rem)}  F∩A=∅, Rem⊂A', flush=True)

def aps_one(args):
    """All 4-APs with x at index i and the 3 other terms in A (exact base-55 carry automaton, every d>=1).
    Returns inf=True if the set of such d is infinite (cycle in the co-accessible part); then the list is incomplete."""
    x,i=args; c=x-1; cd=[]
    while c: cd.append(c%b); c//=b
    Lc=len(cd); ms=[k-i for k in range(4) if k!=i]
    start=(0,0,0,0); edges={}; todo=[start]; seen={start}
    while todo:
        s=todo.pop(); p=s[0]; cj=cd[p] if p<Lc else 0; out=[]
        for dj in range(b):
            nc=[]
            for m,car in zip(ms,s[1:]):
                t=cj+m*dj+car
                if t%b not in Ss: break
                nc.append(t//b)
            else:
                ns=(min(p+1,Lc),)+tuple(nc); out.append((dj,ns))
                if ns not in seen: seen.add(ns); todo.append(ns)
        edges[s]=out
    Z=(Lc,0,0,0)
    if Z not in seen: return x,i,[],False
    rev={}
    for s,out in edges.items():
        for dj,ns in out: rev.setdefault(ns,[]).append(s)
    co={Z}; st=[Z]
    while st:
        s=st.pop()
        for q in rev.get(s,[]):
            if q not in co: co.add(q); st.append(q)
    memo={}; onstack=set(); inf=[False]
    def Fv(s):
        if s in memo: return memo[s]
        if s in onstack: inf[0]=True; return []
        onstack.add(s); vals=[0] if s==Z else []
        for dj,ns in edges[s]:
            if ns not in co or (s==Z and ns==Z and dj==0): continue
            for v in Fv(ns): vals.append(dj+b*v)
        onstack.discard(s); memo[s]=vals; return vals
    ds=[d for d in Fv(start) if d>0]
    return x,i,ds,inf[0]
if __name__=='__main__':
    t0=time.time(); tot=0; unhit=0; infin=0
    with Pool(4) as pool:
        for x,i,ds,inf in pool.imap_unordered(aps_one,[(x,i) for x in F for i in range(4)],chunksize=200):
            infin+=inf
            for d in ds:
                terms=[x+(k-i)*d for k in range(4)]
                assert all(inA(t) for k,t in enumerate(terms) if k!=i)
                tot+=1
                if not any(t in RemS for t in terms): unhit+=1
    print(f'one F-term case: {tot} progressions with 3 terms in A, NOT blocked by Rem = {unhit}, infinite families = {infin}  [{time.time()-t0:.0f}s]',flush=True)
    # >= 2 F-terms: bounded (all terms <= 4*max F); build a bitmap of E
    LIM=4*F[-1]+10; t0=time.time()
    lev=np.array([0],dtype=np.int64); Ks=[lev]; p=1
    while p<=LIM:
        lev=np.concatenate([lev+s*p for s in S]); lev=lev[lev<=LIM]; p*=b
    Aall=np.unique(lev)+1
    Aall=Aall[~np.isin(Aall,np.array(Rem))]
    Earr=np.unique(np.concatenate([Aall,np.array(F)]))
    bits=np.zeros(LIM//8+2,dtype=np.uint8)
    by=Earr>>3; bv=(1<<(Earr&7)).astype(np.uint8)
    u,st=np.unique(by,return_index=True); bits[u]=np.bitwise_or.reduceat(bv,st)
    np.save('bits.npy',bits); np.save('F.npy',np.array(F))
    print(f'bitmap of E up to {LIM}: {len(Earr)} elements [{time.time()-t0:.0f}s]',flush=True)
