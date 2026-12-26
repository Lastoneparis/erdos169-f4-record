# Rigorous lower bound: explicit finite 3-AP-free set F (max N) + extension blocks (Lemma 1) + doubling tail.
# All contributions of structured parts are Jensen lower bounds  sum_{e in piece} 1/(X+e) >= c^2/(X c + s).
import sys, json, bisect, math
from flint import arb, ctx
from blocks import levels_of, stats, LEV
ctx.prec=256
SC=10**60
def pieces_struct(pat, K=4096):
    L=levels_of(pat); Bs=[1]
    for P,D in L: Bs.append(Bs[-1]*P)
    s=len(L); tops=1
    while s>0 and tops*len(L[s-1][1])<=K:
        s-=1; tops*=len(L[s][1])
    cb=1
    for i in range(s): cb*=len(L[i][1])
    sb=0
    for i in range(s): sb+=sum(L[i][1])*Bs[i]*(cb//len(L[i][1]))
    offs=[1]
    for i in range(s,len(L)):
        offs=[o+d*Bs[i] for o in offs for d in L[i][1]]
    return [(cb, cb*o+sb) for o in offs]      # (count, sum of elements of E in piece)
def jensen(pieces, X):
    t=arb(0)
    for c,s in pieces: t+=arb(c)*c/(arb(X)*c+s)
    return t
def merge(pieces, k):
    """merge consecutive pieces to at most k (valid partition, Jensen remains lower bound)."""
    if len(pieces)<=k: return list(pieces)
    g=math.ceil(len(pieces)/k); out=[]
    for i in range(0,len(pieces),g):
        ch=pieces[i:i+g]; out.append((sum(c for c,_ in ch), sum(s for _,s in ch)))
    return out
def tail_doubling(pieces, N, depth=80, cap=4096):
    P=list(pieces); Nj=N; tot=arb(0)
    for j in range(depth):
        X=2*Nj-1
        tot+=jensen(P,X)
        P=merge(P+[(c,s+X*c) for c,s in P],cap); Nj=X+Nj
    return tot   # remaining copies dropped (positive) -> lower bound
def evaluate(F, ext, verbose=True):
    F=sorted(F); N=F[-1]
    lo=sum(SC//x for x in F)
    fin=arb(lo)/SC
    # pieces of F: chunks by factor 1.02
    pcs=[]; prev=0; x=2.0
    cuts=[]
    while x<N: cuts.append(int(x)); x*=1.02
    for c in cuts+[N+1]:
        i=bisect.bisect_left(F,c); seg=F[prev:i]
        if seg: pcs.append((len(seg),sum(seg)))
        prev=i
    pcs=merge(pcs,2048)
    extsum=arb(0)
    for pat in ext:
        n,m=stats(pat); X=2*N-1+max(0,m-N)
        assert X>=2*N-1 and m<=X-N+1
        ps=pieces_struct(pat)
        assert sum(c for c,_ in ps)==n
        cb=jensen(ps,X); extsum+=cb
        pcs+=merge([(c,s+X*c) for c,s in ps],256)
        if verbose: print(" ext",pat,"N",N,"X",X,"contrib>=",cb.lower().str(12))
        N=X+m
    tail=tail_doubling(pcs,N)
    tot=fin+extsum+tail
    return fin,extsum,tail,tot
if __name__=="__main__":
    F=[int(l) for l in open(sys.argv[1])]
    ext=json.load(open(sys.argv[2])) if len(sys.argv)>2 else []
    fin,es,tl,tot=evaluate(F,ext)
    print("finite  ", fin.str(30)); print("ext     ", es.lower().str(25)); print("tail    ", tl.lower().str(25))
    print("TOTAL >= ", tot.lower().str(25))
