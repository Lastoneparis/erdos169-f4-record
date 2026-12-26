# Block families and fast/rigorous block-contribution evaluation.
import numpy as np
D275=[0,5,8,18,19,23,26,40,43,49,50,56,59,65,66,70,85,88,96,101,103,108,116,119,134,138,139,145,148,154,155,161,164,178,181,185,186,196,199,204]
LEV={'c':(3,[0,1]),'w':(275,D275)}
def levels_of(pat):
    """pat: string low->high; top symbol is used as integer set T (unpadded)."""
    return [LEV[ch] for ch in pat]
def stats(pat):
    """count n, max m (E = 1 + sum d_i B_i)."""
    n=1; m=1; B=1
    for P,D in levels_of(pat):
        n*=len(D); m+=max(D)*B; B*=P
    return n,m
def piece_table(pat, K=256):
    """Split E into pieces: enumerate the top levels (<=K combos), aggregate bottom levels.
    Returns arrays offs (top value incl. +1), cnt, mean, var of bottom part."""
    L=levels_of(pat); Bs=[1]
    for P,D in L: Bs.append(Bs[-1]*P)
    # choose split index s: bottom = levels[:s], top = levels[s:]
    s=len(L); tops=1
    while s>0 and tops*len(L[s-1][1])<=K:
        s-=1; tops*=len(L[s][1])
    c=1; mu=0.0; var=0.0
    for i in range(s):
        D=np.array(L[i][1],float)*Bs[i]
        c*=len(D); mu+=D.mean(); var+=D.var()
    offs=np.array([1.0])
    for i in range(s,len(L)):
        D=np.array(L[i][1],float)*Bs[i]
        offs=(offs[:,None]+D[None,:]).ravel()
    return offs, c, mu, var
_cache={}
def contrib(pat, X):
    if pat not in _cache: _cache[pat]=piece_table(pat)
    offs,c,mu,var=_cache[pat]
    y=X+offs+mu
    return float(np.sum(c/y*(1+var/y**2)))
def all_patterns(maxlen=40):
    pats=set()
    for a in range(0,8):
        for b in range(0,36):
            for d in range(0,4):
                for p in ('w'*a+'c'*b+'w'*d, 'c'*b+'w'*a+'c'*d, 'w'*a+'c'*b+'w'*d+'c'):
                    if 0<len(p)<=maxlen: pats.add(p)
    return sorted(pats)
