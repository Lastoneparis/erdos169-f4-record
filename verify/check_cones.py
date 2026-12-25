#!/usr/bin/env python3
# Independent check of the cone-surgery set B = (K ∪ E(X)) \ E(U); the final set is B+1.
# usage: python check_cones.py X.txt U.txt   (numpy only)
import sys, math, time, numpy as np
b=55; S=[0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47]; Ss=set(S); R={7,29,40,51}
X=sorted(set(map(int,open(sys.argv[1]).read().split()))); U=sorted(set(map(int,open(sys.argv[2]).read().split())))
# (A) S has no 4-AP mod 55 with nonzero difference; (B) every 4-AP mod 55 inside S∪R meeting R has an R-term at index 1 or 2
A=all(not all((x+i*d)%b in Ss for i in range(4)) for x in range(b) for d in range(1,b))
SR=Ss|R; Bok=all(not(all(t in SR for t in T) and any(t in R for t in T)) or (T[1] in R or T[2] in R)
       for x in range(b) for d in range(b) for T in [[(x+i*d)%b for i in range(4)]])
def inK(u):
    while u:
        if u%b not in Ss: return False
        u//=b
    return True
C1=all(x%b in R for x in X); C2=all(u>0 and inK(u) for u in U)
C3=all(not any((u//b**j) in set(U) for j in range(1,8) if u//b**j) for u in U)
print('(A)',A,' (B)',Bok,' (C) tips end in R:',C1,' deletions in K:',C2,' prefix-free:',C3)
# (D) no 4-AP in B with a tip x at index 1 or 2 (all terms <= 3x)
N=3*X[-1]; t0=time.time()
Sdig=np.zeros(b,bool); Sdig[S]=True
y=np.arange(N+1,dtype=np.int64); low=np.ones(N+1,bool); inX=np.zeros(N+1,bool); inU=np.zeros(N+1,bool)
Xa=np.array(X); Ua=np.array(U); p=y
while p.any():
    nz=p>0
    inX|=low & nz & (Xa[np.minimum(np.searchsorted(Xa,p),len(Xa)-1)]==p)
    inU|=low & nz & (Ua[np.minimum(np.searchsorted(Ua,p),len(Ua)-1)]==p)
    low&=Sdig[p%b]; p=p//b
L=(low|inX)&~inU
del y,p
bad=0
for x in X:
    bad+=int((L[x-1::-1][:x] & L[x+1:2*x+1] & L[x+2:3*x+1:2]).sum())
    h=x//2
    if h: bad+=int((L[x-2::-2][:h] & L[x-1::-1][:h] & L[x+1:x+h+1]).sum())
print(f'(D) box [0,{N}]: |B∩box| = {int(L.sum())}, progressions found = {bad}  [{time.time()-t0:.0f}s]')
# theory-free sanity check: all 4-APs in B ∩ [0,M]
M=400000; els=np.flatnonzero(L[:M+1]); cnt=0
for a in els:
    d=els[els>a]-a; d=d[a+3*d<=M]; cnt+=int((L[a+2*d]&L[a+3*d]).sum())
print(f'sanity: all 4-APs in B∩[0,{M}] ({len(els)} elements) = {cnt}')
# sum: C(z) = 1/(z+1) + Σ_s C(55z+s), expanded until z >= T, then 55/(34(z+1)) <= C(z) <= 1/(z+1) + 21/(34z)
T=10**8
def Cb(zs):
    lo=[];hi=[]; z=np.array(zs,dtype=np.int64)
    while len(z):
        big=z>=T; zb=z[big].astype(float)
        lo.append((55/34)/(zb+1)); hi.append(1/(zb+1)+(21/34)/zb)
        zs_=z[~big]; lo.append(1/(zs_+1.0)); hi.append(1/(zs_+1.0))
        z=(zs_[:,None]*b+np.array(S)[None,:]).ravel()
    return math.fsum(np.concatenate(lo)), math.fsum(np.concatenate(hi))
HKl,HKh=Cb([s for s in S if s]); HKl+=1; HKh+=1
gXl,gXh=Cb(X); gUl,gUh=Cb(U)
print(f'H(K+1) ∈ [{HKl:.13f}, {HKh:.13f}]   (Walker 4.4397533692545)')
print(f'added cones ∈ [{gXl:.13f},{gXh:.13f}], deleted cones ∈ [{gUl:.13f},{gUh:.13f}]')
print(f'H(B+1) ∈ [{HKl+gXl-gUh:.12f}, {HKh+gXh-gUl:.12f}]   previous record 4.441121944348')
