#!/usr/bin/env python3
# Part 2: every pair of F elements at every pair of positions fixes the AP; check the other two terms in E (bitmap from part 1).
import numpy as np, sys, time
from multiprocessing import Pool
bits=np.load('bits.npy',mmap_mode='r'); F=np.load('F.npy'); LIM=len(bits)*8-1
def inE(t):
    ok=(t>=1)&(t<=LIM); r=np.zeros(len(t),bool); tt=t[ok]
    r[ok]=(bits[tt>>3]>>(tt&7))&1==1; return r
def work(k0):
    bitsl=np.asarray(bits); cnt=0
    for p in range(k0,len(F),4):
        x=F[p]; y=F[p+1:]
        for i in range(4):
            for j in range(i+1,4):
                diff=y-x; m=diff%(j-i)==0; d=diff[m]//(j-i)
                ok=np.ones(len(d),bool)
                for k in range(4):
                    if k in (i,j): continue
                    t=x+(k-i)*d; ok&=inE(t)
                    if not ok.any(): break
                cnt+=int(ok.sum())
    return cnt
if __name__=='__main__':
    t0=time.time()
    with Pool(4) as P: r=P.map(work,range(4))
    print(f'two-or-more F-terms case: progressions found = {sum(r)}  [{time.time()-t0:.0f}s]')
