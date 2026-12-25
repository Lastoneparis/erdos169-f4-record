#!/usr/bin/env python3
# Automaton vs brute force (d < x for index 1..3, d < 1.5e6 for index 0) on random x and on elements of F.
import random, sys
sys.argv=['x','edits_G.txt']
src=open('check_one_F_term.py').read().split("if __name__=='__main__':")[0].replace("assert all(inA(r) for r in Rem)","pass #").replace("assert not any(inA(x) for x in F)","pass #")
exec(src)
random.seed(11); n=bad=ninf=0; badinf=0
xs=[x for x in random.sample(range(2,6000),400) if not inA(x)]+random.sample(F[:3000],60)
for x in xs:
    for i in range(4):
        _,_,ds,inf=aps_one((x,i)); auto=set(ds); dmax = 1500000 if i==0 else x
        brute={d for d in range(1,dmax) if all(inA(x+(k-i)*d) for k in range(4) if k!=i)}
        if i==0: auto={d for d in auto if d<dmax}
        if inf: ninf+=1; badinf+= auto!=brute; continue
        n+=1; bad+= auto!=brute
print(f'finite cases tested {n}, disagreements {bad} | flagged infinite {ninf} (incomplete {badinf})')
