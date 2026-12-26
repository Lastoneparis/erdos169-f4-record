# Own lower bound for sum 1/n over F2 ∪ (26 extension blocks). Tail dropped (still a lower bound).
import json, itertools, sys
Q=10**45
F=[int(x) for x in open(sys.argv[1]).read().split()]
assert len(F)==len(set(F)); N=max(F)
fin=sum(Q//x for x in F)   # each floor <= true, so fin/Q <= true sum
w=[0,5,8,18,19,23,26,40,43,49,50,56,59,65,66,70,85,88,96,101,103,108,116,119,134,138,139,145,148,154,155,161,164,178,181,185,186,196,199,204]
assert len(w)==40
def strict(D,P):
    S=set(D)
    return all(not((x+z-2*y)%P==0 and not(x==y==z)) for x in D for y in D for z in D)
assert strict(w,275) and strict([0,1],3)
def int3free(D):
    S=set(D); return not any(2*y-x in S for x in D for y in D if y>x)
ext=json.load(open(sys.argv[2])); K=int(sys.argv[3]) if len(sys.argv)>3 else 20000
dig={'w':(w,275),'c':([0,1],3)}
total_ext=0; info=[]
for pat in ext:
    L=[dig[ch] for ch in pat]; B=[1]
    for D,P in L[:-1]: B.append(B[-1]*P)
    assert int3free(L[-1][0])
    W=1+sum(max(D)*b for (D,P),b in zip(L,B))
    X=2*N-1+max(0,W-N); assert X>=2*N-1 and W<=X-N+1
    # split: low digits (aggregated) / top digits (enumerated) so that #pieces <= K
    s=len(L); tops=1
    while s>0 and tops*len(L[s-1][0])<=K: s-=1; tops*=len(L[s][0])
    c=1; sl=0
    for (D,P),b in zip(L[:s],B[:s]):   # count and sum of low parts
        sl=sl*len(D)+c*sum(D)*b; c*=len(D)
    part=0
    for combo in itertools.product(*[D for D,P in L[s:]]):
        t=sum(d*b for d,b in zip(combo,B[s:]))
        S=c*(X+1+t)+sl          # sum of the c elements X+1+t+low
        part+=(c*c*Q)//S        # Jensen: sum 1/e >= c^2/S, floored
    total_ext+=part; info.append((pat,X,W,c*tops)); N=X+W
print('finite part  >= %s'%(str(fin)[0]+'.'+str(fin)[1:30]))
print('ext blocks   >= 0.%s'%str(total_ext).rjust(45,'0')[:22])
T=fin+total_ext
print('TOTAL f(3)   >= %s.%s'%(T//Q, str(T%Q).rjust(45,'0')[:20]))
print('first ext block X,W:',info[0][1],info[0][2],' last N:',N)
