import sys
D=(0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47)
H=3025; M=H*H
pairs=[55*i+j for i in D for j in D]
pairset=set(pairs)
L=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','single_edits','edits_G.txt')).read().split('\n')
F=[int(x) for x in L[2].split()]; R=[int(x) for x in L[3].split()]
def inK(x,n):
    for _ in range(n):
        if x%55 not in D: return False
        x//=55
    return x==0
a=sorted(x-1 for x in F if x-1 < M//3)
b=sorted(x-1 for x in R if x-1 < M)
assert all(inK(x,4) for x in b)
assert not any(inK(x,96) for x in a)
def pack(f,l):
    v=0
    for i in l: v|=1<<f(i)
    return v
def span4(s,bv): return bv|(bv<<s)|(bv<<(2*s))|(bv<<(3*s))
def spanPos(l,s): return span4(s*H,pack(lambda i:s*i,l))
m1=lambda i:6*(H+i); m2=lambda i:3*(2*H+i); m3=lambda i:2*(3*H+i); mn=lambda i:6*(2*H-i)
UP6=spanPos(pairs,6); UP3=spanPos(pairs,3); UP2=spanPos(pairs,2)
MASK=(1<<(6*H))-1
def run(a,b):
    cols={}
    for x in a: cols.setdefault(x%H,([],[]))[0].append(x//H)
    for x in b: cols.setdefault(x%H,([],[]))[1].append(x//H)
    colcache={}
    def col(f,fn,r):
        key=(fn,r)
        if key in colcache: return colcache[key]
        ins,rem=cols.get(r,([],[]))
        v=pack(f,ins)
        if r in pairset: v|=pack(f,pairs)^pack(f,rem)
        colcache[key]=v; return v
    lows=pairset|{x%H for x in a}
    def cands(u,mode):
        lo=lows if mode<2 else pairset
        return [r for r in range(H) if (u+r)%H in lo and (u+2*r)%H in lo and (u+(-1 if mode==1 else 3)*r)%H in lo]
    def high(x,r,inside):
        v=(col(m1,1,(x+r)%H)>>(6*((x+r)//H))) & (col(m2,2,(x+2*r)%H)>>(3*((x+2*r)//H)))
        if inside: v&=col(mn,4,(x+M-r)%H)>>(6*(2*H-(x+M-r)//H))
        else: v&=col(m3,3,(x+3*r)%H)>>(2*((x+3*r)//H))
        return v
    def clean(x,r,inside):
        v=high(x,r,inside); return v==0 or (r==0 and v==1<<(6*H))
    def upper(x,r):
        return ((UP6>>(6*((x+r)//H)))&(UP3>>(3*((x+2*r)//H)))&(UP2>>(2*((x+3*r)//H))))&MASK
    bad=[]; maxz=0
    cc={}
    for x in a:
        u=x%H
        ok = x < M//3 and ((x%H) not in pairset or (x//H) not in pairset)
        why='boundary'
        if ok:
            for mode in range(3):
                if (u,mode) not in cc: cc[(u,mode)]=cands(u,mode)
                cs=cc[(u,mode)]; maxz=max(maxz,len(cs))
                if len(cs)>160: ok=False; why='fuel'; break
                for r in cs:
                    good = clean(x,r,mode==1) if mode<2 else upper(x,r)==0
                    if not good: ok=False; why='mode%d'%mode; break
                if not ok: break
        if not ok: bad.append((x,why))
    return bad,maxz
while True:
    bad,maxz=run(a,b)
    print(len(a),len(b),'bad',len(bad),'maxz',maxz, bad[:8], flush=True)
    if not bad: break
    s={x for x,_ in bad}; a=[x for x in a if x not in s]
S=10**20
fw=lambda x:S//(x+1)
fg=lambda x:0 if x<55 else S*55//(34*(x+1))+S*38555//(102136*(x+1)**2)+S*2370755365//(8495366072*(x+1)**3)
parts=[sum(map(fw,pairs)),sum(fg(x*55+i) for x in pairs for i in D),sum(fg(x)+3 for x in pairs),sum(map(fw,a)),sum(fw(x)+1 for x in b)]
bound=parts[0]+parts[1]-parts[2]+parts[3]-parts[4]
print('bound scaled',bound, bound/S, 'boundary corr', 3*21**97/55**96)
open('greedyA.txt','w').write(' '.join(str(x+1) for x in a)+'\n')
open('greedyB.txt','w').write(' '.join(str(x+1) for x in b)+'\n')
