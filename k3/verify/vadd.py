# Independent checker (numpy, no shared code): F' = (F \ R) u S. For every s in S, verify that no 3-AP
# of F' cap [1, LIM] contains s (s as smallest, middle or largest term). LIM must be >= N_{k+1} where
# max(S) <= N_k (block-gluing reduction; see PROOF.md).
import sys, json, numpy as np, hashlib
F=np.loadtxt(sys.argv[1],dtype=np.int64); d=json.load(open(sys.argv[2])); LIM=int(sys.argv[3])
S=np.array(sorted(d["add"]),dtype=np.int64); R=np.array(sorted(d["remove"]),dtype=np.int64)
assert len(np.intersect1d(S,F))==0 and len(np.setdiff1d(R,F))==0
G=np.setdiff1d(F,R); G=np.union1d(G,S); G=G[G<=LIM]
def member(v):
    i=np.searchsorted(G,v); i=np.minimum(i,len(G)-1); return G[i]==v
bad=0
for s in S:
    o=G[G!=s]
    # s middle: x, s, 2s-x  (x<s)
    x=o[o<s]; bad+=int(member(2*s-x).sum())
    # s smallest: s, y, 2y-s (y>s, 2y-s<=LIM)
    y=o[(o>s)&(2*o-s<=LIM)]; bad+=int(member(2*y-s).sum())
    # s largest: x, (x+s)/2, s
    x2=x[(x+s)%2==0]; bad+=int(member((x2+s)//2).sum())
print("elements",len(G),"adds",len(S),"removes",len(R),"APs found",bad)
sys.exit(1 if bad else 0)
