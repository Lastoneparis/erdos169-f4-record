# Rebuild F2 = (toomasb Ffull \ removed) ∪ added and check its SHA-256.
# usage: python3 rebuild_F2.py path/to/toomasb/claude/e169/Ffull.txt
import sys, json, hashlib
T=set(int(x) for x in open(sys.argv[1]).read().split())
e=json.load(open(__file__.rsplit('/',2)[0]+'/data/edits_final.json'))
A=set(e['add']); R=set(e['remove'])
assert not (A & T) and R <= T
F=sorted((T - R) | A)
txt=''.join('%d\n'%x for x in F).encode()
print(len(F), 'elements, max', F[-1])
print('SHA-256', hashlib.sha256(txt).hexdigest())
open('F2.txt','wb').write(txt)
