"""Check the three signs and every cancellation pair in the Lean certificate."""
from collections import defaultdict
from pathlib import Path
import re
if not __debug__:
    raise SystemExit("Run without -O, as assertions perform the checks.")
here = Path(__file__).resolve().parent
A = [[int(y) for y in line.split()] for line in (here/'g27.dat').read_text().splitlines()]
v = range(27)
assert len(A)==3 and all(len(a)==27 and set(a)=={-1,0,1} and sum(map(abs,a))==9 for a in A)
assert all(sum(abs(a[x]) for a in A)==1 for x in v)
idx = [next(i for i,a in enumerate(A) if a[x]) for x in v]
sg = [A[i][x] for x,i in enumerate(idx)]
def add(x,y,sign=1):
    return sum(k*((x//k+sign*(y//k))%3) for k in (1,3,9))
for a in A:
    for t in v:
        assert sum(a[x]*a[add(x,t)] for x in v)==9*(t==0)
    print(''.join('.+-'[x] for x in a))
pairs = defaultdict(lambda:[[],[]])
for x in v:
    for y in v:
        if x!=y and idx[x]==idx[y]:
            pairs[idx[x],add(y,x,-1)][sg[x]!=sg[y]].append((x,y))
M = [0]*729
for pos,neg in pairs.values():
    assert len(pos)==len(neg)
    for (a,b),(c,d) in zip(pos,neg):
        M[27*a+b],M[27*c+d]=c,a
        assert add(b,a,-1)==add(d,c,-1) and sg[a]*sg[b]+sg[c]*sg[d]==0
def pack(row,k):
    return sum(int(x)<<(i*k) for i,x in enumerate(row))
lean = (here.parent/'03_完整工程'/'BookTripleLabels.lean').read_text(encoding='utf-8')
words = [pack(idx,2),pack([x<0 for x in sg],1),pack(M,5)]
for name,w in zip(['channel','sg','mate'],words):
    row, = [s for s in lean.splitlines() if s.startswith('def '+name+' ')]
    assert int(re.search(r'0x[0-9a-fA-F]+',row)[0],16)==w
print('3 x 27 translations, 108 paired cancellations, and all 3 Lean words verified.')
