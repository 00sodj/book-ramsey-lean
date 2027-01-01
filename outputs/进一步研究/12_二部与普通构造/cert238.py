"""Verify both orientations and both colours directly using Python integers."""
from collections import Counter
from math import isqrt
if not __debug__:
    raise SystemExit('Run without -O. The checks rely on assert.')
p=947
assert all(p%j for j in range(2,isqrt(p)+1))
squares={i*i%p for i in range(1,p)}
g=sorted(squares)
assert len(g)==473
def chi(x):
    y=x%p
    return 0 if y==0 else 1 if y in squares else -1
def pack(values):
    return sum((x>0)<<i for i,x in enumerate(values))
b=len(g)+1
C=[0]
D=[(1<<b)-1]
for a in g:
    u=[a*x%p for x in g]
    c=[chi(1-t)+int(t==1) for t in u]
    d=[chi(1+t) for t in u]
    assert set(c)==set(d)=={-1,1} and sum(c)==1 and sum(d)==-1
    C.append(pack([-1]+c))
    D.append(pack([1]+d))
rows=[c|(d<<b) for c,d in zip(C,D)]+[d|(c<<b) for c,d in zip(C,D)]
N=2*b
mask=(1<<N)-1
columns=[sum(((r>>i)&1)<<j for j,r in enumerate(rows)) for i in range(N)]
assert rows==columns and N==948
assert all(r.bit_count()==N//2 for r in rows)
freq=Counter()
for i,x in enumerate(rows):
    for y in rows[:i]:
        s=N-2*(x^y).bit_count()
        freq[s]+=1
        assert (x&y).bit_count()==((x|y)^mask).bit_count()==(N+s)//4<=237
assert freq=={0:336776,-4:112101,-948:1}
print('948 x 948 symmetric matrix. Both colours, all',sum(freq.values()),'pairs per side, maximum 237.',freq)
