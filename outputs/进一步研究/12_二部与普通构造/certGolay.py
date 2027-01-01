"""Compare the input with Lean, then build and check three example matrices.
Usage: python certGolay.py  (Python 3.10+, no packages)
Construction and source pairs: https://github.com/vatskishan03/Hadamard/blob/main/symmetric/PERIODIC_GOLAY.md
"""
"""Independent integer arithmetic for the symmetric construction from a Golay pair.
Pairs sourced from K. Kumar, https://github.com/vatskishan03/Hadamard
files symmetric/{404,596,1556}/certificate.json. A one bit records a minus sign.
"""
from pathlib import Path
from collections import Counter
import sys, re
D=Path(__file__).resolve().parent
seeds={
  101: ('2x5^2',0x97e710b40c54,0x28f285f470426),
  149: ('74',0x1c0d56efd06f0c113d2,0x122b8f2c12842731356),
  389: ('194',0xc1c1eee4227f254f28e8ab388b73349689791ae5ce3419a8,0x7fefa1471a87b040a2289a13646826167ed4d25e9468073a),
}
def pair(q):
    group,a,b=seeds[q]
    n=(q-1)//2
    def diff(i,j):
        if group=='2x5^2':return ((i//25-j//25)%2)*25+((i//5-j//5)%5)*5+(i-j)%5
        return (i-j)%n
    def dev(k):return [[1-2*((k>>diff(i,j))&1) for j in range(n)]for i in range(n)]
    A,B=dev(a),dev(b)
    K=[A[j]+B[j] for j in range(n)]+[[-B[k][j] for k in range(n)]+[A[k][j]for k in range(n)]for j in range(n)]
    half=n//2
    g=list(range(half))+list(range(n,n+half))+list(range(half,n))+list(range(n+half,2*n))
    return [[K[i][j]for j in g]for i in g]
def chi(x,q):
    if x%q==0:return 0
    return 1 if pow(x,(q-1)//2,q)==1 else -1
def matrices(q):
    n=(q-1)//2
    K=pair(q)
    # First two points are infinity and zero. In the core, the two halves
    # correspond to 1 to n followed by their negatives.
    a=list(range(1,n+1))+list(range(q-1,n,-1))
    b=[0]+a
    C=[[0]+[1]*q]+[[1]+[chi(x+y,q)for y in b] for x in b]
    # Use the least non-square. Reorder by the pairs with zero entries.
    v=next(j for j in range(2,q) if chi(j,q)==-1)
    order=[i for i in range(1,q) if i<v*pow(i,-1,q)%q]
    d=[0]+order+[v*pow(i,-1,q)%q for i in order]
    V=[[1]+[chi(y,q)for y in d]]+[[chi(x,q)]+[chi(x*y-v,q)for y in d]for x in d]
    return K,C,V
def word(v):
    return sum(int(x<0)<<i for i,x in enumerate(v))
def full(q,verbose=True):
    K,C,V=matrices(q);m=q-1;n=m//2
    for i in range(m):
        assert K[(i+n)%m]==K[i][n:]+K[i][:n]
        assert C[2+i][2+(i+n)%m]==0 and V[2+i][2+(i+n)%m]==0
    # Entries are written only once and then compared with their transpose.
    t=[[1]*m,[-1]*m]
    F=[[C[2+i][2+j] or t[h][i]*t[g][j] for g in range(2) for j in range(m)]for h in range(2) for i in range(m)]
    B=[C[i+2][:2]+[t[h][i]*a for a in K[i]] for h in range(2) for i in range(m)]
    P=[[0 if x else (1 if i<2 else -1) for x in row] for i,row in enumerate(V)]
    H=[f+b+b for f,b in zip(F,B)]
    H+=[[z[i] for z in B]+[P[i][j]+a*b*V[i][j] for b in (1,-1) for j in range(q+1)]for a in (1,-1)for i in range(q+1)]
    assert len(H)==4*q and all(len(u)==4*q for u in H)
    assert all(-1<=x<=1 and x!=0 and x==H[j][i]for i,u in enumerate(H)for j,x in enumerate(u))
    R=[word(z) for z in H];diag=word([r[i]for i,r in enumerate(H)])
    count=Counter()
    for j,u in enumerate(R):
        for i in range(j):
            f=u^R[i]
            assert f.bit_count()==2*q
            e=((f^diag)&~((1<<i)|(1<<j))).bit_count()
            count[min(e,4*q-2-e)]+=1
    if verbose:print(q,'symmetric',4*q,'pairs',sum(count.values()),'min mark failures',min(count),count[min(count)])
    return H
def check(q,source):
    p=source.split(f'namespace Book.Paired.Case{q}\n')[1].split(f'end Book.Paired.Case{q}')[0]
    data=list(map(lambda s:int(s,16),re.findall('0x[0-9a-f]+',p)))
    _,a,b=seeds[q]
    n=(q-1)//2
    def repeat(x):
        return sum(((x>>(i%n))&1)<<(16*i) for i in range(2*n))
    assert data==([a,b] if q==101 else [repeat(a),repeat(b)])
    # The Lean existence theorem leaves the choice of field and labels open.
    # Here we use the prime field and the concrete labels in matrices().
    full(q)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    file=Path(sys.argv[1]) if len(sys.argv)>1 else D.parent/'03_完整工程'/'BookPairedOrders.lean'
    text=file.read_text(encoding='utf-8')
    for q in seeds:check(q,text)
