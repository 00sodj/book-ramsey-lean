"""A self-contained check of the 602- and 2408-vertex book colourings.

Python 3.10+, no third-party dependencies. The 16 words are the low
bits of the 16 byte-spaced words in GoodBlocks.words76. The five small
matrices following B,C are as in Book.Kiyasu. The orientation of the
two halves in the field construction is fixed explicitly here.
"""
import argparse
from pathlib import Path
from hashlib import sha256
from collections import Counter

SEED = (328692, 235164, 383418, 311346,
        289123, 328692, 212941, 383418,
        140869, 311346, 328692, 289123,
        212941, 140869, 235164, 328692)
B = ((-1,-1,-1,-1),(-1,1,-1,1),(-1,-1,1,1),(-1,1,1,-1))
C = ((-1,1,-1,-1),(-1,1,1,1),(-1,-1,1,-1),(1,1,1,-1))
P = ((1,0,0,0),(0,0,0,-1),(0,0,-1,0),(0,-1,0,0))
Q = ((0,-1,0,-1),(1,0,1,0),(0,-1,0,1),(1,0,-1,0))
R = ((0,-1,0,1),(-1,0,1,0),(0,1,0,1),(1,0,1,0))
D = ((1,0,0,0),(0,0,0,1),(0,0,-1,0),(0,1,0,0))
E = ((0,0,1,0),(0,1,0,0),(1,0,0,0),(0,0,0,-1))

def require(condition, message):
    if not condition:
        raise ValueError(message)

def skew():
    def s(i,j):
        r,a=divmod(i,19)
        t,b=divmod(j,19)
        k=(b-a if r==t else b+a)%19
        return 0 if i==j else 1-2*(SEED[4*r+t]>>k&1)
    w=[[s(i,j) for j in range(76)] for i in range(76)]
    for i in range(76):
        for j in range(i):
            require(w[i][j]==-w[j][i], 'skew signs')
            require(sum(x*y for x,y in zip(w[i],w[j]))==0,'skew products')
    return [[w[i][j]*w[i][0]*w[j][0] for j in range(1,76)] for i in range(1,76)]

def paley():
    q=149
    chi=[-1]*q
    chi[0]=0
    for x in range(1,q):
        chi[x*x%q]=1
    v=chi.index(-1)
    def z(i,j):
        if i==j:
            return 0
        return 1 if q in (i,j) else chi[(i-j)%q]
    swap=[q]+[v*pow(i,-1,q)%q for i in range(1,q)]+[0]
    eps=[-1]+chi[1:]+[1]
    keep=[i for i in range(q+1) if eps[i]*z(i,swap[i])==-1]
    require(len(keep)==75,'wrong split')
    m=[[z(i,j) for j in keep] for i in keep]
    n=[[eps[j]*z(i,swap[j]) for j in keep] for i in keep]
    for i in range(75):
        for j in range(75):
            require(n[i][j]==n[j][i] and m[i][j]==m[j][i], 'symmetry')
            require(sum(m[i][k]*m[j][k]+n[i][k]*n[j][k] for k in range(75))==149*(i==j),'split products')
            require(sum(m[i][k]*n[j][k]-n[i][k]*m[j][k] for k in range(75))==0,'commutation')
    return m,n

def core():
    s=skew()
    m,n=paley()
    def h(i,j):
        if i<4:
            return B[i][j] if j<4 else C[i][(j-4)//2%4]
        if j<4:
            return C[j][(i-4)//2%4]
        x,u=divmod(i-4,8)
        y,v=divmod(j-4,8)
        a,b=u//2,v//2
        left=(x==y)*P[a][b]+s[x][y]*Q[a][b]
        right=(x==y)*R[a][b]+m[x][y]*D[a][b]+n[x][y]*E[a][b]
        return left+right if u%2==v%2 else left-right
    vertices=range(604)
    z=[[h(i,j) for j in vertices] for i in vertices]
    require(all(x in (-1,1) for row in z for x in row),'Hadamard entries')
    masks=[sum((x<0)<<j for j,x in enumerate(row)) for row in z]
    for i in vertices:
        for j in range(i):
            require(z[i][j]==z[j][i] and (masks[i]^masks[j]).bit_count()==302,'Hadamard check')
    p,q=0,2
    keep=[i for i in vertices if i not in (p,q)]
    require(z[p][p]==z[p][q]==-1,'marked corner')
    require(all(z[i][i]==z[i][p]*z[i][q] for i in keep),'marked columns')
    return [[z[i][p]*z[i][j]*z[j][p] for j in keep] for i in keep]

def graphs(t):
    small=[sum((i!=j and w<0)<<j for j,w in enumerate(row)) for i,row in enumerate(t)]
    # Each old vertex i becomes 4*i+a, a=0,1,2,3. The edge sign
    # changes precisely when the two low bits differ within a pair.
    large=[]
    for i,row in enumerate(t):
        base=sum(15<<(4*j) for j,w in enumerate(row) if w<0)
        repeat=((1<<(4*len(row)))-1)//15
        for a in range(4):
            z=base^(repeat<<(a^1))
            large.append(z & ~(1<<(4*i+a)))
    return small,large

def matrix(rows):
    n=len(rows)
    return ''.join(format(x,'0%db'%n)[::-1]+'\n' for x in rows).encode('ascii')

def graph6(rows):
    n=len(rows)
    h=bytes([126,63+(n>>12),63+((n>>6)&63),63+(n&63)])
    acc=k=0
    w=bytearray(h)
    for j,x in enumerate(rows):
        for i in range(j):
            acc=2*acc+(x>>i&1)
            k+=1
            if k==6:
                w.append(63+acc)
                acc=k=0
    if k:
        w.append(63+(acc<<(6-k)))
    return bytes(w)+b'\n'

def audit(rows,red,blue):
    n=len(rows)
    mask=(1<<n)-1
    other=[mask^r^(1<<i) for i,r in enumerate(rows)]
    hist=[Counter(),Counter()]
    for i in range(n):
        require((rows[i]>>i&1)==0 and 0<=rows[i]<=mask,'bad row')
        for j in range(i):
            edge=rows[i]>>j&1
            require(edge==rows[j]>>i&1, 'asymmetric colouring')
            group=rows if edge else other
            count=(group[i]&group[j]).bit_count()
            require(count<(red if edge else blue),f'book present on {i},{j}')
            hist[1-edge][count]+=1
    print('Vertices',n,'undirected edges',sum(map(sum,[h.values() for h in hist])))
    for label,group,bins in zip(('Red','Blue'),(rows,other),hist):
        print(label,'degrees',sorted(set(map(int.bit_count,group))),'pages -> edges',dict(sorted(bins.items())))
    print('Adjacency SHA-256',sha256(matrix(rows)).hexdigest())
    return hist

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--matrix',type=Path,help='export 602-vertex ASCII adjacency matrix')
    parser.add_argument('--graph6',type=Path,help='export 602-vertex graph6')
    parser.add_argument('--lift',type=Path,help='export 2408-vertex graph6')
    cfg=parser.parse_args()
    small,large=graphs(core())
    hist=audit(small,150,151)
    require(hist==[{148:22575,149:67725},{149:22575,150:68026}],'602 histogram')
    audit(large,601,603)
    if cfg.matrix:
        cfg.matrix.write_bytes(matrix(small))
    if cfg.graph6:
        cfg.graph6.write_bytes(graph6(small))
    if cfg.lift:
        cfg.lift.write_bytes(graph6(large))

