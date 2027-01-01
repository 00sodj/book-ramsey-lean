"""Build the 290- and 1160-vertex book colourings from six small ternary strings."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import argparse

X=(
    '0-+-++-+---0+--+0--0+-++-+0-0+0++0+0',
    '00++00++000-0000-00+00--00+0-+0--0+-',
    '+00-0++00+0+00--0--0-0+00000-000000+',
)
Y=(
    '+0000000000-0000-00-000000-0+0-00-0+',
    '-+00++00+-+0++++0++0--00--0+00+00+00',
    '0--0+00-+0-0+-00+00-0+0+++--0++-+--0',
)

B=('----','-+-+','--++','-++-')
C=('-+--','-+++','--+-','+++-')
P=('+000','000-','00-0','0-00')
Q=('0-0-','-0-0','0-0+','-0+0')
R=('0-0+','-0+0','0+0+','+0+0')
D=('+000','000+','00-0','0+00')
E=('00+0','0+00','+000','000-')
F=('00+0','0-00','+000','000+')

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def decode(table):
    return [[{'0':0,'+':1,'-':-1}[s] for s in row] for row in table]

def diff(x,y):
    # y-x in C2 x C2 x C9. The first two coordinates use XOR.
    return 9*((x//9)^(y//9))+(y-x)%9

def part(data,p,f,q):
    a,b,c=decode(data)
    p,f,q=map(decode,(p,f,q))
    require(len(a)==len(b)==len(c)==36,'input length')
    for t in range(36):
        require(a[t]==a[diff(t,0)] and b[t]==b[diff(t,0)],'symmetry of functions')
    def entry(i,j):
        h,x=divmod(i,36)
        k,y=divmod(j,36)
        d=diff(x,y)
        return p[h][k]*a[d]+f[h][k]*b[d]+q[h][k]*c[d if h%2==0 else diff(y,x)]
    return [[entry(i,j) for j in range(144)] for i in range(144)]

def core():
    u=part(X,P,F,Q)
    v=part(Y,D,E,R)
    b,c=map(decode,(B,C))
    def entry(i,j):
        if i<4:
            return b[i][j] if j<4 else c[i][(j-4)//36%4]
        if j<4:
            return entry(j,i)
        s,x=divmod(i-4,144)
        t,y=divmod(j-4,144)
        return u[x][y]+(v[x][y] if s==t else -v[x][y])
    vertices=range(292)
    z=[[entry(i,j) for j in vertices] for i in vertices]
    require(all(x in (-1,1) for row in z for x in row),'Hadamard entries')
    masks=[sum((x<0)<<j for j,x in enumerate(row)) for row in z]
    for i in vertices:
        for j in range(i):
            require(z[i][j]==z[j][i] and (masks[i]^masks[j]).bit_count()==146,'Hadamard check')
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
    parser.add_argument('--matrix',type=Path,help='export 290-vertex ASCII adjacency matrix')
    parser.add_argument('--graph6',type=Path,help='export 290-vertex graph6')
    parser.add_argument('--lift',type=Path,help='export 1160-vertex graph6')
    cfg=parser.parse_args()
    small,large=graphs(core())
    hist=audit(small,72,73)
    audit(large,289,291)
    if cfg.matrix:
        cfg.matrix.write_bytes(matrix(small))
    if cfg.graph6:
        cfg.graph6.write_bytes(graph6(small))
    if cfg.lift:
        cfg.lift.write_bytes(graph6(large))
