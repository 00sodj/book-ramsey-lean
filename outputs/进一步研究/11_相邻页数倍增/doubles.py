"""Reconstruct the doubled colourings and test every pair of vertices.

Run with Python 3.10+ in the unpacked project. No third-party packages.
The .txt and graph6 files use 1 for RED, 0 on the diagonal.
Each bitset uses bit j (LSB first) for the edge to vertex j.
"""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import importlib.util
import sys

HERE = Path(__file__).resolve().parent
SIZES = (39, 47, 65, 67, 73, 81, 89, 151, 163)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def chi(x, p):
    z = pow(x, (p-1)//2, p)
    return -1 if z == p-1 else z


def split37():
    # The projective point at infinity is represented by 37.
    def w(x, y):
        if 37 in (x, y):
            return int(x != y)
        return chi(x-y, 37)
    def flip(x):
        if x in (0, 37):
            return 37-x
        return (2*pow(x, -1, 37)) % 37
    def sign(x):
        return 1 if x == 37 else -1 if x == 0 else chi(x, 37)
    require(chi(2, 37) == -1, 'invalid Paley frame')
    indices = [x for x in range(38) if sign(x)*w(x, flip(x)) == -1]
    require(len(indices) == 19, 'invalid Paley frame')
    m = [[w(x, y) for y in indices] for x in indices]
    n = [[sign(y)*w(x, flip(y)) for y in indices] for x in indices]
    return m, n


def marked156():
    m, n = split37()
    B = [[-1,-1,-1,-1],[-1,1,-1,1],[-1,-1,1,1],[-1,1,1,-1]]
    C = [[-1,1,-1,-1],[-1,1,1,1],[-1,-1,1,-1],[1,1,1,-1]]
    P = [[1,0,0,0],[0,0,0,-1],[0,0,-1,0],[0,-1,0,0]]
    Q = [[0,-1,0,-1],[1,0,1,0],[0,-1,0,1],[1,0,-1,0]]
    R = [[0,-1,0,1],[-1,0,1,0],[0,1,0,1],[1,0,1,0]]
    D = [[1,0,0,0],[0,0,0,1],[0,0,-1,0],[0,1,0,0]]
    E = [[0,0,1,0],[0,1,0,0],[1,0,0,0],[0,0,0,-1]]

    def row_data(i):
        k, a = divmod(i-4, 2)
        x, r = divmod(k, 4)
        return x, r, a

    def entry(i, j):
        if i < 4:
            return B[i][j] if j < 4 else C[i][row_data(j)[1]]
        if j < 4:
            return C[j][row_data(i)[1]]
        x, r, a = row_data(i)
        y, t, b = row_data(j)
        u = (x == y)*P[r][t] + chi(x-y, 19)*Q[r][t]
        v = (x == y)*R[r][t] + m[x][y]*D[r][t] + n[x][y]*E[r][t]
        return u + (v if a == b else -v)

    h = [[entry(i, j) for j in range(156)] for i in range(156)]
    require(all(a in (-1, 1) for r in h for a in r), 'invalid Paley frame')
    for i, r in enumerate(h):
        require(i in (0, 2) or r[i] == r[0]*r[2], 'invalid Paley frame')
        for j in range(i):
            require(r[j] == h[j][i], 'invalid Paley frame')
            require(sum(x*y for x, y in zip(r, h[j])) == 0, 'invalid Paley frame')
    return h


def tile154():
    h = marked156()
    keep = [i for i in range(156) if i not in (0, 2)]
    a = [[h[i][0]*h[i][j]*h[j][0] for j in keep] for i in keep]
    require(all(sum(r) == 1+r[i] for i, r in enumerate(a)), 'invalid Paley frame')
    return a


CYCLIC = {
    47: (
        (0x64261, 0xbd00),
        (0x4c320, 0x23c40),
        (0xa821, 0x64a),
        (0x59009a, 0x200004),
        (0x210084, 0x58001b),
        (0x430094, 0x3c5100),
    ),
    67: (
        (0x22830511, 0x1685a00),
        (0x23800710, 0x6b5800),
        (0x2885089, 0x4038126),
        (0x104102082, 0xd804806c),
        (0xc810204c, 0x1140480a3),
        (0x29442e50, 0x1d0300000),
    ),
}


def cyclic(k):
    m = (k-1)//2
    codes = CYCLIC[k]
    series = ["".join("+" if p>>i&1 else "-" if q>>i&1 else "0" for i in range(m))
              for p,q in codes]
    X, Y = series[:3], series[3:]
    B=('----','-+-+','--++','-++-')
    C=('-+--','-+++','--+-','+++-')
    P=('+000','000-','00-0','0-00')
    Q=('0-0-','-0-0','0-0+','-0+0')
    R=('0-0+','-0+0','0+0+','+0+0')
    D=('+000','000+','00-0','0+00')
    E=('00+0','0+00','+000','000-')
    F=('00+0','0-00','+000','000+')

    def decode(table):
        return [[{'0':0,'+':1,'-':-1}[s] for s in row] for row in table]

    def diff(x,y):
        return (y-x) % m

    def part(data,p,f,q):
        a,b,c=decode(data)
        p,f,q=map(decode,(p,f,q))
        require(len(a)==len(b)==len(c)==m,'input length')
        for t in range(m):
            require(a[t]==a[diff(t,0)] and b[t]==b[diff(t,0)],'symmetry of functions')
        def entry(i,j):
            h,x=divmod(i,m)
            k,y=divmod(j,m)
            d=diff(x,y)
            return p[h][k]*a[d]+f[h][k]*b[d]+q[h][k]*c[d if h%2==0 else diff(y,x)]
        return [[entry(i,j) for j in range((4*m))] for i in range((4*m))]

    u=part(X,P,F,Q)
    v=part(Y,D,E,R)
    b,c=map(decode,(B,C))
    def entry(i,j):
        if i<4:
            return b[i][j] if j<4 else c[i][(j-4)//m%4]
        if j<4:
            return entry(j,i)
        s,x=divmod(i-4,(4*m))
        t,y=divmod(j-4,(4*m))
        return u[x][y]+(v[x][y] if s==t else -v[x][y])
    vertices=range((8*m+4))
    z=[[entry(i,j) for j in vertices] for i in vertices]
    require(all(x in (-1,1) for row in z for x in row),'Hadamard entries')
    masks=[sum((x<0)<<j for j,x in enumerate(row)) for row in z]
    for i in vertices:
        for j in range(i):
            require(z[i][j]==z[j][i] and (masks[i]^masks[j]).bit_count()==(4*m+2),'Hadamard check')
    p,q=0,2
    keep=[i for i in vertices if i not in (p,q)]
    require(z[p][p]==z[p][q]==-1,'marked corner')
    require(all(z[i][i]==z[i][p]*z[i][q] for i in keep),'marked columns')
    return [[z[i][p]*z[i][j]*z[j][p] for j in keep] for i in keep]

def source(k):
    if k in CYCLIC:
        return cyclic(k)
    if k == 39:
        return tile154()
    require(k in SIZES, 'unsupported parameter')
    [path] = HERE.parent.glob(f'*_相邻页数{k}/verify{k}.py')
    spec = importlib.util.spec_from_file_location(f'input{k}', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if k != 81:
        return module.core()
    keep = [i for i in range(324) if i not in (243, 162)]
    signs = [module.entry(i, 243) for i in keep]
    return [[signs[x] * module.entry(i, j) * signs[y] for y, j in enumerate(keep)]
            for x, i in enumerate(keep)]


def double(a, k):
    m = 4*k-2
    require(len(a) == m, 'input size')
    d = [row[i] for i, row in enumerate(a)]
    masks = []
    for i, row in enumerate(a):
        require(len(row) == m and set(row) <= {-1, 1}, 'input signs')
        require(sum(row) == 1+d[i], 'input row sum')
        mask = sum((x < 0) << j for j, x in enumerate(row))
        for j, prev in enumerate(masks):
            require(a[j][i] == row[j], 'input symmetry')
            require(m-2*(mask ^ prev).bit_count() == -1-d[i]*d[j], 'input correlation')
        masks.append(mask)
    mask = (1 << m)-1
    u = sum((x < 0) << j for j, x in enumerate(d))
    rows = [(u << 2) | (u << (m+2)), mask << (m+2)] + [0]*(2*m)
    for i, r in enumerate(masks):
        bit = int(d[i] < 0)
        t = r ^ u ^ (mask if bit else 0)
        first = bit | (t << 2) | ((mask ^ t) << (m+2))
        second = bit | 2 | ((mask ^ t) << 2) | ((mask ^ t) << (m+2))
        rows[2+i] = first & ~(1 << (2+i))
        rows[2+m+i] = second & ~(1 << (2+m+i))
    require(all(x.bit_count() == 4*k-2 for x in rows), 'red degree')
    return rows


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

def main():
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate all .txt and .g6 files')
    parser.add_argument('--n', type=int, choices=[2*k for k in SIZES], help='check a single value')
    opts = parser.parse_args()
    for k in SIZES:
        n = 2*k
        if opts.n and n != opts.n:
            continue
        print(f'R(B_{n-1}, B_{n}) = {4*n-1}   lower witness from k = {k}')
        rows = double(source(k), k)
        freq = audit(rows, n-1, n)
        if n == 78:
            require(freq == [{75:5852, 76:18018}, {76:6083, 77:17942}], '310 histogram')
        for ext, data in [('txt',matrix(rows)), ('g6',graph6(rows))]:
            path = HERE / f'Red{len(rows)}.{ext}'
            if opts.write:
                path.write_bytes(data)
            require(path.read_bytes() == data, f'file differs from construction: {path.name}')
    print('All selected edge counts and exported files agree.')


if __name__ == '__main__':
    main()
