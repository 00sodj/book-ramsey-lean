"""Reconstruct the symmetric integer Hadamard matrix H652 and its 651-vertex colouring.

Uses only Python 3.10+ and the standard library. No Lean installation required.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import re

X=(
    '+000-+0+-0-0--++0+00-++0-+-0-0--0000--0-0++0++00000+0+00-000-0-+00++0000-0-++0-+0',
    '0000+-0-+0-0+++-0+00--+0+++0-0--0000+-0+0-+0+-00000+0-00-000-0--00+-0000+0-++0+-0',
    '0++++-++-+--+-0-00+00+00-0++-0-00-00+00-+-0-0-0000000-+-000000-+000+000--0-000+++',
)
Y=(
    '0+++00+00+0-0000-0+-000-000+0-00+-+-00-0+00-00++--+0-0+-0--+0+00++00--+-0-000-00+',
    '----00-00-0+0000-0-+000-000-0+00+++-00-0-00+00++-++0-0-+0+-+0+00++00--++0-000+00-',
    '+0000000000000-0--0-+0-+0-000-0++0--0++000-0-0++--+-+000+-+++-00---0-+-00-0---000',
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

SHAPE=(3, 3, 3, 3)
FLIP=-1
M=81

def difference(x,y):
    # Difference in the product. All factors are periodic in both triples.
    stride=1
    sign=1
    z=0
    for i in reversed(range(len(SHAPE))):
        q=SHAPE[i]
        d=y//stride%q-x//stride%q
        if i==FLIP and d<0:
            sign=-1
        z+=stride*(d%q)
        stride*=q
    return z,sign

def part(data,p,f,q,negative=False):
    a,b,c=decode(data)
    p,f,q=map(decode,(p,f,q))
    require(len(a)==len(b)==len(c)==M,'input length')
    ds=[[difference(x,y) for y in range(M)] for x in range(M)]
    def val(seq,x,y):
        t,s=ds[x][y]
        return seq[t]*(s if negative else 1)
    for t in range(M):
        require(a[t]==val(a,t,0) and b[t]==val(b,t,0),'symmetry of functions')
    def entry(i,j):
        h,x=divmod(i,M)
        k,y=divmod(j,M)
        return p[h][k]*val(a,x,y)+f[h][k]*val(b,x,y)+q[h][k]*(val(c,x,y) if h%2==0 else val(c,y,x))
    return [[entry(i,j) for j in range(4*M)] for i in range(4*M)]

def build():
    u=part(X,P,F,Q)
    v=part(Y,D,E,R,True)
    b,c=map(decode,(B,C))
    def entry(i,j):
        if i<4:
            return b[i][j] if j<4 else c[i][(j-4)//M%4]
        if j<4:
            return entry(j,i)
        s,x=divmod(i-4,4*M)
        t,y=divmod(j-4,4*M)
        return u[x][y]+(v[x][y] if s==t else -v[x][y])
    vertices=range(8*M+4)
    z=[[entry(i,j) for j in vertices] for i in vertices]
    require(all(x in (-1,1) for row in z for x in row),'Hadamard entries')
    masks=[sum((x<0)<<j for j,x in enumerate(row)) for row in z]
    for i in vertices:
        for j in range(i):
            require(z[i][j]==z[j][i] and (masks[i]^masks[j]).bit_count()==4*M+2,'Hadamard check')
    p,q=0,2
    keep=[i for i in vertices if i not in (p,q)]
    require(z[p][p]==z[p][q]==-1,'marked corner')
    require(all(z[i][i]==z[i][p]*z[i][q] for i in keep),'marked columns')
    return z


def encode(H):
    return ''.join(''.join('+' if x == 1 else '-' for x in r)+'\n' for r in H).encode('ascii')


def inspect_file(data):
    # Independent of the structural test in build(), verify H from the text.
    rows = data.decode('ascii').splitlines()
    require(len(rows) == 652, 'row count')
    require(all(len(s) == 652 and set(s) <= set('+-') for s in rows), 'alphabet or width')
    require(all(s == ''.join(col) for s, col in zip(rows, zip(*rows))), 'not symmetric')
    bits = [int(s.translate(str.maketrans('+-', '01'))[::-1], 2) for s in rows]
    pairs = Counter((r ^ other).bit_count() for i, r in enumerate(bits) for other in bits[:i])
    require(pairs == {326: 652*651//2}, 'off-diagonal Gram entries')
    print('order',len(rows),'symmetric','trace',sum(1 if s[i]=='+' else -1 for i,s in enumerate(rows)))
    print('Hamming distance between distinct rows -> unordered pairs',dict(pairs))
    print('H * H^T = 652 I')
    return bits


def ordinary(H):
    # Multiply row and column i by H[i,0]. Position 0 now sees only -1.
    require(H[0][0] == -1, 'corner')
    H = [[row[0]*x*H[0][j] for j,x in enumerate(row)] for row in H]
    require(H[0] == [-1]*652 and all(sum(row[1:]) == 1 for row in H[1:]),'normalization')
    rows = [sum(int(i != j and x < 0) << j for j, x in enumerate(r[1:])) for i, r in enumerate(H[1:])]
    require(all((r >> i) & 1 == 0 for i,r in enumerate(rows)), 'diagonal')
    allbits = (1 << 651)-1
    blue = [allbits ^ (1 << i) ^ r for i, r in enumerate(rows)]
    for colour, edges, cap in (('red', rows, 162), ('blue', blue, 163)):
        counts = Counter((r & other).bit_count() for i,r in enumerate(edges) for other in edges[:i])
        require(max(counts) <= cap and sum(counts.values()) == 651*650//2,colour)
        print(colour, 'common neighbours -> unordered pairs', dict(sorted(counts.items())))
    return ''.join(f'{r:0651b}'[::-1]+'\n' for r in rows).encode('ascii')


def check_lean(D, bits):
    text = (D/'Symmetric652.lean').read_text(encoding='utf-8')
    nums = [int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',text)]
    require(nums == [sum((x == s) << i for i,x in enumerate(row))
                     for row in decode(X+Y) for s in (1,-1)],'signed supports')
    for name in 'BCPQRDE':
        section=text.split('def '+name+' : Block := four')[1].strip().splitlines()[:2]
        digits=[int(w) for w in re.findall(r'-?\d+', ' '.join(section))]
        blocks=decode(globals()[name])
        if name=='Q':
            blocks=[[x if i%2==0 else -x for x in row] for i,row in enumerate(blocks)]
        require(digits==[x for row in blocks for x in row], 'block mismatch '+name)
    raw=(D/'Rows652.lean').read_text(encoding='utf-8')
    direct=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',raw)]
    require(direct == [sum(((w >> j) & 1) << (10*j) for j in range(652)) for w in bits],
            'direct rows')
    print('The ternary data, block signs and all packed rows agree with both Lean files.')


def main():
    directory = Path(__file__).resolve().parent
    z = build()
    data = (directory/'H652.txt').read_bytes().replace(b'\r\n',b'\n')
    bits = inspect_file(data)
    require(data == encode(z), 'H652.txt differs from the construction')
    check_lean(directory, bits)
    adj = ordinary(z)
    require(adj == (directory/'Red651.txt').read_bytes().replace(b'\r\n',b'\n'),'Red651.txt')
    print('H652.txt SHA-256 (ASCII, LF)', sha256(data).hexdigest())
    print('Red651.txt SHA-256 (ASCII, LF)', sha256(adj).hexdigest())
    print('Certified lower bound for ordinary R(K_{2,163}, K_{2,164}): 652')


if __name__ == '__main__':
    main()
