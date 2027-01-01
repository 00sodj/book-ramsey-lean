"""Reconstruct the two layers and check every edge using only the Python standard library."""
from collections import Counter
from pathlib import Path
from hashlib import sha256

HERE = Path(__file__).resolve().parent
G = 0x0b5f1769ab271a88
B = 0x482942683bdce70473ec8f91b93c315f

def graph254():
    q = 127
    def sign(x, k):
        return 1 - 2 * ((x >> k) & 1)
    def entry(i, j):
        u, x = divmod(i, q)
        v, y = divmod(j, q)
        if i == j:
            return 0
        if u == v:
            h = min((y-x) % q, (x-y) % q)
            return (1-2*u) * sign(G, h-1)
        return sign(B, ((x-y) if u else (y-x)) % q)
    return [''.join('1' if entry(i,j) < 0 else '0' for j in range(254)) for i in range(254)]

G72 = 0x18227f761e35a4d433
B72lo = 0x6203aa2b9079baf4c8
B72hi = 0x3f9df2931e856c2a92

def graph284():
    q = 142
    B72 = B72lo + (B72hi << 71)
    def red(i, j):
        u, x = divmod(i, q)
        v, y = divmod(j, q)
        if i == j:
            return 0
        if u == v:
            h = min((y-x) % q, (x-y) % q)
            return u ^ (((G72 >> (h-1)) & 1) if h < 71 else 0)
        return (B72 >> (((x-y) if u else (y-x)) % q)) & 1
    return [''.join(str(red(i,j)) for j in range(284)) for i in range(284)]

def verify(rows, red, blue):
    n = len(rows)
    path = HERE / ('Red%d.txt' % n)
    assert path.read_text(encoding='ascii').splitlines() == rows
    assert all(len(s) == n and set(s) <= {'0','1'} and s[i] == '0' for i,s in enumerate(rows))
    hist = {'1': Counter(), '0': Counter()}
    for i,x in enumerate(rows):
        for j in range(i):
            y, t = rows[j], x[j]
            assert t == y[i]
            p = sum(x[k] == t == y[k] for k in range(n) if k != i and k != j)
            assert p < (red if t == '1' else blue), (i,j,t,p)
            hist[t][p] += 1
    total = sum(sum(c.values()) for c in hist.values())
    assert total == n*(n-1)//2
    # Match the eight repeated periods in the standalone kernel proof.
    q = n // 2
    text = (HERE/'SingleBooks.lean').read_text(encoding='utf8')
    for t in range(2):
        for i in range(2):
            for j in range(2):
                def marked(k):
                    p, r = i*q, j*q + k%q
                    return int(p != r and rows[p][r] == ('0' if t else '1'))
                word = sum(marked(k) << (9*k) for k in range(2*q))
                assert hex(word) in text, (n,t,i,j)
                for x in range(q):
                    for y in range(q):
                        assert rows[i*q+x][j*q+y] == rows[i*q][j*q+(y-x)%q]
    print(path.name, 'SHA256', sha256(path.read_bytes()).hexdigest())
    print('red', sorted(hist['1'].items()), 'blue', sorted(hist['0'].items()))
    print('verified', total, 'edges on', n, 'vertices')
    return hist

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Please run without -O')
    verify(graph254(), 63, 64)
    verify(graph284(), 70, 72)
