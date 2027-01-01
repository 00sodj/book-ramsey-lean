"""Rebuild and check the two-colour bipartite construction for n=472.

The order-236 seed is the numerical FKS (2004) data in SageMath's
GS_skew_hadamard_smallcases. A set bit has negative sign. Python 3.10+
with the standard library suffices. The optional argument names the file with the four circulants.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

WORDS = (0x22b62183e7b92ba, 0x22b62183e7b92ba, 0x7bb5beefcd8a3c8, 0x7ed3487aea9d8c0)


def seed():
    a, b, c, d = [[1-2*((w >> i) & 1) for i in range(59)] for w in WORDS]
    a[0] = 0
    assert all(a[i] == -a[-i] for i in range(59))
    for t in range(1, 59):
        assert sum(r[i]*r[(i+t) % 59] for r in (a, b, c, d) for i in range(59)) == 0

    def entry(x, y):
        i, r = divmod(x, 59)
        j, s = divmod(y, 59)
        if i == j:
            return a[(s-r) % 59]
        v = (s+r) % 59
        return ((0, b[v], c[v], d[v]), (-b[v], 0, d[-v], -c[-v]),
                (-c[v], -d[-v], 0, b[-v]), (-d[v], c[-v], -b[-v], 0))[i][j]

    return [[entry(i, j) for j in range(236)] for i in range(236)]


def double(S):
    def entry(x, y):
        i, r = divmod(x, 2)
        j, s = divmod(y, 2)
        if r == s:
            return (1-2*r)*S[i][j]
        return S[i][j]+(s-r)*(i == j)

    return [[entry(i, j) for j in range(472)] for i in range(472)]


def conference(S):
    size = len(S)
    assert all(S[i][i] == 0 for i in range(size))
    assert all(S[i][j] == -S[j][i] and abs(S[i][j]) == 1
               for i, j in combinations(range(size), 2))
    words = [sum((v < 0) << j for j, v in enumerate(row)) for row in S]
    assert all((words[i] ^ words[j]).bit_count()*2 == size
               for i, j in combinations(range(size), 2))


def construct(S):
    # Delete the vertex 0 after normalising its column. H has -1 off diagonal.
    H, C = [14, 13, 11, 7], [3, 5, 10, 12]
    return [sum((C[k] if i == j else (H[k] ^ (15 if S[i][0]*S[j][0]*S[i][j] < 0 else 0)))
                << (4*(j-1)) for j in range(1, 472))
            for i in range(1, 472) for k in range(4)]


def audit(rows):
    assert len(rows) == 1884
    assert all(0 <= r < 1 << 1884 and r.bit_count() == 942 for r in rows)
    counts = Counter()
    for x, y in combinations(rows, 2):
        red, blue = (x & y).bit_count(), 1884-(x | y).bit_count()
        assert red == blue <= 471
        counts[red] += 1
    assert sum(counts.values()) == 1884*1883//2
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent / '03_完整工程' / 'BookBip472.lean'
    if source:
        code = source.read_text(encoding='utf-8')
        block = code.split('theorem fks :')[1].split(').array')[0]
        assert tuple(int(s, 16) for s in re.findall(r'0x[0-9a-f]+', block)) == WORDS
        print('The four circulants match Lean')
    T = seed()
    conference(T)
    S = double(T)
    conference(S)
    rows = construct(S)
    print('Common neighbours in each colour, counted over unordered pairs')
    print('Rows   ', audit(rows))
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(rows)) for j in range(1884)]
    print('Columns', audit(cols))
    print('Verified b(K_{2,472}) >= 1885.')
