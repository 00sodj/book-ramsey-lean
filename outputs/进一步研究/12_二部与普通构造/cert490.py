"""K_{2,490} certificate. Python 3.10+, standard library only.

Run without arguments to check the matrix and the Lean data in the project.
The optional argument selects another copy of the packed data.
All indices in this file start at zero.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from math import isqrt
import re
import sys


Q44 = (
    0x6adb7454a61, 0x63c587ceca2, 0xee443e410bf, 0x4891f2bc49f, 0xb5bd3764409,
    0xf29eea0a478, 0x7f5f083d406, 0x5ba23f95530, 0x757291d807b, 0x3bd18d007dd,
    0x56e5b0a1e6c, 0x6d27f40b5c1, 0x64bdc711336, 0x987d0699cf1, 0xaee2c325c53,
    0xd04eb50cf17, 0x25dabea9a90, 0x44512b6f771, 0x41fc5845dda, 0x33147133eb3,
    0x78a48c7fa19, 0xdf99a0c3913, 0xcb38a52d2ea, 0x3ca9390e8f6, 0x32b622cd3c7,
    0x16e8ec785a3, 0xe9f469a8925, 0xa275bcb6152, 0x432fab708d5, 0x384fe1e51b8,
    0xd5874ca42f3, 0x1f14d66c974, 0x0bef122a33b, 0x5cd627329ca, 0x99c5fb59242,
    0x8697991d9a9, 0x72095fa994b, 0xf1c892371e5, 0xf761621cb98, 0xf8339a60fa2,
    0xa1832479d7e, 0x1173ee0782f, 0xd2f3556b094,
)
PERM = (3, 4, 12, 6, 0, 1, 2, 8, 9, 10, 11, 5, 13, 7)
MATCHING = ((0, 7), (1, 8), (2, 4), (3, 12), (5, 9), (6, 10), (11, 13))
CYCLES = ((0, 9, 2, 11), (1, 10, 3, 7, 5, 12), (4, 8, 6, 13))
SPECIAL = (0, 7, 1, 8)
SIZE = (40, 40, 44)
TYP = [int(i//2 not in SPECIAL) for i in range(28)] + [2]*19


def packets():
    squares = {i*i % 19 for i in range(1, 19)}
    base = [[1]*20] + [[1]+[1 if (i-j) % 19 in squares else -1
                               for j in range(19)] for i in range(19)]
    H = [row + [s*x for x in row] for s in (1, -1) for row in base][1:]
    Q = [[1-2*((z >> i) & 1) for i in range(44)] for z in Q44]
    for F in (H, Q):
        assert all(sum(x) == 0 for x in F)
        assert all(sum(a*b for a, b in zip(x, y)) == 0 for x, y in combinations(F, 2))

    # The first 2 or 3 quartets meet Q. Three further quartets are
    # used as outgoing packets. Two arbitrary quartets are incoming.
    A2 = [[6, 26, 9, 29], [13, 33, 15, 35],
          [1, 21, 4, 24], [8, 28, 11, 31], [14, 34, 17, 37],
          [16, 20, 22, 23], [25, 27, 30, 32], [3, 36]]
    A3 = [[1, 21, 7, 27], [13, 33, 15, 35], [16, 36, 17, 37],
          [0, 20, 2, 22], [3, 23, 4, 24], [5, 25, 8, 28],
          [6, 9, 10, 14], [18, 30, 31, 32], [11], [19], [26]]
    B = [[0, 1, 2, 4], [6, 14, 15, 19], [22, 25, 28, 30], [33, 37, 41, 42]]
    B.extend([j] for j in (5, 11, 12, 21, 24, 32, 35, 39))
    out = []
    for F, P in zip((H, H, Q), (A2, A3, B)):
        used = sum(P, [])
        assert len(used) == len(set(used))
        P.extend([j] for j in range(len(F)) if j not in used)
        out.append([[F[j] for j in block] for block in P] + [[] for _ in range(31-len(P))])
    return out


def weighing(v):
    """[A B; -B^T A^T] with A=I+R-R^2, B=I+R^2."""
    W = [[0]*(2*v) for _ in range(2*v)]
    for i in range(v):
        for shift, a in enumerate((1, 1, -1)):
            j = (i+shift) % v
            W[i][j] = W[v+j][v+i] = a
            if shift != 1:
                W[i][v+j] = 1
                W[v+j][i] = -1
    for i, j in product(range(2*v), repeat=2):
        assert sum(a*b for a, b in zip(W[i], W[j])) == 5*int(i == j)
    return W


def routing():
    sel = [[None]*47 for _ in TYP]
    eps = [[None]*47 for _ in TYP]

    def put(i, j, a, b, s):
        assert sel[i][j] is None and sel[j][i] is None
        assert i != j or a == b
        sel[i][j], sel[j][i] = a, b
        eps[i][j] = eps[j][i] = s

    # A directed edge replaces a 2 by 2 square of cells.
    W = weighing(7)
    for a, b in product(range(14), repeat=2):
        s = W[a][PERM[b]]
        if s:
            for i, j in product(range(2), repeat=2):
                put(2*a+i, 2*b+j, 2+TYP[2*a]+j, 5+TYP[2*b]+i, s)
    for cycle in CYCLES:
        for a, b in zip(cycle, cycle[1:]+cycle[:1]):
            put(2*a, 2*a+1, 4+TYP[2*a], 4+TYP[2*a], 1)
            for i, j in product(range(2), repeat=2):
                put(2*a+i, 2*b+j, 4+TYP[2*a], 4+TYP[2*b], 1-2*j)
    V = ((1, 0, 1, 1), (0, 1, 1, -1), (1, 1, -1, 0), (1, -1, 0, -1))
    adj = [[j for j, s in enumerate(row) if s] for row in V]
    for a, b in MATCHING:
        L = (2*a, 2*a+1, 2*b, 2*b+1)
        for i in range(4):
            for j in adj[i]:
                if j < i:
                    continue
                if a in SPECIAL:
                    put(L[i], L[j], 7, 7, V[i][j])
                else:
                    put(L[i], L[j], 8+adj[i].index(j), 8+adj[j].index(i), -1)
    # The 38 rows are distributed in runs of length two or three.
    W = weighing(19)
    k = 0
    for a in SPECIAL + tuple(j for j in range(14) if j not in SPECIAL):
        for u in range(2+TYP[2*a]):
            r = (6*k+2*(k//19)) % 19 + 19*(k//19)
            k += 1
            for b, w in product(range(19), range(2)):
                s = W[r][b if w == 0 else 19+(b-3) % 19]
                if s:
                    for i in range(2):
                        put(2*a+i, 28+b, u, 2*w+i, s)
    assert k == 38
    counts = [0]*19
    for i in range(28):
        c = (8, 11)[TYP[i]]
        for b in range(19):
            if sel[i][28+b] is None:
                put(i, 28+b, c, 4+counts[b], 1)
                c += 1
                counts[b] += 1
    assert counts == [8]*19
    for i in range(19):
        for j in range(i, 19):
            put(28+i, 28+j, 12+j, 12+i, -1)
    assert all(s in (-1, 1) for row in eps for s in row)
    return sel, eps


def certificate():
    P = packets()
    S, E = routing()
    # Additional annotations for checking the local Gram matrices in Lean.
    weight = [None]*3
    for i, a in enumerate(TYP):
        w = [0]*31
        for j, b in enumerate(TYP):
            w[S[i][j]] += SIZE[b]
            assert len(P[a][S[i][j]]) == len(P[b][S[j][i]]) > 0
        assert weight[a] is None or weight[a] == w
        weight[a] = w
    mate = [[[0]*47 for _ in TYP] for _ in TYP]
    for i, k in combinations(range(47), 2):
        groups = defaultdict(lambda: [[], []])
        for j, b in enumerate(TYP):
            if S[j][i] == S[j][k]:
                groups[S[i][j], S[k][j], SIZE[b]][int(E[i][j] == E[k][j])].append(j)
        for neg, pos in groups.values():
            assert len(neg) == len(pos)
            for j, l in zip(neg, pos):
                mate[i][k][j], mate[i][k][l] = l, j
    return P, S, E, weight, mate


def pack(seq, bits):
    return sum(int(v) << (bits*i) for i, v in enumerate(seq))


def packed_tables(P, S, E, weight, mate):
    def mode(a, c):
        dim = len(P[a][c])
        return 3 if dim == 4 and a < 2 and c < 5+a else dim

    def code(a, c, x):
        B = P[a][c]
        if not B or x >= SIZE[a]:
            return 0
        return {1: 1, 2: 3, 4: 7}[len(B)] + pack((r[x] < 0 for r in B), 1)

    def bits(a, c, u):
        B = P[a][c]
        return pack((z < 0 for z in B[u]), 12) if u < len(B) else 0

    return {
        'wType': [pack(TYP, 2)],
        'wMode': [pack((mode(a, c) for a in range(3) for c in range(31)), 3)],
        'wMask': [pack([1]*n, 12) for n in SIZE],
        'wCode': [pack((code(a, c, x) for c in range(31) for x in range(44)), 5)
                  for a in range(3)],
        'wEntry': [pack((bits(a, c, u) for c in range(31) for u in range(4)), 528)
                   for a in range(3)],
        'wSelect': [pack((z for row in S for z in row), 5)],
        'wEps': [pack((z < 0 for row in E for z in row), 1)],
        'wMate': [pack((j for row in mat for j in row), 6) for mat in mate],
        'wWeight': [pack((z for row in weight for z in row), 8)],
    }


def compare_lean(path, data):
    src = Path(path).read_text(encoding='utf-8')
    for key, values in packed_tables(*data).items():
        section = src.split('def '+key+' ', 1)[1].split('\n\n', 1)[0]
        assert [int(x, 16) for x in re.findall(r'0x[\da-f]+', section)] == values, key
    print('All packed tables agree with Lean.')


def matrix(P, S, E):
    """Build and check the matrix directly from each Walsh block."""
    lines = []
    for i, a in enumerate(TYP):
        rows = [0]*SIZE[a]
        start = 0
        for j, b in enumerate(TYP):
            left, right = P[a][S[i][j]], P[b][S[j][i]]
            d = len(left)
            rcols = list(zip(*right))
            for x, q in enumerate(zip(*left)):
                f = [sum(z*(-1)**((r & u).bit_count()) for r, z in enumerate(q))
                     for u in range(d)]
                block = [E[i][j]*sum(z*t for z, t in zip(f, v)) for v in rcols]
                assert all(abs(z) == d for z in block)
                rows[x] |= pack((z < 0 for z in block), 1) << start
            start += SIZE[b]
        assert start == 1956
        lines.extend(rows)
    return lines


def check():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    data = certificate()
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent / '03_完整工程' / 'BookBip490Data.lean'
    compare_lean(source, data)
    lines = matrix(*data[:3])
    n = 1956
    assert len(lines) == n and all(2*x.bit_count() == n for x in lines)
    diag = sum((x >> i) & 1 for i, x in enumerate(lines))
    counts = Counter()
    for i, j in combinations(range(n), 2):
        assert ((lines[i] >> j) & 1) == ((lines[j] >> i) & 1)
        counts[n-2*(lines[i] ^ lines[j]).bit_count()] += 1
    assert max(counts) <= 0 and sum(counts.values()) == n*(n-1)//2
    assert not any(a*a + isqrt(n+1-a*a)**2 == n+1 for a in range(isqrt(n+1)+1))
    print('Order', n, 'balanced, symmetric, negative diagonal entries', diag)
    print('Unordered off-diagonal Gram multiplicities', sorted(counts.items()))
    print('1957 is not a sum of two squares.')


if __name__ == '__main__':
    check()
