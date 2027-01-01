"""Independent certificates for 446 and 452, Python 3.10+, standard library.

Run without arguments, or give the directory containing Bip446.lean
and Bip452.lean to compare the packed tables as well. Bit one is -1.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

PARAMETERS = {
    446: (
        (4, 9, 13, 14), (0, 1, 5, 6, 7, 16, 22, 23),
        (10, 15, 17, 19, 32, 35, 36, 38),
        (0, 2, 7, 8, 10, 12, 16, 21, 22, 24, 26, 27, 30, 32, 41),
    ),
    452: (
        (4, 6, 8, 14), (2, 7, 9, 12, 20, 25, 30, 31), (0, 19),
        (0, 2, 6, 7, 8, 10, 12, 14, 16, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 40, 41),
    ),
}


def paley(p):
    squares = {i*i % p for i in range(1, p)}
    return [[1] * (p+1)] + [
        [1] + [1 if (x-y) % p in squares else -1 for y in range(p)]
        for x in range(p)]


def transpose(M):
    return list(map(list, zip(*M)))


def product(u, v, minus=False):
    return [[(-1 if minus else 1) * a*b for b in v] for a in u]


def tables(n):
    pairs, free, single, large = PARAMETERS[n]
    H = [row + [s*t for t in row] for s in [1, -1] for row in paley(19)][1:]
    Q = paley(43)[1:]
    P = tuple(k for i in pairs for k in (i, i+20))
    D = [row for i, row in enumerate(H) if i not in P+free+single]
    U = [row for i, row in enumerate(Q) if i not in large]
    V = [Q[i] for i in large]
    k = len(U)
    assert 40*k + 44*len(V) == 4*(n-1)
    assert len(D) == len(V)
    G = [None]*k
    # Nonzeros of [A B; -Bt At], row offsets (0,6), column offsets (-1,-4).
    list_ab = [(0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 2, -1),
               (0, 1, 0, 1), (0, 1, 2, 1)]
    nonzero = list_ab + [(1-i, 1-j, -z, c*(-1 if j else 1)) for i, j, z, c in list_ab]
    for i, j, z, c in nonzero:
        d = z + 6*i + 1 + 3*j
        assert 1 <= d <= 10 and G[d] is None
        G[d] = []
        for x in range(40):
            col = [H[P[4*i+a]][x] for a in range(4)]
            W = [sum(v*(-1)**((a & b).bit_count()) for a, v in enumerate(col))
                 for b in range(4)]
            assert sum(abs(w) for w in W) == 4 and max(map(abs, W)) == 4
            b = next(b for b, w in enumerate(W) if w)
            G[d].append([c * (W[b]//4) * y for y in H[free[4*j+b]]])
        G[-d] = transpose(G[d])
    for i, d in enumerate([0] + list(range(11, k-10))):
        G[d] = product(H[single[i]], H[single[-i]], True)
    assert all(G)
    return G, D, U, V


def compare_lean(file, G, D, U, V):
    src = Path(file).read_text(encoding='utf-8')

    def sparse(row):
        return sum((v < 0) << (12*i) for i, v in enumerate(row))

    raw = src.split('def wG ')[1].split('def wD ')[0]
    words = [int(x, 16) for x in re.findall(r'0x[0-9a-f]+', raw)]
    assert len(words) == 40
    for x, word in enumerate(words):
        assert sparse([v for B in G for v in B[x]]) == word
    for name, M in zip(('D', 'U', 'V', 'Dt', 'Ut', 'Vt'),
                       (D, U, V, transpose(D), transpose(U), transpose(V))):
        raw = src.split('def w'+name+' ')[1].split('\n\n')[0]
        code, size = re.search(r'(0x[0-9a-f]+) >>> \((\d+)\*x.val\)', raw).groups()
        assert int(code, 16) == sum(sparse(row) << (int(size)*i) for i, row in enumerate(M))


def construct(G, D, U, V):
    def dense(row):
        return sum((v < 0) << i for i, v in enumerate(row))

    def selected(row, factor):
        assert factor in [-1, 1]
        return dense(row) ^ (((1 << len(row))-1) if factor < 0 else 0)

    k, b = len(U), len(V)
    core = [[dense(row) for row in block] for block in G]
    board = []
    for i in range(k):
        for x in range(40):
            left = sum(core[(j-i) % k][x] << (40*j) for j in range(k))
            right = sum(selected(U[i], D[j][x]) << (44*j) for j in range(b))
            board.append(left | (right << (40*k)))
    for i in range(b):
        for x in range(44):
            left = sum(selected(D[i], U[j][x]) << (40*j) for j in range(k))
            right = sum(selected(V[i], -V[j][x]) << (44*j) for j in range(b))
            board.append(left | (right << (40*k)))
    return board


def audit(n, board):
    size = 4*(n-1)
    assert len(board) == size
    assert all((row >> i) & 1 and row.bit_count() == size//2 and row >> size == 0
               for i, row in enumerate(board))
    tr = [sum(((row >> j) & 1) << i for i, row in enumerate(board)) for j in range(size)]
    assert board == tr
    hist = Counter()
    page_max = [-1, -1]
    for i, j in combinations(range(size), 2):
        u, v = board[i], board[j]
        red = (u & v).bit_count()
        blue = size - (u | v).bit_count()
        assert red == blue <= n-1
        hist[red] += 1
        edge = (u >> j) & 1
        pages = red - 2*edge
        assert pages < n-2*edge
        page_max[edge] = max(page_max[edge], pages)
    assert sum(hist.values()) == size*(size-1)//2
    print(f"n={n}, symmetric order {size}, pairs per axis {sum(hist.values())}")
    print(f"Common neighbours <= {max(hist)} in each colour, equality {hist[n-1]} times")
    print(f"Book pages <= {page_max[1]} (red) and {page_max[0]} (blue)")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    for n in PARAMETERS:
        table = tables(n)
        root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'03_完整工程'
        compare_lean(root / f'BookBip{n}.lean', *table)
        print(f"Packed tables match BookBip{n}.lean")
        audit(n, construct(*table))
