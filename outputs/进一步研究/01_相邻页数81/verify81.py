"""Reconstruct and check the Ramsey colouring for books of 80 and 81 pages.

Requires Python 3.10 or later, only the standard library. The three
hexadecimal integers are the entire input. Use --matrix path to export
the red adjacency matrix (0/1 text) or --graph6 path for graph6.
"""
from collections import Counter
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path

A = 0x1020b018d6cf1c13dbbc8
C = 0x16b816a84d80af41ab2b4
D = 0x15bd0750f7795705ad733

def sign(w, x):
    return 1 - 2 * ((w >> x) & 1)

def plus(x, y):
    return (x % 9 + y % 9) % 9 + 9 * ((x // 9 + y // 9) % 9)

def neg(x):
    return (-x) % 9 + 9 * (-(x // 9) % 9)

def entry(i, j):
    r, x = divmod(i, 81)
    s, y = divmod(j, 81)
    z = plus(x, y)
    d = sign(D, plus(neg(x), y))
    c, ct = sign(C, z), sign(C, neg(z))
    a, at = sign(A, z), sign(A, neg(z))
    return ((-d, c, a, a),
            (c, d, -at, at),
            (a, -at, ct, d),
            (a, at, d, -ct))[r][s]

def require(p, message):
    if not p:
        raise ValueError(message)

def autocorrelation(w, t):
    return sum(sign(w, x) * sign(w, plus(x, t)) for x in range(81))

def make_graph():
    for t in range(81):
        require(sign(D, t) == sign(D, neg(t)), f'D not even at {t}')
        value = sum(p * autocorrelation(w, t) for w, p in ((A, 2), (C, 1), (D, 1)))
        require(value == (0 if t else 324), f'bad correlation at {t}')
    vertices = range(324)
    H = [[entry(i, j) for j in vertices] for i in vertices]
    require(all(H[i][j] == H[j][i] for i, j in combinations(vertices, 2)), 'asymmetric H')
    bits = [sum((a < 0) << j for j, a in enumerate(row)) for row in H]
    require(all((x ^ y).bit_count() == 162 for x, y in combinations(bits, 2)), 'H is not orthogonal')
    p, q = 243, 162
    keep = [i for i in vertices if i not in (p, q)]
    require(H[p][p] == H[p][q] == -1, 'marked corner incorrect')
    require(all(H[i][i] == H[i][p] * H[i][q] for i in keep), 'marked condition failed')
    rows = [sum((i != j and H[i][p] * H[i][j] * H[j][p] < 0) << k
                for k, j in enumerate(keep)) for i in keep]
    return rows

def verify(rows):
    N = len(rows)
    require(N == 322, 'wrong order')
    mask = (1 << N) - 1
    blue = [mask ^ x ^ (1 << i) for i, x in enumerate(rows)]
    for i, (r, b) in enumerate(zip(rows, blue)):
        require(0 <= r <= mask and not (r >> i & 1), f'bad row {i}')
        require(r.bit_count() == 160 and b.bit_count() == 161, f'bad degree {i}')
    red_hist, blue_hist = Counter(), Counter()
    for i, j in combinations(range(N), 2):
        red_edge = rows[i] >> j & 1
        require(red_edge == rows[j] >> i & 1, f'asymmetry at {i},{j}')
        a, tally, limit = (rows, red_hist, 80) if red_edge else (blue, blue_hist, 81)
        pages = (a[i] & a[j]).bit_count()
        require(pages < limit, f'{pages} pages on {i},{j}')
        tally[pages] += 1
    require(red_hist == {78: 6440, 79: 19320}, 'unexpected red histogram')
    require(blue_hist == {79: 6440, 80: 19481}, 'unexpected blue histogram')
    print(f'Checked {sum(red_hist.values()) + sum(blue_hist.values())} unordered pairs.')
    print('Red   degree 160, pages -> edges', dict(sorted(red_hist.items())))
    print('Blue  degree 161, pages -> edges', dict(sorted(blue_hist.items())))
    print('The 322-vertex colouring avoids red B_80 and blue B_81.')

def matrix(rows):
    return ''.join(f'{x:0322b}'[::-1] + '\n' for x in rows).encode('ascii')

def graph6(rows):
    n = len(rows)
    data = [rows[j] >> i & 1 for j in range(n) for i in range(j)]
    data.extend([0] * ((-len(data)) % 6))
    header = bytes([126, 63 + (n >> 12), 63 + ((n >> 6) & 63), 63 + (n & 63)])
    return header + bytes(63 + sum(data[i + j] << (5-j) for j in range(6))
                          for i in range(0, len(data), 6)) + b'\n'

if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--matrix', type=Path)
    arg.add_argument('--graph6', type=Path)
    config = arg.parse_args()
    rows = make_graph()
    verify(rows)
    raw = matrix(rows)
    print('SHA-256 of red adjacency matrix (ASCII, LF):', sha256(raw).hexdigest())
    if config.matrix:
        config.matrix.write_bytes(raw)
    if config.graph6:
        config.graph6.write_bytes(graph6(rows))

