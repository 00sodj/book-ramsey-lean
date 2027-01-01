"""Audit b(K_{2,302}) >= 1205. Requires Python 3.10+, standard library only.

Each bit corresponds to one column. Bit one represents a negative entry.
The program constructs the matrix from small incidence tables, then checks
every row pair and every column pair directly in both colours.
"""
from collections import Counter
from itertools import combinations

N = 1204
S = (1, 2, 4, 8, 16, 31)
T = (3, 12, 21, 26)
D = tuple(i for i in range(1, 32) if i not in S + T)
U = (1, 4, 5, 7, 8, 9, 10, 15, 21, 22, 24, 27, 29, 33)
V = tuple(i for i in range(35) if i not in U)

# Incidence certificate. For each set, the second tuple gives the column
# assigned to each triple in lexicographic order.
TILES = (
    ((0, 1, 2, 3, 8), (10, 9, 2, 8, 4, 13, 12, 11, 5, 7)),
    ((0, 6, 12, 13), (11, 12, 1, 3)),
    ((1, 2, 4, 9), (13, 3, 7, 6)),
    ((3, 5, 12, 13), (0, 11, 4, 2)),
    ((4, 5, 7, 10), (10, 9, 5, 13)),
    ((4, 7, 9, 10), (12, 1, 8, 4)),
    ((5, 6, 11, 12), (7, 8, 6, 10)),
    ((6, 9, 11, 13), (1, 0, 9, 5)),
    ((7, 8, 10, 11), (6, 3, 2, 0)),
)

# The 35 nonconstant rows of a normalized Hadamard matrix of order 36.
Q = (
    0x2e74cb9d0, 0x5ce9573a0, 0xb9d26e740, 0x73a4dce82, 0xe74979d04,
    0xce92f3a0a, 0x9d25e7416, 0x3a4bce82e, 0x74975d05c, 0xe92e7a0b8,
    0xd25cf4172, 0xa4b9e82e6, 0x4973d05ce, 0x92e760b9c, 0x25cec173a,
    0x4b9d42e74, 0x973a45ce8, 0xffff80001, 0xd18b8b9d2, 0xa317973a4,
    0x462fae748, 0x8c5f1ce92, 0x18beb9d24, 0x317d33a4a, 0x62fa27496,
    0xc5f40e92e, 0x8be89d25c, 0x17d1ba4b8, 0x2fa334972, 0x5f46292e6,
    0xbe8c125ce, 0x7d18a4b9c, 0xfa310973a, 0xf46292e74, 0xe8c5a5ce8,
)


def walsh(i, j):
    return 1 - 2 * ((i & j).bit_count() % 2)


def fano(i, j):
    if (i < 7) != (j < 7):
        return int(i % 7 == j % 7)
    if i >= 7:
        return -fano(j - 7, i - 7)
    return -1 if i == j else int((i - j) % 7 in (1, 2, 4))


def conference(i, j):
    if i == j:
        return 0
    if i == 0:
        return 1
    if j == 0:
        return -1
    return 1 if (i - j) % 3 == 1 else -1


def coefficients():
    # Four times the matrix in the ten Walsh coordinates of each group.
    cells = {(i, j): [] for i in range(14) for j in range(14)}
    for (i, j), L in cells.items():
        sign = fano(i, j)
        if sign:
            for a in range(4):
                for b in range(4):
                    L.append((6 + a, 6 + b, sign * walsh(a, b)))
    copies = [(k, B) for k, (A, _) in enumerate(TILES)
              for B in (combinations(A, 4) if len(A) == 5 else (A, A))]
    rows = [[s for s, (_, B) in enumerate(copies) if i in B] for i in range(14)]
    assert len(copies) == 21 and all(len(L) == 6 for L in rows)
    used = [0] * 14
    for k, (A, columns) in enumerate(TILES):
        for triple, j in zip(combinations(A, 3), columns, strict=True):
            pair = [s for s, (t, B) in enumerate(copies)
                    if t == k and set(triple) <= set(B)]
            assert len(pair) == 2
            for p, s in enumerate(pair):
                B = copies[s][1]
                missing = next(h for h, i in enumerate(B) if i not in triple)
                for i in triple:
                    a = rows[i].index(s)
                    z = conference(B.index(i), missing)
                    for q in range(2):
                        b = 2 * used[j] + q
                        cells[i, j].append((a, b, 2 * z * walsh(p, q)))
            used[j] += 1
    assert used == [3] * 14
    assert Counter(map(len, cells.values())) == {4: 126, 16: 70}
    return cells


def signed(word, width, sign):
    assert sign in (1, -1)
    return word if sign == 1 else word ^ ((1 << width) - 1)


def construct():
    P = [sum(int(walsh(k, x) < 0) << x for x in range(32)) for k in range(32)]
    K = S + T
    cells = coefficients()
    M = []
    for i in range(14):
        for x in range(32):
            row = 0
            for j in range(14):
                coeff = [0] * 10
                for a, b, c in cells[i, j]:
                    coeff[b] += c * walsh(K[a], x)
                assert sum(map(abs, coeff)) == 4
                b = next(k for k, t in enumerate(coeff) if abs(t) == 4)
                row |= signed(P[K[b]], 32, coeff[b] // 4) << (32 * j)
            for j in range(21):
                row |= signed(Q[U[i]], 36, walsh(D[j], x)) << (448 + 36 * j)
            M.append(row)
    for j in range(21):
        for y in range(36):
            row = 0
            for i in range(14):
                z = 1 - 2 * ((Q[U[i]] >> y) & 1)
                row |= signed(P[D[j]], 32, z) << (32 * i)
            for k in range(21):
                z = 1 - 2 * ((Q[V[k]] >> y) & 1)
                row |= signed(Q[V[j]], 36, z) << (448 + 36 * k)
            M.append(row)
    return M


def transpose(M):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(M)) for j in range(N)]


def verify(M):
    assert len(M) == N and all(0 <= r < (1 << N) for r in M)
    assert all(r.bit_count() == 602 for r in M)
    counts = Counter()
    for x, y in combinations(M, 2):
        negative = (x & y).bit_count()
        positive = N - (x | y).bit_count()
        assert negative == positive <= 301
        counts[negative] += 1
    assert sum(counts.values()) == 724206
    assert max(counts) == 301
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    matrix = construct()
    print("Common neighbours in either colour, counted over unordered pairs")
    print("Rows   ", verify(matrix))
    print("Columns", verify(transpose(matrix)))
    print("Verified b(K_{2,302}) >= 1205.")
