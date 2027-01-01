"""Reconstruct and verify the order-1540 bipartite witness.

Python 3.10 or above. No packages are needed. Bit one means negative.
"""
from collections import Counter
from itertools import combinations

H = (
    0xdd0bd24, 0xf2216f4, 0xd35ca62, 0x848dabe, 0xc1761bc, 0xb9a817a,
    0x1867cea, 0x0910ff7, 0x7097956, 0x263cd6c, 0xa9dd4c4, 0x54cc5f1,
    0xcee09c6, 0x58f8e1c, 0x92d152f, 0x4fb5432, 0x9cb6265, 0x3e5a0b6,
    0x7b848ad, 0xec51879, 0xe0baca3, 0xca0e45f, 0x03eb875, 0x65c266e,
    0x9792cd8, 0x55390cf, 0xb564c17,
)
S = (0, 2, 3, 12)
P = 20
V = tuple(i for i in range(27) if i not in S + (P,))
N = 1540
MASK = (1 << 28) - 1


def sign(k, x):
    return 1 - 2 * ((H[k] >> x) & 1)


def choose(k, factor):
    assert factor in (1, -1)
    return H[k] if factor == 1 else H[k] ^ MASK


def block_row(t, x):
    d, r = t % 5, t % 11
    if d:
        i, j = {2: (0, 0), 4: (0, 1), 1: (1, 0), 3: (1, 1)}[d]
        return choose(V[11 * j + r], (-1) ** (i * j) * sign(V[11 * i + r], x))
    if not r:
        return choose(P, sign(P, x))
    # The unique nonzero in the associated two-by-two submatrix
    # of the order-22 weighing matrix, listed by residue modulo 11.
    i, j, c = (
        None, (0, 0, 1), (0, 0, 1), (0, 0, -1), (1, 0, -1), (0, 1, 1),
        (1, 0, -1), (0, 1, 1), (1, 1, -1), (1, 1, 1), (1, 1, 1),
    )[r]
    a, b = sign(S[2 * i], x), sign(S[2 * i + 1], x)
    return choose(S[2 * j + (a != b)], a * c)


def construct():
    assert all((u ^ v).bit_count() == 14 for u, v in combinations((0, *H), 2))
    blocks = [[block_row(t, x) for x in range(28)] for t in range(55)]
    return [sum(blocks[(i + j) % 55][x] << (28 * j) for j in range(55))
            for i in range(55) for x in range(28)]


def transpose(M):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(M)) for j in range(N)]


def audit(M):
    assert len(M) == N and all(0 <= r < (1 << N) and r.bit_count() == 770 for r in M)
    freq = Counter()
    for u, v in combinations(M, 2):
        a, b = (u & v).bit_count(), N - (u | v).bit_count()
        assert a == b <= 385
        freq[a] += 1
    assert sum(freq.values()) == N * (N - 1) // 2 and max(freq) == 385
    return dict(sorted(freq.items()))


def compare_lean():
    from pathlib import Path
    import re
    src = (Path(__file__).resolve().parents[1] / '03_完整工程' / 'BookBip386.lean').read_text(encoding='utf-8-sig')
    vals = [int(x, 16) for x in re.findall(r'^def (?:word |p |q )[^\n]*?\((0x[0-9a-f]+)', src, re.M)]
    table = [choose(i % 32 % 27, (-1)**(i//32)) for i in range(64)]
    ids = {row: k for k, row in enumerate(table) if k % 32 < 27}
    def packed(seq):
        return int.from_bytes(bytes(seq), "little")
    word = packed((row >> j) & 1 for row in table for j in range(28))
    def labels(transposed):
        def row(t, x):
            if transposed:
                return sum(((block_row(t, i) >> x) & 1) << i for i in range(28))
            return block_row(t, x)
        return packed(ids[row(t % 55, x)] for x in range(28) for t in range(110))
    assert vals == [word, labels(False), labels(True)]
    print("All 64 sign vectors and both packed label tables agree with the Lean source.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    compare_lean()
    M = construct()
    print("Common neighbours in either colour, counted over unordered pairs")
    print("Rows   ", audit(M))
    print("Columns", audit(transpose(M)))
    print("Verified b(K_{2,386}) >= 1541.")
