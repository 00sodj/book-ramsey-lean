"""Standard-library audit of the 68-coordinate multiplier and n=392.

Python 3.10+. A set bit represents a minus sign. Do not pass -O.
"""
from collections import Counter
from itertools import combinations

WORDS = (0x208768c85, 0x2a2ca0737, 0x3284cfae8, 0x38564bf48)
L = 34
D = 68


def trans(rows, n):
    return [sum(((v >> j) & 1) << i for i, v in enumerate(rows)) for j in range(n)]


def cyc(word):
    return [((word << k) | (word >> (L - k))) & ((1 << L) - 1) for k in range(L)]


def join(left, right):
    return [a | (b << L) for a, b in zip(left, right, strict=True)]


def negate(rows, n):
    return [v ^ ((1 << n) - 1) for v in rows]


def basis():
    A, B, X, Y = map(cyc, WORDS)
    H = join(A, B) + join(negate(trans(B, L), L), trans(A, L))
    C = join(X, Y) + join(trans(Y, L), negate(trans(X, L), L))
    reverse = [(-i) % L for i in range(L)]
    K = [H[i + L] for i in reverse] + negate([H[i] for i in reverse], D)
    return H, K, C


def check(H, K, C):
    def dot(x, y):
        return D - 2 * (x ^ y).bit_count()
    for M in (H, K, C):
        assert len(M) == D and all(0 <= r < 1 << D for r in M)
    assert all(r.bit_count() == D // 2 for r in C)
    for i in range(D):
        for j in range(D):
            assert dot(H[i], H[j]) == dot(K[i], K[j]) == D * (i == j)
            assert dot(H[i], K[j]) == -dot(K[i], H[j])
            assert dot(H[i], C[j]) == dot(C[i], H[j])
            assert dot(K[i], C[j]) == dot(C[i], K[j])
            if i != j:
                assert dot(C[i], C[j]) <= 0


def compare_lean(path):
    # Cross-check of all six row tables before and after transposition.
    from pathlib import Path
    import re
    w = [int(v, 16) for v in re.findall(r'unpack (0x[0-9abcdefABCDEF]+)', Path(path).read_text(encoding='utf-8'))]
    assert len(w) == 6
    matrices = basis()
    for x, M in zip(w, (*matrices, *(trans(T, D) for T in matrices)), strict=True):
        assert x == int.from_bytes(bytes((a >> i) & 1 for a in M for i in range(D)), 'little')
    print('All six Lean tables match the four cyclic words.')


def construct():
    H, K, C = basis()
    check(H, K, C)
    check(*(trans(M, D) for M in (H, K, C)))
    q = 23
    residues = {j * j % q for j in range(1, q)}
    opposite = negate(H, D)
    table = [C] + [H if j in residues else opposite for j in range(1, q)]
    return [sum(table[(y - x) % q][i] << (y * D) for y in range(q))
            for x in range(q) for i in range(D)]


def audit(M):
    assert len(M) == 1564 and all(w.bit_count() == 782 for w in M)
    out = Counter()
    for x, y in combinations(M, 2):
        a, b = (x & y).bit_count(), 1564 - (x | y).bit_count()
        assert a == b <= 391
        out[a] += 1
    assert max(out) == 391 and sum(out.values()) == 1564 * 1563 // 2
    return dict(sorted(out.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    import sys
    from pathlib import Path
    compare_lean(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / '03_完整工程' / 'BookBipSeventeen.lean')
    M = construct()
    print("The order-68 multiplier satisfies all identities in both directions.")
    print("Common neighbours in either colour, counted over unordered pairs")
    print("Rows   ", audit(M))
    print("Columns", audit(trans(M, len(M))))
    print("Verified b(K_{2,392}) >= 1565.")
