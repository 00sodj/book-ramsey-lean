"""Standard-library audit of the 52-coordinate multiplier and n=378.

Python 3.10+. A set bit represents a minus sign. Do not pass -O.
"""
from collections import Counter
from itertools import combinations

WORDS = (0x27587, 0x132b2b, 0x2f4e432, 0x36c15c9)
L = 26
D = 52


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


def construct():
    H, K, C = basis()
    check(H, K, C)
    check(*(trans(M, D) for M in (H, K, C)))
    q = 29
    m = (H, K, negate(H, D), negate(K, D))
    table = {pow(2, t, q): m[t % 4] for t in range(q - 1)}
    assert len(table) == q - 1
    table[0] = C
    return [sum(table[(x + y) % q][i] << (y * D) for y in range(q))
            for x in range(q) for i in range(D)]


def audit(M):
    assert len(M) == 1508 and all(w.bit_count() == 754 for w in M)
    out = Counter()
    for x, y in combinations(M, 2):
        a, b = (x & y).bit_count(), 1508 - (x | y).bit_count()
        assert a == b <= 377
        out[a] += 1
    assert max(out) == 377 and sum(out.values()) == 1508 * 1507 // 2
    return dict(sorted(out.items()))


def compare_lean():
    import re
    from pathlib import Path
    src = (Path(__file__).resolve().parents[1] / '03_完整工程' / 'BookBipThirteen.lean').read_text(encoding='utf-8-sig')
    words = [int(x, 16) for x in re.findall(r"^def (?:a|b|c|atw|btw|ctw) := unpack (0x[a-f0-9]+)", src, re.M)]
    data = list(basis())
    data += [trans(x, D) for x in data]
    assert len(words) == len(data) == 6
    for M, w in zip(data, words, strict=True):
        assert w == sum(((r >> j) & 1) << (8*(D*i+j)) for i, r in enumerate(M) for j in range(D))
    print("All six packed 52 x 52 tables agree with the Lean source.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    compare_lean()
    M = construct()
    print("The order-52 multiplier satisfies all identities in both directions.")
    print("Common neighbours in either colour, counted over unordered pairs")
    print("Rows   ", audit(M))
    print("Columns", audit(trans(M, len(M))))
    print("Verified b(K_{2,378}) >= 1509.")
