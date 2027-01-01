"""Rebuild and check the 308 point construction. Only the Python 3.10+ standard library is needed."""
from collections import Counter
from pathlib import Path
import re
import sys

X = (3, 7, 13, 10)
Y = (14, 0, 8, 15)
W = ((0, 1, 1, 1), (-1, 0, 1, -1), (-1, -1, 0, 1), (-1, 1, -1, 0))
N = 308


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def walsh(label, x):
    return (-1) ** (label & x).bit_count()


def paley19():
    sq = {x * x % 19 for x in range(1, 19)}
    return [[1] * 20] + [[1] + [1 if (x-y) % 19 in sq else -1
                                for y in range(19)] for x in range(19)]


def group(v, k):
    return 2 * ((v + k) % 9) + v // 9


def label(seq, i):
    return 2 * sum(v // 9 == seq[i] // 9 for v in seq[:i])


def build():
    arcs = {}
    for k in range(9):
        for i, u in enumerate(X):
            for j, v in enumerate(Y):
                if i == j:
                    continue
                a, b = group(u, k), group(v, k)
                check(a != b and (a, b) not in arcs and (b, a) not in arcs, "overlap")
                arcs[a, b] = (8 + label(X, i), 12 + label(Y, j), W[i][j])
    check(len(arcs) == 108, "arc count")
    T = {}
    for a in range(18):
        unused = [b for b in range(18) if (a, b) not in arcs and (b, a) not in arcs]
        check(len(unused) == 6 and a in unused, "rank one links")
        unused.sort(key=lambda b: ((b // 2 - a // 2) % 9, b % 2))
        for r, b in enumerate(unused, 1):
            T[a, b] = r
    P = paley19()
    D = [walsh(7, x) for x in range(16)]
    U = [P[1 + a // 2 + 9 * (a % 2)] for a in range(18)]
    V = P[19]

    def entry(a, b, x, y):
        if (a, b) in T:
            return -walsh(T[a, b], x) * walsh(T[b, a], y)
        if (a, b) not in arcs:
            a, b, x, y = b, a, y, x
        p, q, c = arcs[a, b]
        # H2 acting on two signs selects the first or second of two Walsh rows.
        s = walsh(q, y)
        r = int(s != walsh(q + 1, y))
        return c * s * walsh(p + r, x)

    matrix = [[entry(a, b, x, y) for b in range(18) for y in range(16)] +
              [D[x] * sign for sign in U[a]] for a in range(18) for x in range(16)]
    for y in range(20):
        matrix.append([U[a][y] * val for a in range(18) for val in D] +
                      [-V[y] * val for val in V])
    for i in range(288):
        for j in range(288):
            check(matrix[i][j] == matrix[(i+32) % 288][(j+32) % 288], "period")
    return matrix, D, U, V


def pack(row):
    return sum(int(x < 0) << (12 * i) for i, x in enumerate(row))


def lean_check(path, matrix, D, U, V):
    if path.is_dir():
        path = path / "BookGapGrid78.lean"
    text = path.read_text(encoding="utf-8").split("namespace Book.GapGrid78", 1)[1]
    words = {"G0": [row[:288] * 2 for row in matrix[:16]],
             "G1": [row[:288] * 2 for row in matrix[16:32]],
             "D": [D], "U": U, "V": [V],
             "Dt": zip(D), "Ut": zip(*U), "Vt": zip(V)}
    for name, rows in words.items():
        part = text.split("def " + name + " ", 1)[1].split("\n\n", 1)[0]
        codes = [int(i, 16) for i in re.findall(r"0x[0-9a-fA-F]+", part)]
        check(codes == [pack(row) for row in rows], "Lean " + name)
    for name, size in zip("abstcw", (18, 1, 16, 20, 288, 32)):
        mask = re.search(r"\bm" + name + r" := (0x[0-9a-fA-F]+)", text)
        check(mask and int(mask[1], 16) == pack([-1]*size), "Lean mask " + name)
    print("Lean data agree:", path)


def verify(matrix):
    check(len(matrix) == N, "size")
    pos, neg = [], []
    for i, row in enumerate(matrix):
        check(len(row) == N and set(row) == {-1, 1}, "entry")
        check(row[i] == -1 and sum(row) == 0, "diagonal or row sum")
        check(all(row[j] == matrix[j][i] for j in range(N)), "symmetry")
        pos.append({j for j, s in enumerate(row) if s == 1})
        neg.append({j for j, s in enumerate(row) if s == -1})
    gram, joint, red, blue = Counter(), Counter(), Counter(), Counter()
    for i in range(N):
        for j in range(i):
            plus = pos[i] & pos[j]
            minus = neg[i] & neg[j]
            dot = 2 * (len(plus) + len(minus)) - N
            check(dot <= 0 and len(plus) == len(minus) <= 77, "pair")
            gram[dot] += 1
            joint[len(plus)] += 1
            if matrix[i][j] < 0:
                red[len(minus - {i, j})] += 1
            else:
                blue[len(plus - {i, j})] += 1
    check(max(red) == 75 and max(blue) == 77, "pages")
    check(sum(gram.values()) == N*(N-1)//2, "pairs")
    print("pairs", sum(gram.values()))
    print("row products", dict(sorted(gram.items())))
    print("common neighbours of each colour, loops included", dict(sorted(joint.items())))
    print("red book pages", dict(sorted(red.items())))
    print("blue book pages", dict(sorted(blue.items())))


if __name__ == "__main__":
    data = build()
    verify(data[0])
    root = Path(__file__).resolve().parent
    project = Path(sys.argv[1]) if len(sys.argv)>1 else root.parent / "03_完整工程"
    lean_check(project, *data)
    direct = (project / 'BookGapRows78.lean').read_text(encoding="utf-8")
    codes = [int(i, 16) for i in re.findall(r"0x[0-9a-fA-F]+",direct)]
    check(codes==[pack([-1]*N)]+[pack(row) for row in data[0]], 'direct rows')
    strings = [''.join('+' if y == 1 else '-' for y in row) for row in data[0]]
    check((root/'gap78.txt').read_text(encoding="ascii").splitlines()==strings,'downloadable matrix')
    print("Both Lean inputs and all 308 text rows agree.")
