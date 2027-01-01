"""Self-contained integer audit of the five-quartic construction."""
from collections import Counter
from pathlib import Path
import re
if not __debug__:
    raise SystemExit('Run without -O, as assertions perform the checks.')

P = 0x2e69f981464ab
Q = 0x13fa3173b0037

def f(w, a, j):
    return 1 - 2 * ((w >> (10 * (a % 5) + j % 10)) & 1)

def d(s, a, b):
    return sum(f(w, a, j) * f(w, b, j + s) for w in (P, Q) for j in range(10))

for a in range(5):
    for w in (P, Q):
        assert sum(f(w, a, j) + f(w, -a, j) for j in range(10)) == 0
    for b in range(5):
        W = int(a == b) - int(a == -b % 5)
        for s in range(10):
            bound = 40 * (s == 0) * W
            assert d(s, a, b) + d(s, -b, -a) == bound + (40 * (s == 0) - 8 * (s % 2)) * (a == b == 0)
print("All 250 small identities verified")
c = {pow(2, j, 61): pow(2, j, 5) for j in range(60)}
c[0] = 0
assert len(c) == 61
words = [[f(w, c[j % 61], j % 10) for j in range(610)] for w in (P, Q)]
assert all(sum(row) == 0 for row in words)
freq = Counter(sum(row[j] * row[(j + s) % 610] for row in words for j in range(610)) for s in range(1, 610))
assert freq == {-20: 60, -4: 5, 0: 544}
print(freq)
root = Path(__file__).resolve().parent.parent/'03_完整工程'
lean = (root/'BookPacked306.lean').read_text(encoding='utf-8')
for key,row in zip(('p306','q306'),words):
    w = sum((x<0) << (16*i) for i,x in enumerate(row+row))
    body, = [s for s in lean.splitlines() if s.startswith('private def '+key+' ')]
    assert int(re.search(r'0x[0-9a-fA-F]+',body)[0],16)==w
small = (root/'BookQuarticPair.lean').read_text(encoding='utf-8').lower()
assert all(hex(w) in small for w in (P,Q))
print('Both 610-position words and both small tables match the Lean proofs.')
