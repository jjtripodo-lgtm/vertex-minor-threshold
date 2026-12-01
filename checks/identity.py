"""Check a(G)=max alpha over LC orbit equals max_P dim(L_A cap P) = max_{S,d} nullity(A[S]+diag d), all graphs n<=N."""
import itertools, sys
from fractions import Fraction

def edges_to_adj(n, mask, pairs):
    adj = [0]*n
    for b, (i, j) in enumerate(pairs):
        if mask >> b & 1:
            adj[i] |= 1 << j; adj[j] |= 1 << i
    return tuple(adj)

def lc(adj, v):
    adj = list(adj); N = adj[v]
    for u in range(len(adj)):
        if N >> u & 1:
            adj[u] ^= N & ~(1 << u)
    return tuple(adj)

def alpha(adj):
    n = len(adj); best = 0
    def rec(cand, size):
        nonlocal best
        if size + bin(cand).count('1') <= best: return
        if cand == 0:
            best = max(best, size); return
        v = cand.bit_length() - 1
        rec(cand & ~(1 << v) & ~adj[v], size + 1)
        rec(cand & ~(1 << v), size)
    rec((1 << n) - 1, 0)
    return best

def nullity_rows(rows, ncols):
    rows = list(rows); rank = 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i] >> c & 1), None)
        if piv is None: continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> c & 1: rows[i] ^= rows[rank]
        rank += 1
    return ncols - rank

def maxP(adj):
    n = len(adj); best = 0
    for types in itertools.product(range(3), repeat=n):  # 0=Z,1=X,2=Y
        S = [i for i in range(n) if types[i]]
        if len(S) <= best: continue
        rows = []
        for a, i in enumerate(S):
            r = 0
            for b, j in enumerate(S):
                if adj[i] >> j & 1: r |= 1 << b
            if types[i] == 2: r |= 1 << a
            rows.append(r)
        best = max(best, nullity_rows(rows, len(S)))
    return best

def run(n):
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    seen = set(); norb = 0; dist = {}
    for mask in range(1 << len(pairs)):
        g = edges_to_adj(n, mask, pairs)
        if g in seen: continue
        orb = {g}; st = [g]
        while st:
            h = st.pop()
            for v in range(n):
                k = lc(h, v)
                if k not in orb: orb.add(k); st.append(k)
        seen |= orb; norb += 1
        a = max(alpha(h) for h in orb)
        # check maxP equal for a few members (all for small n)
        members = list(orb) if n <= 5 else list(orb)[:3]
        for h in members:
            m = maxP(h)
            assert m == a, (n, h, m, a)
        dist[a] = dist.get(a, 0) + len(orb)
    tot = 2**len(pairs)
    mean = Fraction(sum(a*c for a, c in dist.items()), tot)
    print(f"n={n}: {norb} labeled LC orbits; identity holds; distribution of a(G) {dict(sorted(dist.items()))}; E a = {float(mean):.4f}")

for n in map(int, sys.argv[1:]): run(n)

# b_h: nonsingular uniform symmetric h x h (free diagonal) probability vs recurrence
def b_rec(h):
    b = [Fraction(1), Fraction(1, 2)]
    for m in range(2, h+1):
        b.append(Fraction(1, 2)*b[m-1] + Fraction(1, 2)*(1 - Fraction(1, 2**(m-1)))*b[m-2])
    return b
br = b_rec(6)
for h in range(1, 6):
    cnt = 0; idx = [(i, j) for i in range(h) for j in range(i, h)]
    for mask in range(1 << len(idx)):
        rows = [0]*h
        for b, (i, j) in enumerate(idx):
            if mask >> b & 1:
                rows[i] |= 1 << j; rows[j] |= 1 << i
        if nullity_rows(rows, h) == 0: cnt += 1
    emp = Fraction(cnt, 1 << len(idx))
    closed = Fraction(1)
    for j in range(1, (h+1)//2 + 1): closed *= (1 - Fraction(1, 2**(2*j-1)))
    assert emp == br[h] == closed, (h, emp, br[h], closed)
print("b_h recurrence and closed form match exact counts for h<=5")
