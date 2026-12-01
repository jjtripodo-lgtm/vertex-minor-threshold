"""Exact pair law over F_p (qudit stabilizer states; Section qudit of the paper).

Lagrangians of F_p^{2n} with omega((x,z),(x',z')) = x.z' - z.x'; product frames choose one of the p+1
lines of F_p^2 at each site. Tests, for P = X^n and Q = Z^h X^(n-h):
  P(dim L∩P=k, dim L∩Q=l) = sum_s [r0,s][h,k-s][h-k+s,l-s] p^((r0-s)(k+l-2s)) p_(k+l-s) c_(n-k-l+s) b_(h-k-l+2s)
with T_m = prod_{i=1}^m (p^i+1), p_w = T_(n-w)/T_n, c_m = p^(m(m+1)/2)/T_m,
b_d = prod_{i=1}^{ceil(d/2)} (1 - p^(1-2i)) (nonsingular uniform symmetric d x d over F_p).
Also the one-kernel law, and a second frame pair using a 'Y'-type line (1,1) at the differing sites.
Usage: python3 qudit_pair_law.py P n [n ...]   e.g.  python3 qudit_pair_law.py 3 1 2 3
"""
import sys
from fractions import Fraction
from itertools import product

def gbp(p, m, j):
    if j < 0 or m < 0 or j > m: return 0
    num = den = 1
    for i in range(j): num *= p**(m-i)-1; den *= p**(i+1)-1
    return num // den

def T(p, m):
    r = 1
    for i in range(1, m+1): r *= p**i + 1
    return r

def rref(rows, p):
    rows = [list(r) for r in rows]; out = []; ncol = len(rows[0]) if rows else 0; piv_row = 0
    for c in range(ncol):
        pr = next((i for i in range(piv_row, len(rows)) if rows[i][c] % p), None)
        if pr is None: continue
        rows[piv_row], rows[pr] = rows[pr], rows[piv_row]
        inv = pow(rows[piv_row][c], p-2, p)
        rows[piv_row] = [(v*inv) % p for v in rows[piv_row]]
        for i in range(len(rows)):
            if i != piv_row and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f*b) % p for a, b in zip(rows[i], rows[piv_row])]
        piv_row += 1
    return tuple(tuple(r) for r in rows[:piv_row])

def rank(rows, p): return len(rref(rows, p)) if rows else 0

def lagrangians(p, n):
    seen = set()
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    for S in range(1 << n):
        for vals in product(range(p), repeat=len(pairs)):
            A = [[0]*n for _ in range(n)]
            for (i, j), v in zip(pairs, vals): A[i][j] = A[j][i] = v
            gens = []
            for i in range(n):
                x = [1 if t == i else 0 for t in range(n)]; z = [A[t][i] for t in range(n)]
                for s_ in range(n):
                    if S >> s_ & 1: x[s_], z[s_] = (-z[s_]) % p, x[s_]   # symplectic quarter turn
                gens.append(tuple(x + z))
            seen.add(rref(gens, p))
    return list(seen)

def frame(lines, n):
    vecs = []
    for i, (a, b) in enumerate(lines):
        v = [0]*(2*n); v[i] = a; v[n+i] = b; vecs.append(tuple(v))
    return vecs

def main(p, n):
    Ls = lagrangians(p, n); Tn = T(p, n)
    assert len(Ls) == Tn, (len(Ls), Tn)
    pw = lambda w: Fraction(T(p, n-w), Tn) if 0 <= w <= n else Fraction(0)
    c = lambda m: Fraction(0) if m < 0 else Fraction(p**(m*(m+1)//2), T(p, m))
    def b(d):
        if d < 0: return Fraction(0)
        r = Fraction(1)
        for i in range(1, (d+1)//2 + 1): r *= 1 - Fraction(1, p**(2*i-1))
        return r
    P = frame([(1, 0)]*n, n)
    dimP = [n - (rank(list(L) + P, p) - n) for L in Ls]
    for k in range(n+1):
        assert Fraction(sum(1 for d in dimP if d == k), Tn) == gbp(p, n, k)*pw(k)*c(n-k), (p, n, k)
    cells = 0
    for other in ((0, 1), (1, 1)):
        for h in range(n+1):
            Q = frame([other]*h + [(1, 0)]*(n-h), n); r0 = n-h
            dimQ = [n - (rank(list(L) + Q, p) - n) for L in Ls]
            joint = {}
            for a_, b_ in zip(dimP, dimQ): joint[(a_, b_)] = joint.get((a_, b_), 0) + 1
            for k in range(n+1):
                for l in range(n+1):
                    emp = Fraction(joint.get((k, l), 0), Tn)
                    form = Fraction(0)
                    for s in range(min(k, l)+1):
                        coef = gbp(p, r0, s)*gbp(p, h, k-s)*gbp(p, h-k+s, l-s)
                        if coef == 0 or h-k-l+2*s < 0: continue
                        form += coef * Fraction(p)**((r0-s)*(k+l-2*s)) * pw(k+l-s) * c(n-k-l+s) * b(h-k-l+2*s)
                    assert emp == form, (p, n, other, h, k, l, emp, form)
                    cells += 1
    print(f"p={p} n={n}: {Tn} Lagrangians; one-kernel law and pair law exact ({cells} cells, two frame-pair types)")

if __name__ == '__main__':
    p = int(sys.argv[1])
    for n in map(int, sys.argv[2:]): main(p, n)
