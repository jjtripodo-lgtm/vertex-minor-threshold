"""Exact normalized second factorial moments from the exact pair laws (no enumeration).
model 'pauli': uniform Lagrangian, all 3^n Pauli frames (law of a(G(n,1/2)) up to the graph patch).
model 'sym'  : uniform Lagrangian, 2^n X/Z frames (max principal corank of uniform symmetric matrix).
model 'alt'  : uniform maximal singular subspace of O+(2n,2), 2^n X/Z frames (max principal corank of
               the adjacency matrix of G(n,1/2), up to the patch).
Prints lambda_k, Delta_k and E[Y_k(Y_k-1)]/lambda_k^2 at k = j-1, j, j+1 (j nearest the root r).
Usage: python3 moment_ratio.py 40 80 160 320
"""
import sys, math
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def gb(m, j):
    if j < 0 or m < 0 or j > m: return 0
    num = den = 1
    for i in range(j): num *= 2**(m-i)-1; den *= 2**(i+1)-1
    return num // den

def model(name, n):
    if name == 'alt':
        cnt = lambda m: math.prod(2**i+1 for i in range(m))
        cpatch = lambda m: Fraction(0) if m < 0 else Fraction(2**(m*(m-1)//2), cnt(m))
        def bnon(d):
            if d < 0 or d % 2: return Fraction(0)
            return math.prod((1-Fraction(1, 2**(2*i-1)) for i in range(1, d//2+1)), start=Fraction(1))
    else:
        cnt = lambda m: math.prod(2**i+1 for i in range(1, m+1))
        cpatch = lambda m: Fraction(0) if m < 0 else Fraction(2**(m*(m+1)//2), cnt(m))
        def bnon(d):
            if d < 0: return Fraction(0)
            return math.prod((1-Fraction(1, 2**(2*i-1)) for i in range(1, (d+1)//2+1)), start=Fraction(1))
    q = 3 if name == 'pauli' else 2
    Tn = cnt(n)
    p = lambda w: Fraction(cnt(n-w), Tn) if 0 <= w <= n else Fraction(0)
    return q, p, cpatch, bnon

def stats(name, n, k):
    q, p, cpatch, bnon = model(name, n)
    M = q**n
    lam = M * gb(n, k) * p(k) * cpatch(n-k)
    off = Fraction(0)
    for h in range(1, n+1):
        r0 = n-h; J = Fraction(0)
        for s in range(0, k+1):
            coef = gb(r0, s)*gb(h, k-s)*gb(h-k+s, k-s)
            if coef == 0 or h-2*k+2*s < 0: continue
            J += coef * 2**((r0-s)*(2*k-2*s)) * p(2*k-s) * cpatch(n-2*k+s) * bnon(h-2*k+2*s)
        off += M * math.comb(n, h) * (q-1)**h * J
    return lam, off/lam**2

def root(name, n):
    if name == 'alt': return (1 + math.sqrt(8*n-7))/2         # r(r-1)/2 = n-1
    L = n*math.log2(3 if name == 'pauli' else 2)
    return (math.sqrt(1+8*L)-1)/2                              # r(r+1)/2 = n log2 q

def delta(name, n, k):
    if name == 'alt': return n-1-k*(k-1)/2
    return n*math.log2(3 if name == 'pauli' else 2) - k*(k+1)/2

if __name__ == '__main__':
    D = math.prod(1/(1-2**(-2*i)) for i in range(1, 60))
    print(f"D = {D:.6f}")
    for name in ('pauli', 'sym', 'alt'):
        for n in map(int, sys.argv[1:]):
            r = root(name, n); j = round(r)
            row = [f"{name:5s} n={n:4d} r={r:7.3f} j={j:3d}"]
            for k in (j-1, j, j+1):
                lam, ratio = stats(name, n, k)
                row.append(f"k={k}: lam={float(lam):.3e} lam/(D2^Delta)={float(lam)/(D*2**delta(name,n,k)):.4f} E[Y(Y-1)]/lam^2={float(ratio):.4f}")
            print("  ".join(row), flush=True)
