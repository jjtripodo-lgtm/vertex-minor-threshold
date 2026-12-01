"""Exact normalized moments from the F_p pair law (no enumeration).
All (p+1)^n product frames; frames at distance h: binom(n,h) p^h from a given one.
Prints lambda_k/(D_p p^Delta_k) and E[Y_k(Y_k-1)]/lambda_k^2 at k = j-1, j, j+1,
with r(r+1)/2 = n log_p(p+1), j nearest r, D_p = prod (1-p^{-2i})^{-1}.
Usage: python3 qudit_moment_ratio.py P n [n ...]
"""
import sys, math
from fractions import Fraction
from functools import lru_cache

def run(p, n):
    @lru_cache(None)
    def gb(m, j):
        if j < 0 or m < 0 or j > m: return 0
        num = den = 1
        for i in range(j): num *= p**(m-i)-1; den *= p**(i+1)-1
        return num // den
    T = lambda m: math.prod(p**i+1 for i in range(1, m+1))
    Tn = T(n)
    pw = lambda w: Fraction(T(n-w), Tn) if 0 <= w <= n else Fraction(0)
    c = lambda m: Fraction(0) if m < 0 else Fraction(p**(m*(m+1)//2), T(m))
    b = lambda d: Fraction(0) if d < 0 else math.prod((1-Fraction(1, p**(2*i-1)) for i in range(1, (d+1)//2+1)), start=Fraction(1))
    M = (p+1)**n
    L = n*math.log(p+1, p); r = (math.sqrt(1+8*L)-1)/2; j = round(r)
    D = math.prod(1/(1-p**(-2*i)) for i in range(1, 60))
    out = [f"p={p} n={n:4d} r={r:7.3f} j={j:3d}"]
    for k in (j-1, j, j+1):
        lam = M*gb(n, k)*pw(k)*c(n-k)
        off = Fraction(0)
        for h in range(1, n+1):
            r0 = n-h; J = Fraction(0)
            for s in range(k+1):
                coef = gb(r0, s)*gb(h, k-s)*gb(h-k+s, k-s)
                if coef == 0 or h-2*k+2*s < 0: continue
                J += coef * Fraction(p)**((r0-s)*(2*k-2*s)) * pw(2*k-s) * c(n-2*k+s) * b(h-2*k+2*s)
            off += math.comb(n, h) * p**h * J
        off *= M
        delta = L - k*(k+1)/2
        out.append(f"k={k}: lam={float(lam):.3e} lam/(D p^Delta)={float(lam)/(D*p**delta):.4f} E[Y(Y-1)]/lam^2={float(off/lam**2):.4f}")
    print("  ".join(out), flush=True)

if __name__ == '__main__':
    p = int(sys.argv[1])
    for n in map(int, sys.argv[2:]): run(p, n)
