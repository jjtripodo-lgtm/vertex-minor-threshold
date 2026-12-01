"""Independent small-n checks for the vertex-minor paper."""
import itertools, sys
from fractions import Fraction
import numpy as np

def pc(x): return bin(x).count('1')

def gb(m, j):  # binary Gaussian binomial
    if j < 0 or j > m: return 0
    num = den = 1
    for i in range(j):
        num *= (2**(m-i) - 1); den *= (2**(i+1) - 1)
    return num // den

def T(n):
    r = 1
    for i in range(1, n+1): r *= (2**i + 1)
    return r

def span(vecs):
    s = {0}
    for v in vecs:
        s |= {w ^ v for w in s}
    return frozenset(s)

def sympl(a, b, n):
    M = (1 << n) - 1
    ax, az = a & M, a >> n
    bx, bz = b & M, b >> n
    return (pc(ax & bz) + pc(az & bx)) & 1

def basis(S):
    # greedy basis of a subspace given as set
    B = []; cur = {0}
    for v in sorted(S):
        if v not in cur:
            B.append(v); cur |= {w ^ v for w in cur}
    return B

def all_lagrangians(n):
    Z = span([(1 << (n+i)) for i in range(n)])
    seen = {Z}; frontier = [Z]; adj = {}
    allv = range(1, 1 << (2*n))
    while frontier:
        nf = []
        for L in frontier:
            B = basis(L); nbrs = set()
            # hyperplanes of L: kernels of nonzero functionals on L
            for f in range(1, 1 << n):
                H = span([B[i] for i in range(n) if not (f >> i) & 1] +
                         [B[i] ^ B[j] for i in range(n) for j in range(i+1, n) if (f >> i) & 1 and (f >> j) & 1])
                # H is index-2 subgroup (kernel of f)
                Hb = basis(H)
                # vectors orthogonal to H, not in L
                cands = [v for v in allv if v not in L and all(sympl(v, h, n) == 0 for h in Hb)]
                for v in cands:
                    M = span(Hb + [v])
                    nbrs.add(M)
            adj[L] = nbrs
            for M in nbrs:
                if M not in seen:
                    seen.add(M); nf.append(M)
        frontier = nf
    return list(seen), adj, Z

def product_lagrangian(types, n):
    # types: tuple over coords of 'X','Y','Z'
    vs = []
    for i, t in enumerate(types):
        x = 1 << i; z = 1 << (n + i)
        vs.append({'X': x, 'Z': z, 'Y': x | z}[t])
    return span(vs)

def dimof(S): return len(S).bit_length() - 1

def main(n):
    Ls, adj, Z = all_lagrangians(n)
    assert len(Ls) == T(n), (len(Ls), T(n))
    print(f"n={n}: #Lagrangians={len(Ls)} = T_n OK")
    idx = {L: i for i, L in enumerate(Ls)}
    deg = {len(adj[L]) for L in Ls}
    assert deg == {2*(2**n - 1)}, deg
    A = np.zeros((len(Ls), len(Ls)))
    for L in Ls:
        for M in adj[L]: A[idx[L], idx[M]] = 1
    ev = np.round(np.linalg.eigvalsh(A)).astype(int)
    vals = sorted(set(ev), reverse=True)
    theta = [2**(n-j+1) - 2**j - 1 for j in range(n+1)]
    print("  DP eigenvalues", vals, "predicted theta_j", theta)
    assert set(vals) <= set(theta)
    prods = [product_lagrangian(t, n) for t in itertools.product('XYZ', repeat=n)]
    # F and variance
    F = [max(dimof(L & P) for P in prods) for L in Ls]
    mF = Fraction(sum(F), len(F)); vF = Fraction(sum(f*f for f in F), len(F)) - mF**2
    E = [L for L in Ls if len(L & Z) == 1]
    assert len(E) == 2**(n*(n+1)//2)
    FE = [F[idx[L]] for L in E]
    mE = Fraction(sum(FE), len(FE)); vE = Fraction(sum(f*f for f in FE), len(FE)) - mE**2
    print(f"  Var F (uniform L) = {float(vF):.4f} <= {(2**n-1)/(2**n+1):.4f}; Var F|E = {float(vE):.4f} <= 3")
    assert vF <= Fraction(2**n-1, 2**n+1) and vE <= 3
    # Lipschitz on DP edges
    assert all(abs(F[idx[L]] - F[idx[M]]) <= 1 for L in Ls for M in adj[L])
    # pair formula (6) and exact-k bound J_h
    Tn = T(n)
    p = lambda j: Fraction(T(n-j), Tn) if 0 <= j <= n else Fraction(0)
    P0 = product_lagrangian(('X',)*n, n)
    for h in range(n+1):
        Q = product_lagrangian(('Z',)*h + ('X',)*(n-h), n)
        r = n - h
        for k in range(0, n+1):
            emp = Fraction(sum(gb(dimof(L & P0), k) * gb(dimof(L & Q), k) for L in Ls), Tn)
            form = Fraction(0)
            for s in range(k+1):
                for t in range(s+1):
                    c = gb(r, s)*gb(h, k-s)*gb(s, t)*gb(n-k, k-t)
                    if c: form += c*2**((r-s)*(k-s))*2**((s-t)*(k-t))*p(2*k-t)
            assert emp == form, (n, h, k, emp, form)
            joint = Fraction(sum(1 for L in Ls if dimof(L & P0) == k and dimof(L & Q) == k), Tn)
            J = sum((gb(r, s)*gb(h, k-s)*2**((r-s)*(k-s))*gb(n-k, k-s)*p(2*k-s) for s in range(k+1) if gb(r, s)*gb(h, k-s)*gb(n-k, k-s)), Fraction(0))
            assert joint <= J, (n, h, k, joint, J)
            # conditioned version
            jE = Fraction(sum(1 for L in E if dimof(L & P0) == k and dimof(L & Q) == k), len(E))
            assert jE <= 3*J
    print("  pair formula (6) exact for all h,k; exact-k joint <= J_h and conditioned <= 3 J_h: OK")
    # first moment E X_P = B(n,k) p_k
    for k in range(n+1):
        emp = Fraction(sum(gb(dimof(L & P0), k) for L in Ls), Tn)
        assert emp == gb(n, k)*p(k)
    print("  first moment E X_P = B(n,k)p_k: OK")

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]): main(n)
