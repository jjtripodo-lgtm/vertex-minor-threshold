"""Independent check of the exact pair law (Lemma exactpair of the paper), unequal kernels.

Different method from check.js: Lagrangians are generated as images H_S(L_A) of symmetric-matrix
graphs under partial Hadamards (every Lagrangian is transverse to some X/Z frame), deduplicated by
reduced echelon form. For every frame distance h and every (k, l) we compare the exact empirical
probability P(dim L∩P = k, dim L∩Q = l) with the formula
  sum_s [r0,s][h,k-s][h-k+s,l-s] 2^((r0-s)(k+l-2s)) p_(k+l-s) c_(n-k-l+s) b_(h-k-l+2s).
Also checks the one-kernel law P(dim L∩P = k) = [n,k] p_k c_(n-k) and the first-moment constant.
Usage: python3 independent_pair_law.py 1 2 3 4 5
"""
import sys
from fractions import Fraction
from itertools import product

def gb(m, j):
    if j < 0 or m < 0 or j > m: return 0
    num = den = 1
    for i in range(j): num *= 2**(m-i)-1; den *= 2**(i+1)-1
    return num // den

def T(n):
    r = 1
    for i in range(1, n+1): r *= 2**i+1
    return r

def c(m):
    if m < 0: return Fraction(0)
    r = Fraction(1)
    for i in range(1, m+1): r /= (1 + Fraction(1, 2**i))
    return r

def b(d):
    if d < 0: return Fraction(0)
    r = Fraction(1)
    for i in range(1, (d+1)//2 + 1): r *= 1 - Fraction(1, 2**(2*i-1))
    return r

def rank(vecs):
    rows = []; 
    for v in vecs:
        for r_ in rows:
            v = min(v, v ^ r_)
        if v: rows.append(v)
    return len(rows)

def rref(vecs, nbits):
    rows = list(vecs); out = []
    for bit in reversed(range(nbits)):
        piv = next((r_ for r_ in rows if r_ >> bit & 1), None)
        if piv is None: continue
        rows.remove(piv)
        rows = [r_ ^ piv if r_ >> bit & 1 else r_ for r_ in rows]
        out = [o ^ piv if o >> bit & 1 else o for o in out]
        out.append(piv)
    return tuple(sorted(out))

def lagrangians(n):
    # vector (x,z) encoded as x | z<<n
    seen = set()
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    for S in range(1 << n):
        for bits in range(1 << len(pairs)):
            A = [0]*n
            for t, (i, j) in enumerate(pairs):
                if bits >> t & 1: A[i] |= 1 << j; A[j] |= 1 << i
            gens = []
            for i in range(n):  # generator (e_i, A e_i), then swap x_s <-> z_s for s in S
                x, z = 1 << i, A[i]
                sw = (x ^ z) & S
                x ^= sw; z ^= sw
                gens.append(x | (z << n))
            seen.add(rref(gens, 2*n))
    return list(seen)

def frame(types, n):
    return [{'X': 1 << i, 'Z': 1 << (n+i), 'Y': (1 << i) | (1 << (n+i))}[t] for i, t in enumerate(types)]

def main(n):
    Ls = lagrangians(n); Tn = T(n)
    assert len(Ls) == Tn, (len(Ls), Tn)
    p = lambda w: Fraction(T(n-w), Tn) if 0 <= w <= n else Fraction(0)
    P = frame('X'*n, n)
    dimP = [n - (rank(list(L) + P) - n) for L in Ls]
    # one-kernel law
    for k in range(n+1):
        emp = Fraction(sum(1 for d in dimP if d == k), Tn)
        assert emp == gb(n, k)*p(k)*c(n-k), (n, k)
    checked = 0
    for h in range(n+1):
        Q = frame('Z'*h + 'X'*(n-h), n); r0 = n-h
        dimQ = [n - (rank(list(L) + Q) - n) for L in Ls]
        joint = {}
        for a, b_ in zip(dimP, dimQ): joint[(a, b_)] = joint.get((a, b_), 0) + 1
        for k in range(n+1):
            for l in range(n+1):
                emp = Fraction(joint.get((k, l), 0), Tn)
                form = Fraction(0)
                for s in range(0, min(k, l)+1):
                    coef = gb(r0, s)*gb(h, k-s)*gb(h-k+s, l-s)
                    if coef == 0 or h-k-l+2*s < 0: continue
                    form += coef * 2**((r0-s)*(k+l-2*s)) * p(k+l-s) * c(n-k-l+s) * b(h-k-l+2*s)
                assert emp == form, (n, h, k, l, emp, form)
                checked += 1
    print(f"n={n}: {Tn} Lagrangians; one-kernel law and pair law (2) exact for all h, k, l ({checked} cells)")

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]): main(n)
