"""Orthogonal (alternating) analogue of the exact pair law (Lemma orthpair of the paper).

For an alternating (zero-diagonal symmetric) B, L_B={(x,Bx)} is a maximal totally singular subspace for
Q(x,z)=sum x_i z_i (hyperbolic quadric O+(2n,2)); X/Z product frames are maximal singular too.
Conjecture tested here: for L uniform among maximal singular subspaces and X/Z frames P,Q at distance h,
  P(dim L∩P=k, dim L∩Q=l) = sum_s [r0,s][h,k-s][h-k+s,l-s] 2^((r0-s)(k+l-2s)) p'_(k+l-s) c'_(n-k-l+s) b'_(h-k-l+2s)
with N_m=prod_{i=0}^{m-1}(2^i+1) (number of maximal singular subspaces), p'_w=N_(n-w)/N_n,
c'_m=2^(m(m-1)/2)/N_m (transversality to Z^m), b'_d = P(uniform alternating dxd nonsingular)
 = 0 for odd d, prod_{i=1}^{d/2}(1-2^-(2i-1)) for even d.
Usage: python3 orthogonal_pair_law.py 1 2 3 4 5 6
"""
import sys
from fractions import Fraction
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', 'two_point'))
from independent_pair_law import gb, rank, rref, frame

def N(m):
    r = 1
    for i in range(m): r *= 2**i + 1
    return r

def cp(m): return Fraction(0) if m < 0 else Fraction(2**(m*(m-1)//2), N(m))

def bp(d):
    if d < 0 or d % 2: return Fraction(0)
    r = Fraction(1)
    for i in range(1, d//2 + 1): r *= 1 - Fraction(1, 2**(2*i-1))
    return r

def singular_maximals(n):
    seen = set()
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    for S in range(1 << n):
        for bits in range(1 << len(pairs)):
            A = [0]*n
            for t, (i, j) in enumerate(pairs):
                if bits >> t & 1: A[i] |= 1 << j; A[j] |= 1 << i
            gens = []
            for i in range(n):
                x, z = 1 << i, A[i]
                sw = (x ^ z) & S; x ^= sw; z ^= sw
                gens.append(x | (z << n))
            seen.add(rref(gens, 2*n))
    return list(seen)

def main(n):
    Ls = singular_maximals(n); Nn = N(n)
    assert len(Ls) == Nn, (len(Ls), Nn)
    p = lambda w: Fraction(N(n-w), Nn) if 0 <= w <= n else Fraction(0)
    P = frame('X'*n, n)
    dimP = [n - (rank(list(L) + P) - n) for L in Ls]
    for k in range(n+1):
        emp = Fraction(sum(1 for d in dimP if d == k), Nn)
        assert emp == gb(n, k)*p(k)*cp(n-k), (n, k, emp)
    cells = 0
    for h in range(n+1):
        Q = frame('Z'*h + 'X'*(n-h), n); r0 = n-h
        dimQ = [n - (rank(list(L) + Q) - n) for L in Ls]
        joint = {}
        for a, b_ in zip(dimP, dimQ): joint[(a, b_)] = joint.get((a, b_), 0) + 1
        for k in range(n+1):
            for l in range(n+1):
                emp = Fraction(joint.get((k, l), 0), Nn)
                form = sum((gb(r0, s)*gb(h, k-s)*gb(h-k+s, l-s) * 2**((r0-s)*(k+l-2*s))
                            * p(k+l-s) * cp(n-k-l+s) * bp(h-k-l+2*s)
                            for s in range(min(k, l)+1) if h-k-l+2*s >= 0 and gb(r0, s)*gb(h, k-s)*gb(h-k+s, l-s)), Fraction(0))
                assert isinstance(form, Fraction)
                assert emp == form, (n, h, k, l, emp, form)
                cells += 1
    print(f"n={n}: {Nn} maximal singular subspaces; orthogonal one-kernel and pair laws exact ({cells} cells)")

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]): main(n)
