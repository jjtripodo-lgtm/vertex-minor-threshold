# Vertex-minor threshold: algebraic core in Lean

Arithmetic core of the paper *Two-point concentration for edgeless vertex-minors of random
graphs*. Module names match Appendix B of the paper.

Standalone Lake project, **no Mathlib**, toolchain `v4.31.0-rc1`. Build: `lake build`.
Axiom audit: `lake env lean AxiomAudit.lean` (output in `audit_output.txt`).
Only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit` or new axioms.

## What is proved

| Module | Statement | Role in the proof |
| --- | --- | --- |
| `Exponents` | exact integer identities for the first-moment exponent, `p_{2k}/p_k^2`, the C-count `-s(h-k+s)` and D-count `sk - t(t-1)/2` exponents; `f2 = 2 s(2k-h) - (3s^2-s)` with the three range bounds: decreasing and left-end value for `2h ≤ k`, `12 f2 ≤ (3k+1)^2` for `k < 2h`, linear decay for `h ≥ 3k` | second-moment pair count |
| `Exponents` | dual-polar gap arithmetic `γ = (2^n+1)/(2^{n+1}-2) > 1/2` | Poincaré step (spectrum itself cited) |
| `Gaussian` | `2^{j(m-j)} ≤ [m,j]_2 ≤ 4 · 2^{j(m-j)}` for `j ≤ m`, via exact `[m,j] D_j ≤ N_j 2^{j(m-j)}` and `∏(1-2^{-i}) ≥ 1/4`; q-Pascal agrees with the product formula for `m ≤ 8` | estimate (4) |
| `Constants` | `∏_{i ≤ n} (2^i+1) ≤ 3 · 2^{n(n+1)/2}`, i.e. `P(L ∩ Z = 0) ≥ 1/3` | graph patch |
| `TwoPoint` | exponent steps of the two-point proof (Prop. `prop:fm` and Thm `corank`(b)): close-range constraint `2s ≥ 2k-h`; step loss `≥ 3k/2+2`; `4 f2(s) ≤ v(v+2)` on the whole close range (`v = 2k-h`); loss identity `4k(k+1) - v(v+2) = 4kh - h²+2h` and bound `≥ 7kh/2`; threshold factorization `r(r+1)-k(k+1) = (r-k)(r+k+1)`; orthogonal versions (`f2o = f2 - 2s`, diagonal `k(k-1)`, `4 f2o ≤ v(v-2)`, loss `≥ 7kh/2 - 4h`, `r(r-1)-k(k-1) = (r-k)(r+k-1)`) | two-point second moment, symplectic and adjacency-matrix models |
| `GaussProduct` | second q-Pascal rule; `[m,j] ∏_{i≤j}(2^i-1) = ∏_{i<j}(2^{m-i}-1)` for **all** `m, j`; `2^j [m,j] ≤ [m+1,j]` and `[a,j] 2^{bj} ≤ [a+b,j]` | product formulas behind every count |
| `Relaxed` | Lemma `relaxed` and Lemma `orthrelaxed` in full, cross-multiplied in `Nat` (with `c·b ≤ 1` dropped as in the proof): the counts of `C` (`16 · 2^{-s(h-k+s)}`) and `D`, `[n-k,k-s]/[n-k,k] ≤ 4·2^{-s(n-3k+s)}`, `p_{2k-s}/p_{2k} ≤ 3·2^{s(n-2k)+s(s+1)/2}` (and `s(s-1)/2` for `p'`), the factor inequalities `(a-1)(b+1) ≤ (b-1)(a+1)` and `(a-1)(b+2) ≤ (b-1)(a+2)`, `[n-k,k] p_{2k} ≤ [n,k] p_k²` (and for `p'`), and the assembled `t_h(s) ≤ 192 μ² 2^{f_h(s)}`, `t'_h(s) ≤ 192 μ'² 2^{f_h(s)-s}`, `t_h(0) ≤ [n,k][n-k,k]p_{2k} ≤ μ²`; the `D`-count factor vanishes for `h + 2s < 2k`; Lemma `first`: `μ_k ≤ 4·2^{-k(k+1)/2}` | two-point second moment, both models |
| `Patch` | `∏_{i≤n}(1+2^{-i}) ≤ (135/56)(1-2^{-n})` for `n ≥ 3`, hence `≤ 5/2` and `c'_m = 2^{m(m-1)/2}/N_m ≥ 1/5` | orthogonal patch `P(𝒜|𝓔') ≤ 5 P(𝒜)` |
| `Constants` | closed form of the MacWilliams recurrence for nonsingular symmetric binary matrices and `b_h ≥ 5/12` for every `h` | non-overcounting lower expectation |

## Companion Mathlib project

The linear-algebra, frame-counting and finite-probability steps are in
`../vertex-minor-threshold-mathlib` (Mathlib pinned at `0ed37c9`): Lemma `lip`, the support constraint `h ≥ k+l-2s` of the exact pair
law, equation `(nullity)`, the frame-pair counts `N_h`, Euler's identity in finite form, and the
Chebyshev / variance-identity / variance-clipping / graph-patch steps.

## What is not in Lean

The subspace counts of `C`, `D` and the completion step in the exact pair laws (these need the
number of `j`-subspaces of `𝔽_q^m` and the transitivity of `Sp(2m)`, `O⁺(2m)` on pairs of
maximal isotropic subspaces), Proposition `identity` (Bouchet; Goodenough–Sales), the
dual-polar spectrum (Lee–Tanaka, SIGMA 14 (2018) 009) and the Poincaré inequality, the
MacWilliams recurrence's combinatorial derivation and the alternating count `b'_d`, the quantum
corollaries, and every asymptotic step (including the limit in Euler's identity). These are
covered by the written proofs and exact enumeration (`n ≤ 4` for all Lagrangians, `n ≤ 6` for
the vertex-minor identity, `h ≤ 5` for the recurrence values `1, 4, 28, 448, 13888`) in the
check programs of this repository.
