import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
/-!
# Euler's identity, finite form

`∏_{i≤N}(1-x^i) · ∏_{i≤N}(1+x^i) · ∏_{i≤N}(1-x^{2i-1}) = ∏_{i≤2N}(1-x^i)` in any commutative
ring; over a field (with the factors `1-x^i` nonzero) this is
`∏_{i≤N}(1+x^i) · ∏_{i≤N}(1-x^{2i-1}) = ∏_{N<i≤2N}(1-x^i)`, whose right side tends to `1`
for `|x| < 1`; that limit is Euler's `∏(1+x^i) = ∏(1-x^{2i-1})^{-1}`, used at `x = 1/2` and
`x = 1/ℓ` in Lemma `first` and Theorem `qudit`. The limit itself is not formalized.
-/
namespace VertexMinorMathlib

open Finset

theorem euler_finite {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    (∏ i ∈ range N, (1 - x ^ (i + 1))) * (∏ i ∈ range N, (1 + x ^ (i + 1)))
        * (∏ i ∈ range N, (1 - x ^ (2 * i + 1)))
      = ∏ i ∈ range (2 * N), (1 - x ^ (i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, prod_range_succ, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_succ, ← ih]
    ring

theorem euler_finite_field {K : Type*} [Field K] (x : K) (N : ℕ)
    (hx : ∀ i, 1 - x ^ (i + 1) ≠ 0) :
    (∏ i ∈ range N, (1 + x ^ (i + 1))) * (∏ i ∈ range N, (1 - x ^ (2 * i + 1)))
      = ∏ i ∈ Ico N (2 * N), (1 - x ^ (i + 1)) := by
  have h := euler_finite x N
  rw [← prod_range_mul_prod_Ico _ (by omega : N ≤ 2 * N), mul_assoc] at h
  have hne : (∏ i ∈ range N, (1 - x ^ (i + 1))) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hx i
  exact mul_left_cancel₀ hne h

end VertexMinorMathlib
