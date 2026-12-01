import VertexMinor.Exponents
/-!
# Exponent algebra for the two-point theorem

Integer identities and inequalities used in the proof of Proposition `prop:fm` of the paper,
for the symplectic models and for the orthogonal (adjacency-matrix) model.
Exponents are base 2 and doubled or quadrupled to stay in `Int`, as in `Exponents.lean`
(`f2 = 2 f_h`). Core Lean only (no Mathlib). This file checks arithmetic only: it does not
formalize the pair laws, the probabilities or the asymptotics.
-/
namespace VertexMinor

/-- Kernel constraint of the exact pair law with `k = l`: `h ≥ 2k - 2s`. -/
theorem close_constraint (k h s : Int) (hc : (k - s) + (k - s) ≤ h) : 2*k - h ≤ 2*s := by
  omega

/-- On the close range (`2h ≤ k`, `2s ≥ 2k - h`), each step of `f2` loses at least
`3k/2 + 2` (stated doubled). -/
theorem f2_step_close (k h s : Int) (hk : 2*h ≤ k) (hs : 2*k - h ≤ 2*s) :
    2 * (f2 k h (s + 1) - f2 k h s) ≤ -3*k - 4 := by
  have := f2_succ k h s; omega

/-- `4 f2` at the real left end `s = (2k-h)/2`, written with `v = 2k - h`. -/
theorem f2_real_left_end (k h v : Int) (hv : v = 2*k - h) :
    4 * v * (2*k - h) - (3 * v * v - 2 * v) = v * (v + 2) := by
  subst hv; grind

/-- For even `h`, the same at the integer point `u` with `2u = 2k - h`. -/
theorem f2_at_half (k h u : Int) (hu : 2*u = 2*k - h) : 4 * f2 k h u = (2*k - h) * (2*k - h + 2) := by
  unfold f2; grind

/-- On the whole close range the summand exponent is at most its value at the real left end:
`4 f2(s) ≤ v (v+2)` whenever `2s ≥ v = 2k - h ≥ 1`. -/
theorem f2_le_real_left_end (k h s : Int) (hv1 : 1 ≤ 2*k - h) (hs : 2*k - h ≤ 2*s) :
    4 * f2 k h s ≤ (2*k - h) * (2*k - h + 2) := by
  have h1 : 0 ≤ 2*s - (2*k - h) := by omega
  have h2 : 0 ≤ 6*s - (2*k - h) - 2 := by omega
  have hp := Int.mul_nonneg h1 h2
  unfold f2; grind

/-- Loss from the diagonal exponent `8e = 4k(k+1)`: `4k(k+1) - v(v+2) = 4kh - h^2 + 2h`. -/
theorem close_loss_identity (k h : Int) :
    4*k*(k+1) - (2*k - h) * (2*k - h + 2) = 4*k*h - h*h + 2*h := by grind

/-- The loss is at least `7kh/16` in the unscaled exponent: `2 (4kh - h^2 + 2h) ≥ 7kh`. -/
theorem close_loss_bound (k h : Int) (h0 : 0 ≤ h) (hk : 2*h ≤ k) :
    7*k*h ≤ 2 * (4*k*h - h*h + 2*h) := by
  have : (2*h)*h ≤ k*h := Int.mul_le_mul_of_nonneg_right hk h0
  have e1 : (2*h)*h = 2*(h*h) := by grind
  have e2 : 7*k*h = 7*(k*h) := by grind
  have e3 : 4*k*h = 4*(k*h) := by grind
  rw [e2, e3]; omega

/-- Threshold factorization (symplectic): `r(r+1) - k(k+1) = (r-k)(r+k+1)`,
i.e. `2Δ_k = (r-k)(r+k+1)` when `r(r+1)/2 = n log₂ q`. -/
theorem delta_factor (r k : Int) : r*(r+1) - k*(k+1) = (r - k)*(r + k + 1) := by grind

/-! ## Orthogonal model (maximal singular subspaces; adjacency matrices) -/

/-- Doubled orthogonal exponent `2 f°_h(s) = 2 f_h(s) - 2s`. -/
def f2o (k h s : Int) : Int := f2 k h s - 2 * s

theorem f2o_eq (k h s : Int) : f2o k h s = 2 * s * (2*k - h) - (3 * s^2 + s) := by
  unfold f2o f2; grind

/-- First-moment exponent: `2k(n-k) - (2kn - k(k+1)) = -k(k-1)`. -/
theorem mu_exponent_orth (n k : Int) :
    2 * (k * (n - k)) - (2 * k * n - k * (k + 1)) = -(k * (k - 1)) := by grind

/-- Diagonal value: `f2o k 0 k = k(k-1)`. -/
theorem f2o_diag (k : Int) : f2o k 0 k = k * (k - 1) := by unfold f2o f2; grind

theorem f2o_succ (k h s : Int) : f2o k h (s + 1) - f2o k h s = 2 * (2*k - h - 3*s - 2) := by
  unfold f2o f2; grind

/-- `f°_h ≤ f_h` for `s ≥ 0`, so the intermediate and distant estimates carry over. -/
theorem f2o_le_f2 (k h s : Int) (hs : 0 ≤ s) : f2o k h s ≤ f2 k h s := by unfold f2o; omega

/-- Close range: `4 f2o(s) ≤ v (v-2)` whenever `2s ≥ v = 2k - h`. -/
theorem f2o_le_real_left_end (k h s : Int) (hs : 2*k - h ≤ 2*s) (hv : 0 ≤ 2*k - h) :
    4 * f2o k h s ≤ (2*k - h) * (2*k - h - 2) := by
  have h1 : 0 ≤ 2*s - (2*k - h) := by omega
  have h2 : 0 ≤ 6*s - (2*k - h) + 2 := by omega
  have hp := Int.mul_nonneg h1 h2
  unfold f2o f2; grind

theorem close_loss_identity_orth (k h : Int) :
    4*k*(k-1) - (2*k - h) * (2*k - h - 2) = 4*k*h - h*h - 2*h := by grind

/-- The orthogonal loss is at least `7kh/16 - h/2`: `2 (4kh - h^2 - 2h) ≥ 7kh - 8h`. -/
theorem close_loss_bound_orth (k h : Int) (h0 : 0 ≤ h) (hk : 2*h ≤ k) :
    7*k*h - 8*h ≤ 2 * (4*k*h - h*h - 2*h) := by
  have : (2*h)*h ≤ k*h := Int.mul_le_mul_of_nonneg_right hk h0
  have e1 : (2*h)*h = 2*(h*h) := by grind
  have e2 : 7*k*h = 7*(k*h) := by grind
  have e3 : 4*k*h = 4*(k*h) := by grind
  rw [e2, e3]; omega

/-- Threshold factorization (orthogonal): `r(r-1) - k(k-1) = (r-k)(r+k-1)`. -/
theorem delta_factor_orth (r k : Int) : r*(r-1) - k*(k-1) = (r - k)*(r + k - 1) := by grind

end VertexMinor
