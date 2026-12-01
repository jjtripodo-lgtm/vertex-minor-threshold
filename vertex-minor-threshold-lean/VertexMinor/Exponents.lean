/-!
# Exponent algebra for the edgeless vertex-minor threshold

Integer identities and inequalities behind the Gaussian-binomial pair count
of the paper. Every logarithm is base 2, so a factor `2^e` is recorded
by its exponent `e`. Core Lean only (no Mathlib).
-/
namespace VertexMinor

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-- First moment: `log₂ B(n,k) + log₂ p_k ≈ k(n-k) - (kn - k(k-1)/2) = -k(k+1)/2`
(doubled to stay in `Int`). -/
theorem mu_exponent (n k : Int) :
    2 * (k * (n - k)) - (2 * k * n - k * (k - 1)) = -(k * (k + 1)) := by grind

/-- `log₂ (p_{2k} / p_k^2) ≈ k^2`, from `log₂ T_m ≈ m(m+1)/2` (doubled). -/
theorem p_ratio_exponent (n k : Int) :
    (n - 2*k) * (n - 2*k + 1) + n * (n + 1) - 2 * ((n - k) * (n - k + 1)) = 2 * k^2 := by grind

/-- `log₂ (B(n-k,k) / B(n,k)) ≈ -k^2`; with the previous lemma the baseline
`s = t = 0` pair term is `μ^2 (1 + o(1))`. -/
theorem baseline_B_exponent (n k : Int) : k * (n - 2*k) - k * (n - k) = -k^2 := by grind

/-- Number of `k`-subspaces `C ≤ P` with `dim (C ∩ Q) = s` (where `dim (P ∩ Q) = n - h`),
relative to `B(n,k)`: exponent `-s(h-k+s)`. -/
theorem c_count_exponent (n h k s : Int) :
    s * (n - h - s) + (k - s) * (h - k + s) + (n - h - s) * (k - s) - k * (n - k)
      = -(s * (h - k + s)) := by grind

/-- `D`-count times `p_{2k-t}`, relative to `B(n-k,k) p_{2k}`: exponent `sk - t(t-1)/2`
(doubled). The bracket `t(n-2k) + t(t+1)/2` is `log₂ (T_{n-2k+t}/T_{n-2k})`. -/
theorem d_count_exponent (n k s t : Int) :
    2 * (t * (s - t) + (k - t) * (n - 2*k + t) + (s - t) * (k - t) - k * (n - 2*k)
          + t * (n - 2*k)) + t * (t + 1)
      = 2 * s * k - t * (t - 1) := by grind

/-- The doubled pair exponent after the exact-kernel restriction `t = s`. -/
def f2 (k h s : Int) : Int := 2 * s * (2*k - h) - (3 * s^2 - s)

theorem f2_eq_sum (h k s : Int) :
    2 * (-(s * (h - k + s))) + (2 * s * k - s * (s - 1)) = f2 k h s := by
  unfold f2; grind

/-- Increment of the doubled exponent. -/
theorem f2_succ (k h s : Int) : f2 k h (s + 1) - f2 k h s = 2 * (2*k - h - 3*s - 1) := by
  unfold f2; grind

/-- Very close pairs (`2h ≤ k`): on the admissible range `s ≥ k-h` the exponent decreases. -/
theorem f2_decreasing_close (k h s : Int) (hk : 2*h ≤ k) (hs : k - h ≤ s) :
    f2 k h (s + 1) ≤ f2 k h s - 2 := by
  have := f2_succ k h s; omega

/-- Its value at the left end `s = k - h`: `k(k+1) - h(h+1)` (doubled exponent). -/
theorem f2_at_left_end (k h : Int) : f2 k h (k - h) = k * (k + 1) - h * (h + 1) := by
  unfold f2; grind

/-- On `s ≥ k - h` with `2h ≤ k`, the doubled exponent is at most its left-end value. -/
theorem f2_le_left_end (k h : Int) (hk : 2*h ≤ k) :
    ∀ d : Nat, f2 k h (k - h + d) ≤ k * (k + 1) - h * (h + 1)
  | 0 => by simp [f2_at_left_end]
  | d + 1 => by
      have ih := f2_le_left_end k h hk d
      have step := f2_decreasing_close k h (k - h + d) hk (by omega)
      have : k - h + ((d + 1 : Nat) : Int) = k - h + d + 1 := by omega
      rw [this]; omega

/-- Completing the square: `12 · f2 ≤ (4k - 2h + 1)^2` for every `s`. -/
theorem f2_square_bound (k h s : Int) : 12 * f2 k h s ≤ (4*k - 2*h + 1)^2 := by
  have hsq := sq_nonneg' (4*k - 2*h + 1 - 6*s)
  unfold f2; grind

/-- Intermediate pairs (`k < 2h`, `s ≥ 0`): `24 · f ≤ (3k+1)^2`, i.e. `f ≤ (3k/2 + 1/2)^2 / 6`. -/
theorem f2_intermediate (k h s : Int) (hk : 0 ≤ k) (hh : k < 2*h) (hs : 0 ≤ s) :
    12 * f2 k h s ≤ (3*k + 1)^2 := by
  by_cases ha : 0 ≤ 4*k - 2*h + 1
  · have h1 := f2_square_bound k h s
    have hle : 4*k - 2*h + 1 ≤ 3*k + 1 := by omega
    have h2 : (4*k - 2*h + 1) * (4*k - 2*h + 1) ≤ (3*k + 1) * (3*k + 1) :=
      Int.mul_le_mul hle hle ha (by omega)
    have e1 : (4*k - 2*h + 1)^2 = (4*k - 2*h + 1) * (4*k - 2*h + 1) := by grind
    have e2 : (3*k + 1)^2 = (3*k + 1) * (3*k + 1) := by grind
    omega
  · -- then `2k - h < 0`, so `f2 ≤ 0`
    have hneg : 2*k - h ≤ -1 := by omega
    have hp : s * (2*k - h) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hs (by omega)
    have hss : 0 ≤ s * s := sq_nonneg' s
    have h3 : 0 ≤ (3*k + 1) * (3*k + 1) := sq_nonneg' _
    have e2 : (3*k + 1)^2 = (3*k + 1) * (3*k + 1) := by grind
    unfold f2
    have es : s^2 = s * s := by grind
    have e3 : 2 * s * (2*k - h) = 2 * (s * (2*k - h)) := by grind
    rw [e2, es, e3]
    -- 2 s(2k-h) ≤ 0 and -(3s^2 - s) ≤ 0 needs s ≥ 0 integer: 3s^2 ≥ s
    have hs2 : s ≤ 3 * (s * s) := by
      by_cases h0 : s = 0
      · subst h0; simp
      · have : s * 1 ≤ s * s := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    omega

/-- Distant pairs (`h ≥ 3k`, `s ≥ 0`): `f ≤ -ks - (3s^2 - s)/2` (doubled). -/
theorem f2_distant (k h s : Int) (hh : 3*k ≤ h) (hs : 0 ≤ s) :
    f2 k h s ≤ -2 * k * s - (3 * s^2 - s) := by
  have : s * (2*k - h) ≤ s * (-k) := Int.mul_le_mul_of_nonneg_left (by omega) hs
  unfold f2; grind

/-- Truncated-moment proof, `h ≥ H` range: `f = s(2k-h) - s^2` (doubled, unrestricted `t`
summed out) is at most `-s(h-2k)`. -/
theorem f_unrestricted_distant (k h s : Int) (hs : 0 ≤ s) :
    2 * (-(s * (h - k + s))) + 2 * s * k ≤ -2 * s * (h - 2*k) := by
  have := sq_nonneg' s; grind

/-- Dual-polar eigenvalues `θ_j = 2^{n-j+1} - 2^j - 1` strictly decrease in `j`:
`θ_j - θ_{j+1} = 2^{n-j} + 2^j` (written with `a = 2^{n-j-1}`, `b = 2^j`). -/
theorem theta_gap (a b : Int) : (4*a - b - 1) - (2*a - 2*b - 1) = 2*a + b := by grind

/-- Spectral-gap arithmetic: with `N = 2^n`, degree `d = 2(N-1)`, `θ_1 = N - 3`,
the gap `γ = 1 - θ_1/d = (N+1)/(2N-2)` and the Poincaré constant
`1/(2γ) = (N-1)/(N+1) < 1`. Cross-multiplied forms. -/
theorem gap_formula (N : Int) : 2*(N - 1) - (N - 3) = N + 1 := by grind
theorem poincare_constant (N : Int) : (N - 1) < (N + 1) := by omega
theorem gap_gt_half (N : Int) : 2 * (N + 1) > 2 * N - 2 := by omega

end VertexMinor
