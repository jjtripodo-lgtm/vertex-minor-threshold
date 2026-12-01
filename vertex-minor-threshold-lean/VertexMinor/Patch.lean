import VertexMinor.Relaxed
/-!
# The orthogonal transversality constant `c'_m ≥ 1/5`

`c'_m = 2^{m(m-1)/2} / N_m` is the probability that a uniform maximal singular subspace is
transverse to `𝐙` (Section `corank`, used for `P(𝒜 | 𝓔') ≤ 5 P(𝒜)`). Since
`N_{m+1} = 2 ∏_{i=1}^{m} (2^i+1) = 2 M m`, the claim is `∏_{i ≤ m}(1+2^{-i}) ≤ 5/2`.
The `≤ 3` bound of `Constants` is not enough; we prove the sharper
`∏_{i ≤ n}(1+2^{-i}) ≤ (135/56)(1 - 2^{-n})` for `n ≥ 3`, from
`∏_{i>3}(1+2^{-i}) ≤ (1-2^{-3})^{-1}`.
-/
namespace VertexMinor

theorem MQ_sharp : ∀ k : Nat, 56 * M (k + 3) * 2 ^ (k + 3) ≤ 135 * (2 ^ (k + 3) - 1) * Q (k + 3)
  | 0 => by decide
  | k + 1 => by
      have ih := MQ_sharp k
      have e1 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
        rw [show k + 1 + 3 = k + 3 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have e2 : 2 ^ (k + 3 + 1) = 2 * 2 ^ (k + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      show 56 * (M (k + 3) * (2 ^ (k + 3 + 1) + 1)) * 2 ^ (k + 1 + 3)
          ≤ 135 * (2 ^ (k + 1 + 3) - 1) * (Q (k + 3) * 2 ^ (k + 3 + 1))
      rw [e1]
      have hb1 := @Nat.one_le_two_pow (k + 3)
      generalize 2 ^ (k + 3) = b at ih hb1 ⊢
      generalize M (k + 3) = Mm at ih ⊢
      generalize Q (k + 3) = Qq at ih ⊢
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [show c + 1 - 1 = c by omega] at ih
      rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
      -- (c+1) · 56 Mm (2c+3) ≤ 135 c Qq (2c+3) ≤ (c+1) · 135 (2c+1) Qq
      have a1 := Nat.mul_le_mul_right (2 * c + 3) ih
      have p : c * (2 * c + 3) ≤ (2 * c + 1) * (c + 1) := by
        have : c * (2 * c + 3) + 1 = (2 * c + 1) * (c + 1) := by grind
        omega
      have a2 := Nat.mul_le_mul_left (135 * Qq) p
      have s : (c + 1) * (56 * Mm * (2 * c + 3)) ≤ (c + 1) * (135 * (2 * c + 1) * Qq) := by
        calc (c + 1) * (56 * Mm * (2 * c + 3)) = 56 * Mm * (c + 1) * (2 * c + 3) := by ac_rfl
          _ ≤ 135 * c * Qq * (2 * c + 3) := a1
          _ = 135 * Qq * (c * (2 * c + 3)) := by ac_rfl
          _ ≤ 135 * Qq * ((2 * c + 1) * (c + 1)) := a2
          _ = (c + 1) * (135 * (2 * c + 1) * Qq) := by ac_rfl
      have s' := Nat.le_of_mul_le_mul_left s (by omega)
      have := Nat.mul_le_mul_right (2 * (c + 1)) s'
      calc 56 * (Mm * (2 * (c + 1) + 1)) * (2 * (c + 1))
          = 56 * Mm * (2 * c + 3) * (2 * (c + 1)) := by
            rw [show 2 * (c + 1) + 1 = 2 * c + 3 by omega]; ac_rfl
        _ ≤ 135 * (2 * c + 1) * Qq * (2 * (c + 1)) := this
        _ = 135 * (2 * c + 1) * (Qq * (2 * (c + 1))) := by ac_rfl

/-- `∏_{i ≤ n} (1 + 2^{-i}) ≤ 5/2`, i.e. `2 M n ≤ 5 Q n`. -/
theorem M_le_five_halves (n : Nat) : 2 * M n ≤ 5 * Q n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h1 := MQ_sharp k
    have hp : 0 < 2 ^ (k + 3) := Nat.lt_of_lt_of_le (by decide) Nat.one_le_two_pow
    have h2 : 2 ^ (k + 3) * (56 * M (k + 3)) ≤ 2 ^ (k + 3) * (135 * Q (k + 3)) := by
      calc 2 ^ (k + 3) * (56 * M (k + 3)) = 56 * M (k + 3) * 2 ^ (k + 3) := by ac_rfl
        _ ≤ 135 * (2 ^ (k + 3) - 1) * Q (k + 3) := h1
        _ ≤ 135 * 2 ^ (k + 3) * Q (k + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = 2 ^ (k + 3) * (135 * Q (k + 3)) := by ac_rfl
    have h3 := Nat.le_of_mul_le_mul_left h2 hp
    omega

theorem NO_succ_eq (m : Nat) : NO (m + 1) = 2 * M m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show NO (m + 1) * (2 ^ (m + 1) + 1) = 2 * (M m * (2 ^ (m + 1) + 1))
      rw [ih, Nat.mul_assoc]

/-- **`c'_m ≥ 1/5`**: `N_m ≤ 5 · 2^{m(m-1)/2}`. -/
theorem orth_patch_const (m : Nat) : NO m ≤ 5 * Qm m := by
  cases m with
  | zero => decide
  | succ m =>
      rw [NO_succ_eq]
      have : Qm (m + 1) = Q m := by
        induction m with
        | zero => rfl
        | succ m ih => show Qm (m + 1) * 2 ^ (m + 1) = Q m * 2 ^ (m + 1); rw [ih]
      rw [this]; exact M_le_five_halves m

end VertexMinor
