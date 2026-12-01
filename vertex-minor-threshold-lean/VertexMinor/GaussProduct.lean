import VertexMinor.Gaussian
/-!
# The product formula for binary Gaussian binomials

`gb m j · D j = ∏_{i<j} (2^{m-i} - 1)` for **all** `m, j` (the table check in
`Gaussian` covered `m ≤ 8`). The route is the second q-Pascal rule
`[m+1, j+1] = [m, j] + 2^{j+1} [m, j+1]`, which with the defining rule gives the
ratio identity `[m, j+1] (2^{j+1} - 1) = [m, j] (2^{m-j} - 1)`.

We also record the monotonicity `[a, j] · 2^{b j} ≤ [a+b, j]` used for the `D`-count in
Lemma `relaxed` of the paper.
-/
namespace VertexMinor

theorem gb_one : ∀ m : Nat, gb m 1 = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
      show 2 ^ (m - 0) * gb m 0 + gb m 1 = 2 ^ (m + 1) - 1
      rw [gb_one m, gb_zero_right, Nat.sub_zero, Nat.mul_one, Nat.pow_succ]
      have := @Nat.one_le_two_pow m
      omega

/-- Second q-Pascal rule. -/
theorem gb_pascal2 : ∀ m j : Nat, gb (m + 1) (j + 1) = gb m j + 2 ^ (j + 1) * gb m (j + 1)
  | 0, 0 => rfl
  | 0, j + 1 => by
      show 2 ^ (0 - (j + 1)) * gb 0 (j + 1) + gb 0 (j + 2) = gb 0 (j + 1) + 2 ^ (j + 2) * gb 0 (j + 2)
      rw [gb_eq_zero 0 (j + 1) (by omega), gb_eq_zero 0 (j + 2) (by omega)]; simp
  | m + 1, 0 => by
      show 2 ^ (m + 1 - 0) * gb (m + 1) 0 + gb (m + 1) 1 = gb (m + 1) 0 + 2 ^ 1 * gb (m + 1) 1
      rw [gb_one, gb_zero_right, Nat.sub_zero, Nat.mul_one, Nat.pow_succ]
      have := @Nat.one_le_two_pow m
      omega
  | m + 1, j + 1 => by
      have i1 := gb_pascal2 m j
      have i2 := gb_pascal2 m (j + 1)
      have d1 : gb (m + 1) (j + 1) = 2 ^ (m - j) * gb m j + gb m (j + 1) := rfl
      have d2 : gb (m + 1) (j + 2) = 2 ^ (m - (j + 1)) * gb m (j + 1) + gb m (j + 2) := rfl
      show 2 ^ (m + 1 - (j + 1)) * gb (m + 1) (j + 1) + gb (m + 1) (j + 2)
          = gb (m + 1) (j + 1) + 2 ^ (j + 2) * gb (m + 1) (j + 2)
      have e0 : m + 1 - (j + 1) = m - j := by omega
      rw [e0]
      have hb : 2 ^ (m - j) * 2 ^ (j + 1) * gb m (j + 1)
          = 2 ^ (j + 2) * 2 ^ (m - (j + 1)) * gb m (j + 1) := by
        by_cases hj : j + 1 ≤ m
        · rw [← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
        · rw [gb_eq_zero m (j + 1) (by omega)]; simp
      generalize 2 ^ (m - j) = X at hb d1 ⊢
      generalize 2 ^ (m - (j + 1)) = W at hb d2
      generalize 2 ^ (j + 1) = Y at hb i1
      generalize 2 ^ (j + 2) = Z at hb i2 ⊢
      have i2' : gb (m + 1) (j + 2) = gb m (j + 1) + Z * gb m (j + 2) := i2
      calc X * gb (m + 1) (j + 1) + gb (m + 1) (j + 2)
          = X * gb m j + X * Y * gb m (j + 1) + (gb m (j + 1) + Z * gb m (j + 2)) := by
            rw [i1, i2']; grind
        _ = X * gb m j + Z * W * gb m (j + 1) + (gb m (j + 1) + Z * gb m (j + 2)) := by rw [hb]
        _ = gb (m + 1) (j + 1) + Z * gb (m + 1) (j + 2) := by rw [d1, d2]; grind

/-- Ratio identity `[m, j+1] (2^{j+1} - 1) = [m, j] (2^{m-j} - 1)`. -/
theorem gb_ratio (m j : Nat) : gb m (j + 1) * (2 ^ (j + 1) - 1) = gb m j * (2 ^ (m - j) - 1) := by
  have p2 := gb_pascal2 m j
  have p1 : gb (m + 1) (j + 1) = 2 ^ (m - j) * gb m j + gb m (j + 1) := rfl
  rw [p1] at p2
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm (gb m (j + 1)),
    Nat.mul_comm (gb m j)]
  have h1 : gb m j ≤ 2 ^ (m - j) * gb m j :=
    Nat.le_mul_of_pos_left _ (two_pow_pos' _)
  have h2 : gb m (j + 1) ≤ 2 ^ (j + 1) * gb m (j + 1) :=
    Nat.le_mul_of_pos_left _ (two_pow_pos' _)
  omega

/-- Product formula `[m, j] · ∏_{i=1}^{j} (2^i - 1) = ∏_{i<j} (2^{m-i} - 1)`, all `m, j`. -/
theorem gb_mul_D : ∀ m j : Nat, gb m j * D j = falling m j
  | m, 0 => by simp [D, falling]
  | m, j + 1 => by
      show gb m (j + 1) * (D j * (2 ^ (j + 1) - 1)) = falling m j * (2 ^ (m - j) - 1)
      rw [← gb_mul_D m j, Nat.mul_comm (D j), ← Nat.mul_assoc, gb_ratio]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- `[m, j] ≤ [m+1, j]`, and more precisely `2^j [m, j] ≤ [m+1, j]`. -/
theorem gb_succ_ge (m j : Nat) : 2 ^ j * gb m j ≤ gb (m + 1) j := by
  cases j with
  | zero => simp
  | succ j => rw [gb_pascal2]; exact Nat.le_add_left _ _

/-- `[a, j] · 2^{b j} ≤ [a + b, j]` (the `D`-count step of Lemma `relaxed`). -/
theorem gb_shift (a j : Nat) : ∀ b : Nat, gb a j * 2 ^ (b * j) ≤ gb (a + b) j
  | 0 => by simp
  | b + 1 => by
      have ih := gb_shift a j b
      have e : 2 ^ ((b + 1) * j) = 2 ^ j * 2 ^ (b * j) := by
        rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
      rw [e, show a + (b + 1) = a + b + 1 from rfl]
      calc gb a j * (2 ^ j * 2 ^ (b * j)) = 2 ^ j * (gb a j * 2 ^ (b * j)) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ 2 ^ j * gb (a + b) j := Nat.mul_le_mul_left _ ih
        _ ≤ gb (a + b + 1) j := gb_succ_ge _ _

end VertexMinor
