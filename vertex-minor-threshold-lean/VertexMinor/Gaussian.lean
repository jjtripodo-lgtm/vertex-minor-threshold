/-!
# Binary Gaussian binomials: two-sided bounds

`gb m j` is the number of `j`-dimensional subspaces of `𝔽₂^m`, defined by the
q-Pascal rule `[m+1, j+1] = 2^{m-j} [m, j] + [m, j+1]`. We prove

* `2^{j(m-j)} ≤ gb m j ≤ 4 · 2^{j(m-j)}` for `j ≤ m`
  (the estimate `(gauss)` of the paper), via the exact
  `gb m j · D j ≤ N j · 2^{j(m-j)}` with `N j / D j = ∏_{i ≤ j} (1 - 2^{-i})^{-1} ≤ 4`;
* `gb m j · D j` equals the falling product `∏_{i<j} (2^{m-i} - 1)` on a finite table.
-/
namespace VertexMinor

def gb : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, j + 1 => 2 ^ (m - j) * gb m j + gb m (j + 1)

@[simp] theorem gb_zero_right (m : Nat) : gb m 0 = 1 := by cases m <;> rfl

theorem gb_eq_zero : ∀ m j : Nat, m < j → gb m j = 0
  | 0, 0, h => absurd h (by decide)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | m + 1, j + 1, h => by
      show 2 ^ (m - j) * gb m j + gb m (j + 1) = 0
      rw [gb_eq_zero m j (by omega), gb_eq_zero m (j + 1) (by omega)]; simp

theorem gb_self : ∀ m : Nat, gb m m = 1
  | 0 => rfl
  | m + 1 => by
      show 2 ^ (m - m) * gb m m + gb m (m + 1) = 1
      rw [gb_self m, gb_eq_zero m (m + 1) (by omega)]; simp

/-- Lower bound `2^{j(m-j)} ≤ [m, j]`. -/
theorem gb_lower : ∀ m j : Nat, j ≤ m → 2 ^ (j * (m - j)) ≤ gb m j
  | m, 0, _ => by simp
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, j + 1, h => by
      show 2 ^ ((j + 1) * (m + 1 - (j + 1))) ≤ 2 ^ (m - j) * gb m j + gb m (j + 1)
      have ih := gb_lower m j (by omega)
      have e : (j + 1) * (m + 1 - (j + 1)) = (m - j) + j * (m - j) := by
        rw [Nat.add_sub_add_right, Nat.succ_mul, Nat.add_comm]
      rw [e, Nat.pow_add]
      exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ ih)

/-- `D j = ∏_{i=1}^{j} (2^i - 1)`. -/
def D : Nat → Nat
  | 0 => 1
  | j + 1 => D j * (2 ^ (j + 1) - 1)

/-- `N j = ∏_{i=1}^{j} 2^i = 2^{j(j+1)/2}`. -/
def N : Nat → Nat
  | 0 => 1
  | j + 1 => N j * 2 ^ (j + 1)

theorem two_pow_pos' (k : Nat) : 0 < 2 ^ k := Nat.lt_of_lt_of_le (by decide) Nat.one_le_two_pow

theorem D_pos : ∀ j, 0 < D j
  | 0 => by decide
  | j + 1 => by
      show 0 < D j * (2 ^ (j + 1) - 1)
      have := Nat.one_lt_two_pow (n := j + 1) (by omega)
      exact Nat.mul_pos (D_pos j) (by omega)

/-- Exact upper estimate `[m, j] · D j ≤ N j · 2^{j(m-j)}`. -/
theorem gb_upper_aux (m : Nat) : ∀ j : Nat, j ≤ m → gb m j * D j ≤ N j * 2 ^ (j * (m - j)) := by
  induction m with
  | zero =>
      intro j h
      have : j = 0 := by omega
      subst this; simp [D, N]
  | succ m ih =>
    intro j h
    cases j with
    | zero => simp [D, N]
    | succ j =>
      obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
      show (2 ^ (j + d - j) * gb (j + d) j + gb (j + d) (j + 1)) * (D j * (2 ^ (j + 1) - 1))
          ≤ N j * 2 ^ (j + 1) * 2 ^ ((j + 1) * (j + d + 1 - (j + 1)))
      have hd1 : j + d - j = d := by omega
      have hd2 : j + d + 1 - (j + 1) = d := by omega
      rw [hd1, hd2]
      have ih1 := ih j (by omega)
      rw [hd1] at ih1
      -- X = 2^((j+1) d) = 2^d * 2^(j d)
      have hX : 2 ^ ((j + 1) * d) = 2 ^ d * 2 ^ (j * d) := by
        rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
      have hA : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      -- second term
      have h2 : gb (j + d) (j + 1) * (D j * (2 ^ (j + 1) - 1)) ≤ N j * 2 ^ ((j + 1) * d) := by
        rcases d with _ | e
        · rw [gb_eq_zero (j + 0) (j + 1) (by omega)]; simp
        · have ih2 := ih (j + 1) (by omega)
          have he : j + (e + 1) - (j + 1) = e := by omega
          rw [he] at ih2
          have : gb (j + (e + 1)) (j + 1) * (D j * (2 ^ (j + 1) - 1))
              = gb (j + (e + 1)) (j + 1) * D (j + 1) := by simp [D]
          rw [this]
          refine Nat.le_trans ih2 ?_
          have : N (j + 1) * 2 ^ ((j + 1) * e) = N j * 2 ^ ((j + 1) * (e + 1)) := by
            show N j * 2 ^ (j + 1) * 2 ^ ((j + 1) * e) = N j * 2 ^ ((j + 1) * (e + 1))
            rw [show (j + 1) * (e + 1) = (j + 1) * e + (j + 1) from Nat.mul_succ _ _,
              Nat.pow_add 2 ((j + 1) * e) (j + 1)]
            ac_rfl
          rw [this]; exact Nat.le_refl _
      -- first term
      have h1 : 2 ^ d * gb (j + d) j * (D j * (2 ^ (j + 1) - 1))
          ≤ N j * 2 ^ ((j + 1) * d) * (2 ^ (j + 1) - 1) := by
        have := Nat.mul_le_mul_left (2 ^ d * (2 ^ (j + 1) - 1)) ih1
        rw [hX]
        calc 2 ^ d * gb (j + d) j * (D j * (2 ^ (j + 1) - 1))
            = 2 ^ d * (2 ^ (j + 1) - 1) * (gb (j + d) j * D j) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ 2 ^ d * (2 ^ (j + 1) - 1) * (N j * 2 ^ (j * d)) := this
          _ = N j * (2 ^ d * 2 ^ (j * d)) * (2 ^ (j + 1) - 1) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [Nat.add_mul]
      have key : N j * 2 ^ ((j + 1) * d) * (2 ^ (j + 1) - 1) + N j * 2 ^ ((j + 1) * d)
          = N j * 2 ^ (j + 1) * 2 ^ ((j + 1) * d) := by
        have : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := by omega
        calc N j * 2 ^ ((j + 1) * d) * (2 ^ (j + 1) - 1) + N j * 2 ^ ((j + 1) * d)
            = N j * 2 ^ ((j + 1) * d) * (2 ^ (j + 1) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = N j * 2 ^ (j + 1) * 2 ^ ((j + 1) * d) := by
              rw [this]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [← key]
      exact Nat.add_le_add h1 h2

/-- `(2^i + 1) N(i+1) ≤ 2^{i+2} D(i+1)`, i.e. `∏_{l ≤ i+1}(1 - 2^{-l}) ≥ 1/4 + 2^{-(i+2)}`. -/
theorem ND_invariant : ∀ i : Nat, (2 ^ i + 1) * N (i + 1) ≤ 2 ^ (i + 2) * D (i + 1)
  | 0 => by decide
  | i + 1 => by
      have ih := ND_invariant i
      -- b = 2^i, N' = N(i+1), D' = D(i+1)
      generalize hb : 2 ^ i = b at ih
      have hb1 : 1 ≤ b := by rw [← hb]; exact Nat.one_le_two_pow
      have e1 : 2 ^ (i + 1) = 2 * b := by rw [Nat.pow_succ, ← hb, Nat.mul_comm]
      have e2 : 2 ^ (i + 2) = 4 * b := by rw [Nat.pow_succ, e1]; omega
      have e3 : 2 ^ (i + 1 + 2) = 8 * b := by rw [Nat.pow_succ, e2]; omega
      rw [e2] at ih
      show (2 ^ (i + 1) + 1) * (N (i + 1) * 2 ^ (i + 1 + 1))
          ≤ 2 ^ (i + 1 + 2) * (D (i + 1) * (2 ^ (i + 1 + 1) - 1))
      have e4 : 2 ^ (i + 1 + 1) = 4 * b := e2
      rw [e1, e3, e4]
      generalize N (i + 1) = Nn at ih ⊢
      generalize D (i + 1) = Dd at ih ⊢
      -- (b+1)·(2b+1)Nn ≤ (2b+1)·4b·Dd ≤ (b+1)·2(4b-1)·Dd
      have s1 : (b + 1) * ((2 * b + 1) * Nn) ≤ (2 * b + 1) * (4 * b * Dd) := by
        have := Nat.mul_le_mul_left (2 * b + 1) ih
        have e : (b + 1) * ((2 * b + 1) * Nn) = (2 * b + 1) * ((b + 1) * Nn) := by grind
        rw [e]; exact this
      have s2 : (2 * b + 1) * (4 * b * Dd) ≤ (b + 1) * (2 * (4 * b - 1) * Dd) := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have : 4 * (c + 1) - 1 = 4 * c + 3 := by omega
        rw [this]
        have : (2 * (c + 1) + 1) * (4 * (c + 1)) ≤ (c + 1 + 1) * (2 * (4 * c + 3)) := by
          have : (2 * (c + 1) + 1) * (4 * (c + 1)) + 2 * c = (c + 1 + 1) * (2 * (4 * c + 3)) := by
            grind
          omega
        have := Nat.mul_le_mul_right Dd this
        simpa only [Nat.mul_assoc] using this
      have s3 : (2 * b + 1) * Nn ≤ 2 * (4 * b - 1) * Dd :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans s1 s2) (by omega)
      have := Nat.mul_le_mul_left (4 * b) s3
      generalize hq : 4 * b - 1 = q at this ⊢
      have e1 : (2 * b + 1) * (Nn * (4 * b)) = 4 * b * ((2 * b + 1) * Nn) := by grind
      have e2 : 4 * b * (2 * q * Dd) = 8 * b * (Dd * q) := by grind
      rw [e1, ← e2]; exact this

/-- `∏_{i ≤ j} (1 - 2^{-i}) ≥ 1/4`, i.e. `N j ≤ 4 D j`. -/
theorem N_le_four_D : ∀ j : Nat, N j ≤ 4 * D j
  | 0 => by decide
  | i + 1 => by
      have h := ND_invariant i
      have hp := two_pow_pos' i
      have e : 2 ^ (i + 2) = 2 ^ i * 4 := by rw [Nat.pow_add]
      rw [e, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
      have : 2 ^ i * N (i + 1) ≤ 2 ^ i * (4 * D (i + 1)) := by omega
      exact Nat.le_of_mul_le_mul_left this hp

/-- Upper bound `[m, j] ≤ 4 · 2^{j(m-j)}`. -/
theorem gb_upper (m j : Nat) (h : j ≤ m) : gb m j ≤ 4 * 2 ^ (j * (m - j)) := by
  have h1 := gb_upper_aux m j h
  have h2 := Nat.mul_le_mul_right (2 ^ (j * (m - j))) (N_le_four_D j)
  have : D j * gb m j ≤ D j * (4 * 2 ^ (j * (m - j))) := by
    calc D j * gb m j = gb m j * D j := Nat.mul_comm _ _
      _ ≤ N j * 2 ^ (j * (m - j)) := h1
      _ ≤ 4 * D j * 2 ^ (j * (m - j)) := h2
      _ = D j * (4 * 2 ^ (j * (m - j))) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left this (D_pos j)

/-- Falling product `∏_{i<j} (2^{m-i} - 1)`. -/
def falling (m : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => falling m j * (2 ^ (m - j) - 1)

/-- Sanity table: the q-Pascal definition agrees with `[m, j] = ∏ (2^{m-i}-1) / ∏ (2^{i+1}-1)`. -/
theorem gb_product_table :
    ∀ m : Fin 9, ∀ j : Fin 9, j.val ≤ m.val → gb m j * D j = falling m j := by decide

end VertexMinor
