/-!
# Two product constants

* `c_n = P(L ∩ Z = 0) = ∏_{i=1}^{n} 2^i/(2^i+1) ≥ 1/3`, the probability that a
  uniform binary Lagrangian is the graph of a symmetric matrix (the "graph patch").
  Stated as `M n ≤ 3 · Q n` with `M n = ∏ (2^i+1)` and `Q n = ∏ 2^i`.
* `b_h ≥ 5/12`, the probability that a uniform symmetric `h × h` binary matrix is
  nonsingular. Here `s h` is defined by the MacWilliams recurrence
  `s_h = 2^{h-1} s_{h-1} + (2^{h-1}-1) 2^{h-1} s_{h-2}` (whose combinatorial
  derivation is in the written proof and checked by exact enumeration for `h ≤ 5`);
  we prove the closed form `s_{2r} = 2^{r(r+1)} g_r`, `s_{2r+1} = 2^{r(r+1)} g_{r+1}`
  with `g_r = ∏_{j=1}^r (2^{2j-1}-1)`, and `12 · s_h ≥ 5 · 2^{h(h+1)/2}`.
-/
namespace VertexMinor

/-- `M n = ∏_{i=1}^n (2^i + 1)`, the number of binary Lagrangians in `𝔽₂^{2n}`. -/
def M : Nat → Nat
  | 0 => 1
  | n + 1 => M n * (2 ^ (n + 1) + 1)

/-- `Q n = ∏_{i=1}^n 2^i = 2^{n(n+1)/2}`, the number of symmetric `n × n` matrices. -/
def Q : Nat → Nat
  | 0 => 1
  | n + 1 => Q n * 2 ^ (n + 1)

/-- Invariant `M n · 2^n ≤ 3 (2^n - 1) Q n` for `n ≥ 1`, i.e.
`∏ (1 + 2^{-i}) ≤ 3 (1 - 2^{-n})`. -/
theorem MQ_invariant : ∀ k : Nat, M (k + 1) * 2 ^ (k + 1) ≤ 3 * (2 ^ (k + 1) - 1) * Q (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih := MQ_invariant k
      generalize hb : 2 ^ (k + 1) = b at ih
      have hb1 : 2 ≤ b := by
        rw [← hb, Nat.pow_succ]; have := @Nat.one_le_two_pow k; omega
      have e1 : 2 ^ (k + 1 + 1) = 2 * b := by rw [Nat.pow_succ, hb, Nat.mul_comm]
      show M (k + 1) * (2 ^ (k + 1 + 1) + 1) * 2 ^ (k + 1 + 1)
          ≤ 3 * (2 ^ (k + 1 + 1) - 1) * (Q (k + 1) * 2 ^ (k + 1 + 1))
      rw [e1]
      generalize M (k + 1) = Mm at ih ⊢
      generalize Q (k + 1) = Qq at ih ⊢
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      have h2 : 2 * (c + 2) - 1 = 2 * c + 3 := by omega
      have h3 : c + 2 - 1 = c + 1 := by omega
      rw [h2]; rw [h3] at ih
      -- from ih: Mm (2b+1) b ≤ 3 (b-1)(2b+1) Qq ≤ 3 (2b-1) b Qq
      have s1 : (c + 2) * (Mm * (2 * (c + 2) + 1)) ≤ (c + 2) * (3 * (2 * c + 3) * Qq) := by
        have a := Nat.mul_le_mul_right (2 * (c + 2) + 1) ih
        have p : 3 * (c + 1) * (2 * (c + 2) + 1) + 3 ≤ 3 * (2 * c + 3) * (c + 2) := by
          have : 3 * (c + 1) * (2 * (c + 2) + 1) + 3 = 3 * (2 * c + 3) * (c + 2) := by grind
          omega
        have b2 := Nat.mul_le_mul_right Qq (Nat.le_of_add_right_le p)
        have e1 : (c + 2) * (Mm * (2 * (c + 2) + 1)) = Mm * (c + 2) * (2 * (c + 2) + 1) := by grind
        have e2 : 3 * (c + 1) * Qq * (2 * (c + 2) + 1) = 3 * (c + 1) * (2 * (c + 2) + 1) * Qq := by
          grind
        have e3 : 3 * (2 * c + 3) * (c + 2) * Qq = (c + 2) * (3 * (2 * c + 3) * Qq) := by grind
        rw [e1]; rw [e2] at a; rw [e3] at b2
        exact Nat.le_trans a b2
      have s2 : Mm * (2 * (c + 2) + 1) ≤ 3 * (2 * c + 3) * Qq :=
        Nat.le_of_mul_le_mul_left s1 (by omega)
      have := Nat.mul_le_mul_right (2 * (c + 2)) s2
      have e4 : 3 * (2 * c + 3) * (Qq * (2 * (c + 2))) = 3 * (2 * c + 3) * Qq * (2 * (c + 2)) := by
        grind
      rw [e4]; exact this

/-- `c_n ≥ 1/3`: `M n ≤ 3 · Q n`. -/
theorem graph_patch_const (n : Nat) : M n ≤ 3 * Q n := by
  cases n with
  | zero => decide
  | succ k =>
      have h := MQ_invariant k
      have hp : 0 < 2 ^ (k + 1) := Nat.lt_of_lt_of_le (by decide) Nat.one_le_two_pow
      have : 2 ^ (k + 1) * M (k + 1) ≤ 2 ^ (k + 1) * (3 * Q (k + 1)) := by
        calc 2 ^ (k + 1) * M (k + 1) = M (k + 1) * 2 ^ (k + 1) := Nat.mul_comm _ _
          _ ≤ 3 * (2 ^ (k + 1) - 1) * Q (k + 1) := h
          _ ≤ 3 * 2 ^ (k + 1) * Q (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = 2 ^ (k + 1) * (3 * Q (k + 1)) := by grind
      exact Nat.le_of_mul_le_mul_left this hp

/-! ## Nonsingular symmetric matrices -/

/-- Number of nonsingular symmetric `h × h` binary matrices, by the MacWilliams recurrence. -/
def s : Nat → Nat
  | 0 => 1
  | 1 => 1
  | h + 2 => 2 ^ (h + 1) * s (h + 1) + (2 ^ (h + 1) - 1) * 2 ^ (h + 1) * s h

/-- `g r = ∏_{j=1}^r (2^{2j-1} - 1)`. -/
def g : Nat → Nat
  | 0 => 1
  | r + 1 => g r * (2 ^ (2 * r + 1) - 1)

/-- Table check against brute-force counts `1, 1, 4, 28, 448, 13888`
(the counts are verified by exhaustive enumeration in `identity.py`). -/
theorem s_table : s 2 = 4 ∧ s 3 = 28 ∧ s 4 = 448 ∧ s 5 = 13888 := by decide

/-- Closed form: `s (2r) = 2^{r(r+1)} g r` and `s (2r+1) = 2^{r(r+1)} g (r+1)`. -/
theorem s_closed : ∀ r : Nat,
    s (2 * r) = 2 ^ (r * (r + 1)) * g r ∧ s (2 * r + 1) = 2 ^ (r * (r + 1)) * g (r + 1)
  | 0 => by decide
  | r + 1 => by
      obtain ⟨ih0, ih1⟩ := s_closed r
      generalize hP : 2 ^ (2 * r + 1) = P
      have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
      obtain ⟨q, hq⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
      have eW : 2 ^ ((r + 1) * (r + 1 + 1)) = 2 ^ (r * (r + 1)) * (2 * P) := by
        rw [← hP, show (r + 1) * (r + 1 + 1) = r * (r + 1) + (2 * r + 1) + 1 by grind,
          Nat.pow_succ, Nat.pow_add]; grind
      have eR : 2 ^ (2 * r + 1 + 1) = 2 * P := by rw [Nat.pow_succ, hP, Nat.mul_comm]
      have eS : 2 ^ (2 * r + 1 + 1 + 1) = 4 * P := by rw [Nat.pow_succ, eR]; omega
      have g1 : g (r + 1) = g r * q := by
        show g r * (2 ^ (2 * r + 1) - 1) = g r * q; rw [hP, hq, Nat.add_sub_cancel]
      have g2 : g (r + 1 + 1) = g (r + 1) * (4 * q + 3) := by
        show g (r + 1) * (2 ^ (2 * (r + 1) + 1) - 1) = g (r + 1) * (4 * q + 3)
        rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega, eS, hq,
          show 4 * (q + 1) - 1 = 4 * q + 3 by omega]
      generalize hW : 2 ^ (r * (r + 1)) = W at ih0 ih1 eW
      have even : s (2 * (r + 1)) = 2 ^ ((r + 1) * (r + 1 + 1)) * g (r + 1) := by
        show s (2 * r + 2) = _
        show 2 ^ (2 * r + 1) * s (2 * r + 1) + (2 ^ (2 * r + 1) - 1) * 2 ^ (2 * r + 1) * s (2 * r) = _
        rw [hP, ih0, ih1, eW, g1, hq, show q + 1 - 1 = q by omega]; grind
      refine ⟨even, ?_⟩
      show s (2 * r + 1 + 2) = _
      show 2 ^ (2 * r + 1 + 1) * s (2 * r + 1 + 1)
          + (2 ^ (2 * r + 1 + 1) - 1) * 2 ^ (2 * r + 1 + 1) * s (2 * r + 1) = _
      have even' : s (2 * r + 1 + 1) = W * (2 * P) * g (r + 1) := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, even, eW]
      rw [eR, even', ih1, eW, g2, hq, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; grind

/-- Invariant `(5·4^r + 4) 2^{r²} ≤ 12 · 4^r · g r` for `r ≥ 1`. -/
theorem g_invariant : ∀ k : Nat,
    (5 * 4 ^ (k + 1) + 4) * 2 ^ ((k + 1) * (k + 1)) ≤ 12 * 4 ^ (k + 1) * g (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih := g_invariant k
      generalize ha : 4 ^ (k + 1) = a at ih
      have ha4 : 4 ≤ a := by
        rw [← ha, Nat.pow_succ]; have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide); omega
      have e4 : 4 ^ (k + 1 + 1) = 4 * a := by rw [Nat.pow_succ, ha, Nat.mul_comm]
      have e2 : 2 ^ (2 * (k + 1) + 1) = 2 * a := by
        rw [Nat.pow_succ, Nat.pow_mul, ← ha]; grind
      have ew : 2 ^ ((k + 1 + 1) * (k + 1 + 1)) = 2 ^ ((k + 1) * (k + 1)) * (2 * a) := by
        rw [← e2, ← Nat.pow_add]; congr 1; grind
      show (5 * 4 ^ (k + 1 + 1) + 4) * 2 ^ ((k + 1 + 1) * (k + 1 + 1))
          ≤ 12 * 4 ^ (k + 1 + 1) * (g (k + 1) * (2 ^ (2 * (k + 1) + 1) - 1))
      rw [e4, ew, e2]
      generalize 2 ^ ((k + 1) * (k + 1)) = w at ih ⊢
      generalize g (k + 1) = G at ih ⊢
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
      have h1 : 2 * (c + 4) - 1 = 2 * c + 7 := by omega
      rw [h1]
      -- multiply ih by 4(2c+7)
      have a1 := Nat.mul_le_mul_left (4 * (2 * c + 7)) ih
      have p : (5 * (4 * (c + 4)) + 4) * (2 * (c + 4)) + 4 * c
          = 4 * (2 * c + 7) * (5 * (c + 4) + 4) := by grind
      have p' : (5 * (4 * (c + 4)) + 4) * (2 * (c + 4)) ≤ 4 * (2 * c + 7) * (5 * (c + 4) + 4) := by
        omega
      have a2 := Nat.mul_le_mul_right w p'
      have e5 : (5 * (4 * (c + 4)) + 4) * (w * (2 * (c + 4)))
          = (5 * (4 * (c + 4)) + 4) * (2 * (c + 4)) * w := by grind
      have e6 : 4 * (2 * c + 7) * (5 * (c + 4) + 4) * w
          = 4 * (2 * c + 7) * ((5 * (c + 4) + 4) * w) := by grind
      have e7 : 4 * (2 * c + 7) * (12 * (c + 4) * G) = 12 * (4 * (c + 4)) * (G * (2 * c + 7)) := by
        grind
      rw [e5]; rw [e6] at a2; rw [e7] at a1
      exact Nat.le_trans a2 a1

/-- `∏_{j=1}^r (1 - 2^{-(2j-1)}) ≥ 5/12`: `5 · 2^{r²} ≤ 12 · g r`. -/
theorem g_bound (r : Nat) : 5 * 2 ^ (r * r) ≤ 12 * g r := by
  cases r with
  | zero => decide
  | succ k =>
      have h := g_invariant k
      have hp : 0 < 4 ^ (k + 1) := Nat.lt_of_lt_of_le (by decide) (Nat.one_le_pow _ _ (by decide))
      have : 4 ^ (k + 1) * (5 * 2 ^ ((k + 1) * (k + 1))) ≤ 4 ^ (k + 1) * (12 * g (k + 1)) := by
        calc 4 ^ (k + 1) * (5 * 2 ^ ((k + 1) * (k + 1)))
            = 5 * 4 ^ (k + 1) * 2 ^ ((k + 1) * (k + 1)) := by grind
          _ ≤ (5 * 4 ^ (k + 1) + 4) * 2 ^ ((k + 1) * (k + 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          _ ≤ 12 * 4 ^ (k + 1) * g (k + 1) := h
          _ = 4 ^ (k + 1) * (12 * g (k + 1)) := by grind
      exact Nat.le_of_mul_le_mul_left this hp

/-- `b_{2r} ≥ 5/12`, with `2r(2r+1)/2 = r(2r+1)`. -/
theorem nonsingular_even (r : Nat) : 5 * 2 ^ (r * (2 * r + 1)) ≤ 12 * s (2 * r) := by
  rw [(s_closed r).1]
  have h := Nat.mul_le_mul_left (2 ^ (r * (r + 1))) (g_bound r)
  have e : r * (2 * r + 1) = r * (r + 1) + r * r := by grind
  rw [e, Nat.pow_add]
  calc 5 * (2 ^ (r * (r + 1)) * 2 ^ (r * r)) = 2 ^ (r * (r + 1)) * (5 * 2 ^ (r * r)) := by grind
    _ ≤ 2 ^ (r * (r + 1)) * (12 * g r) := h
    _ = 12 * (2 ^ (r * (r + 1)) * g r) := by grind

/-- `b_{2r+1} ≥ 5/12`, with `(2r+1)(2r+2)/2 = (2r+1)(r+1)`. -/
theorem nonsingular_odd (r : Nat) : 5 * 2 ^ ((2 * r + 1) * (r + 1)) ≤ 12 * s (2 * r + 1) := by
  rw [(s_closed r).2]
  have h := Nat.mul_le_mul_left (2 ^ (r * (r + 1))) (g_bound (r + 1))
  have e : (2 * r + 1) * (r + 1) = r * (r + 1) + (r + 1) * (r + 1) := by grind
  rw [e, Nat.pow_add]
  calc 5 * (2 ^ (r * (r + 1)) * 2 ^ ((r + 1) * (r + 1)))
        = 2 ^ (r * (r + 1)) * (5 * 2 ^ ((r + 1) * (r + 1))) := by grind
    _ ≤ 2 ^ (r * (r + 1)) * (12 * g (r + 1)) := h
    _ = 12 * (2 ^ (r * (r + 1)) * g (r + 1)) := by grind

end VertexMinor
