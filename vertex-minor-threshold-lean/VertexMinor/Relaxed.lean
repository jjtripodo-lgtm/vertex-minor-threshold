import VertexMinor.GaussProduct
import VertexMinor.Constants
/-!
# Lemma `relaxed`, Lemma `orthrelaxed` and the first-moment count, in integers

All statements are cross-multiplied so that they live in `Nat`.

* `M n = ∏_{i=1}^n (2^i+1)` (symplectic Lagrangian count `T_n`, from `Constants`),
  so `p_w = M (n-w) / M n`;
* `NO n = ∏_{i=0}^{n-1} (2^i+1)` (maximal singular subspaces of the hyperbolic quadric),
  so `p'_w = NO (n-w) / NO n`;
* `Q s = 2^{s(s+1)/2}` (from `Constants`) and `Qm s = 2^{s(s-1)/2}`.

Main results (paper notation `r₀ = n-h`, `μ = [n,k] p_k`, `f_h(s) = s(2k-h) - (3s²-s)/2`):

* `relaxed_ratio`: `[n-k,k] p_{2k} ≤ [n,k] p_k²` (the product of factors `≤ 1`);
* `relaxed_bound`: with `c·b ≤ 1` dropped, the term of the exact pair law at `l = k` is
  at most `192 μ² 2^{f_h(s)}`;
* `relaxed_zero`: at `s = 0` the term is at most `[n,k][n-k,k] p_{2k} ≤ μ²`;
* the orthogonal versions `relaxed_ratio_orth`, `relaxed_bound_orth` (`192 μ'² 2^{f_h(s)-s}`),
  `relaxed_zero_orth`;
* `first_moment_count`: `μ_k ≤ 4 · 2^{-k(k+1)/2}` (Lemma `first`).
-/
namespace VertexMinor

/-! ## Products -/

/-- `Pp a k = ∏_{i<k} (2^{a-i} + 1)`, so that `M a = Pp a k · M (a-k)`. -/
def Pp (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Pp a k * (2 ^ (a - k) + 1)

/-- `NO m = ∏_{i=0}^{m-1} (2^i + 1)`. -/
def NO : Nat → Nat
  | 0 => 1
  | m + 1 => NO m * (2 ^ m + 1)

/-- `PO a k = ∏_{i<k} (2^{a-1-i} + 1)`, so that `NO a = PO a k · NO (a-k)`. -/
def PO (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => PO a k * (2 ^ (a - k - 1) + 1)

/-- `Qm s = ∏_{i<s} 2^i = 2^{s(s-1)/2}`. -/
def Qm : Nat → Nat
  | 0 => 1
  | s + 1 => Qm s * 2 ^ s

theorem M_split (a : Nat) : ∀ k, k ≤ a → M a = Pp a k * M (a - k)
  | 0, _ => by simp [Pp]
  | k + 1, h => by
      rw [M_split a k (by omega)]
      obtain ⟨c, hc⟩ : ∃ c, a - k = c + 1 := ⟨a - k - 1, by omega⟩
      have e : a - (k + 1) = c := by omega
      rw [hc, e]
      show Pp a k * (M c * (2 ^ (c + 1) + 1)) = Pp a k * (2 ^ (a - k) + 1) * M c
      rw [hc]; ac_rfl

theorem NO_split (a : Nat) : ∀ k, k ≤ a → NO a = PO a k * NO (a - k)
  | 0, _ => by simp [PO]
  | k + 1, h => by
      rw [NO_split a k (by omega)]
      obtain ⟨c, hc⟩ : ∃ c, a - k = c + 1 := ⟨a - k - 1, by omega⟩
      have e : a - (k + 1) = c := by omega
      have e' : a - k - 1 = c := by omega
      rw [hc, e]
      show PO a k * (NO c * (2 ^ c + 1)) = PO a k * (2 ^ (a - k - 1) + 1) * NO c
      rw [e']; ac_rfl

theorem Q_mul_Qm : ∀ s, Q s * Qm s = 2 ^ (s * s)
  | 0 => rfl
  | s + 1 => by
      show Q s * 2 ^ (s + 1) * (Qm s * 2 ^ s) = 2 ^ ((s + 1) * (s + 1))
      have ih := Q_mul_Qm s
      have e : (s + 1) * (s + 1) = s * s + (s + 1) + s := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      calc Q s * 2 ^ (s + 1) * (Qm s * 2 ^ s) = Q s * Qm s * 2 ^ (s + 1) * 2 ^ s := by ac_rfl
        _ = 2 ^ ((s + 1) * (s + 1)) := by rw [ih, ← Nat.pow_add, ← Nat.pow_add, e]

theorem Qm_eq (s : Nat) : Qm s = 2 ^ (s * (s - 1) / 2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      show Qm s * 2 ^ s = _
      rw [ih, ← Nat.pow_add]; congr 1
      have e : (s + 1) * (s + 1 - 1) = s * (s - 1) + s * 2 := by
        cases s with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.succ_mul]; grind
      rw [e, Nat.add_mul_div_right _ _ (by decide)]

/-! ## The factor inequalities -/

/-- `(2^x - 1)(2^y + 1) ≤ (2^y - 1)(2^x + 1)` for `x ≤ y`. -/
theorem factor_sym {x y : Nat} (h : x ≤ y) :
    (2 ^ x - 1) * (2 ^ y + 1) ≤ (2 ^ y - 1) * (2 ^ x + 1) := by
  have hxy : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) h
  have h1 := @Nat.one_le_two_pow x
  generalize 2 ^ x = A at *
  generalize 2 ^ y = B at *
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 : a * (b + 1 + 1) = a * b + 2 * a := by grind
  have e2 : b * (a + 1 + 1) = a * b + 2 * b := by grind
  omega

/-- `(2^x - 1)(2^{y-1} + 1) ≤ (2^y - 1)(2^{x-1} + 1)` for `1 ≤ x ≤ y`; this is
`(a-1)(b+2) ≤ (b-1)(a+2) ⇔ 3a ≤ 3b` with `a = 2^x`, `b = 2^y`. -/
theorem factor_orth {x y : Nat} (h0 : 1 ≤ x) (h : x ≤ y) :
    (2 ^ x - 1) * (2 ^ (y - 1) + 1) ≤ (2 ^ y - 1) * (2 ^ (x - 1) + 1) := by
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  have hxy : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := @Nat.one_le_two_pow x
  generalize 2 ^ x = A at *
  generalize 2 ^ y = B at *
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have e1 : (a + 1) * 2 - 1 = 2 * a + 1 := by omega
  have e2 : (b + 1) * 2 - 1 = 2 * b + 1 := by omega
  rw [e1, e2]
  have e3 : (2 * a + 1) * (b + 1 + 1) = 2 * (a * b) + 4 * a + b + 2 := by grind
  have e4 : (2 * b + 1) * (a + 1 + 1) = 2 * (a * b) + 4 * b + a + 2 := by grind
  omega

theorem ratio_prod (a b : Nat) (hab : a ≤ b) : ∀ k, k ≤ a →
    falling a k * Pp b k ≤ falling b k * Pp a k
  | 0, _ => by simp [falling, Pp]
  | k + 1, hk => by
      have ih := ratio_prod a b hab k (by omega)
      have hf := factor_sym (x := a - k) (y := b - k) (by omega)
      show falling a k * (2 ^ (a - k) - 1) * (Pp b k * (2 ^ (b - k) + 1))
          ≤ falling b k * (2 ^ (b - k) - 1) * (Pp a k * (2 ^ (a - k) + 1))
      have := Nat.mul_le_mul ih hf
      calc falling a k * (2 ^ (a - k) - 1) * (Pp b k * (2 ^ (b - k) + 1))
          = falling a k * Pp b k * ((2 ^ (a - k) - 1) * (2 ^ (b - k) + 1)) := by ac_rfl
        _ ≤ falling b k * Pp a k * ((2 ^ (b - k) - 1) * (2 ^ (a - k) + 1)) := this
        _ = falling b k * (2 ^ (b - k) - 1) * (Pp a k * (2 ^ (a - k) + 1)) := by ac_rfl

theorem ratio_prod_orth (a b : Nat) (hab : a ≤ b) : ∀ k, k ≤ a →
    falling a k * PO b k ≤ falling b k * PO a k
  | 0, _ => by simp [falling, PO]
  | k + 1, hk => by
      have ih := ratio_prod_orth a b hab k (by omega)
      have hf := factor_orth (x := a - k) (y := b - k) (by omega) (by omega)
      show falling a k * (2 ^ (a - k) - 1) * (PO b k * (2 ^ (b - k - 1) + 1))
          ≤ falling b k * (2 ^ (b - k) - 1) * (PO a k * (2 ^ (a - k - 1) + 1))
      have := Nat.mul_le_mul ih hf
      calc falling a k * (2 ^ (a - k) - 1) * (PO b k * (2 ^ (b - k - 1) + 1))
          = falling a k * PO b k * ((2 ^ (a - k) - 1) * (2 ^ (b - k - 1) + 1)) := by ac_rfl
        _ ≤ falling b k * PO a k * ((2 ^ (b - k) - 1) * (2 ^ (a - k - 1) + 1)) := this
        _ = falling b k * (2 ^ (b - k) - 1) * (PO a k * (2 ^ (a - k - 1) + 1)) := by ac_rfl

/-! ## The last ratio of Lemma `relaxed`: `[n-k,k] p_{2k} ≤ [n,k] p_k²` -/

theorem relaxed_ratio (n k : Nat) (h : 2 * k ≤ n) :
    gb (n - k) k * M (n - 2 * k) * M n ≤ gb n k * (M (n - k) * M (n - k)) := by
  have s1 := M_split n k (by omega)
  have s2 := M_split (n - k) k (by omega)
  rw [show n - k - k = n - 2 * k by omega] at s2
  have r := ratio_prod (n - k) n (by omega) k (by omega)
  rw [← gb_mul_D, ← gb_mul_D] at r
  have r' : gb (n - k) k * Pp n k ≤ gb n k * Pp (n - k) k := by
    refine Nat.le_of_mul_le_mul_left ?_ (D_pos k)
    calc D k * (gb (n - k) k * Pp n k) = gb (n - k) k * D k * Pp n k := by ac_rfl
      _ ≤ gb n k * D k * Pp (n - k) k := r
      _ = D k * (gb n k * Pp (n - k) k) := by ac_rfl
  calc gb (n - k) k * M (n - 2 * k) * M n
      = (gb (n - k) k * Pp n k) * (M (n - 2 * k) * M (n - k)) := by rw [s1]; ac_rfl
    _ ≤ (gb n k * Pp (n - k) k) * (M (n - 2 * k) * M (n - k)) := Nat.mul_le_mul_right _ r'
    _ = gb n k * (M (n - k) * M (n - k)) := by rw [s2]; ac_rfl

theorem relaxed_ratio_orth (n k : Nat) (h : 2 * k ≤ n) :
    gb (n - k) k * NO (n - 2 * k) * NO n ≤ gb n k * (NO (n - k) * NO (n - k)) := by
  have s1 := NO_split n k (by omega)
  have s2 := NO_split (n - k) k (by omega)
  rw [show n - k - k = n - 2 * k by omega] at s2
  have r := ratio_prod_orth (n - k) n (by omega) k (by omega)
  rw [← gb_mul_D, ← gb_mul_D] at r
  have r' : gb (n - k) k * PO n k ≤ gb n k * PO (n - k) k := by
    refine Nat.le_of_mul_le_mul_left ?_ (D_pos k)
    calc D k * (gb (n - k) k * PO n k) = gb (n - k) k * D k * PO n k := by ac_rfl
      _ ≤ gb n k * D k * PO (n - k) k := r
      _ = D k * (gb n k * PO (n - k) k) := by ac_rfl
  calc gb (n - k) k * NO (n - 2 * k) * NO n
      = (gb (n - k) k * PO n k) * (NO (n - 2 * k) * NO (n - k)) := by rw [s1]; ac_rfl
    _ ≤ (gb n k * PO (n - k) k) * (NO (n - 2 * k) * NO (n - k)) := Nat.mul_le_mul_right _ r'
    _ = gb n k * (NO (n - k) * NO (n - k)) := by rw [s2]; ac_rfl

/-! ## Containment-probability ratios `p_{2k-s}/p_{2k}` -/

/-- `∏_{i=m+1}^{m+s} (2^i+1) ≤ 2^{sm} ∏_{i=1}^{s} (2^i+1)`, termwise. -/
theorem M_add_le (m : Nat) : ∀ s, M (m + s) ≤ 2 ^ (s * m) * M s * M m
  | 0 => by simp [M]
  | s + 1 => by
      have ih := M_add_le m s
      show M (m + s) * (2 ^ (m + s + 1) + 1) ≤ 2 ^ ((s + 1) * m) * (M s * (2 ^ (s + 1) + 1)) * M m
      have hf : 2 ^ (m + s + 1) + 1 ≤ 2 ^ m * (2 ^ (s + 1) + 1) := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_one, show m + (s + 1) = m + s + 1 by omega]
        have := @Nat.one_le_two_pow m; omega
      have := Nat.mul_le_mul ih hf
      calc _ ≤ 2 ^ (s * m) * M s * M m * (2 ^ m * (2 ^ (s + 1) + 1)) := this
        _ = _ := by rw [Nat.succ_mul, Nat.pow_add 2 (s * m) m]; ac_rfl

/-- `p_{2k-s}/p_{2k} ≤ 3 · 2^{s(n-2k) + s(s+1)/2}`, with `m = n - 2k`. -/
theorem M_add_bound (m s : Nat) : M (m + s) ≤ 3 * 2 ^ (s * m) * Q s * M m := by
  have h1 := M_add_le m s
  have h2 := Nat.mul_le_mul_right (M m) (Nat.mul_le_mul_left (2 ^ (s * m)) (graph_patch_const s))
  calc M (m + s) ≤ 2 ^ (s * m) * M s * M m := h1
    _ ≤ 2 ^ (s * m) * (3 * Q s) * M m := h2
    _ = 3 * 2 ^ (s * m) * Q s * M m := by ac_rfl

theorem NO_add_le (m : Nat) : ∀ s, NO (m + 1 + s) ≤ 2 ^ (s * m) * M s * NO (m + 1)
  | 0 => by simp [M]
  | s + 1 => by
      have ih := NO_add_le m s
      show NO (m + 1 + s) * (2 ^ (m + 1 + s) + 1)
          ≤ 2 ^ ((s + 1) * m) * (M s * (2 ^ (s + 1) + 1)) * NO (m + 1)
      have hf : 2 ^ (m + 1 + s) + 1 ≤ 2 ^ m * (2 ^ (s + 1) + 1) := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_one, show m + (s + 1) = m + 1 + s by omega]
        have := @Nat.one_le_two_pow m; omega
      have := Nat.mul_le_mul ih hf
      calc _ ≤ 2 ^ (s * m) * M s * NO (m + 1) * (2 ^ m * (2 ^ (s + 1) + 1)) := this
        _ = _ := by rw [Nat.succ_mul, Nat.pow_add 2 (s * m) m]; ac_rfl

/-- `p'_{2k-s}/p'_{2k} ≤ 3 · 2^{s(n-2k) + s(s-1)/2}` for `n - 2k = m + 1 ≥ 1`
(stated as `≤ 3 · 2^{s m} · 2^{s(s+1)/2}`). -/
theorem NO_add_bound (m s : Nat) : NO (m + 1 + s) ≤ 3 * 2 ^ (s * m) * Q s * NO (m + 1) := by
  have h1 := NO_add_le m s
  have h2 := Nat.mul_le_mul_right (NO (m + 1))
    (Nat.mul_le_mul_left (2 ^ (s * m)) (graph_patch_const s))
  calc NO (m + 1 + s) ≤ 2 ^ (s * m) * M s * NO (m + 1) := h1
    _ ≤ 2 ^ (s * m) * (3 * Q s) * NO (m + 1) := h2
    _ = 3 * 2 ^ (s * m) * Q s * NO (m + 1) := by ac_rfl

/-! ## The three counting estimates -/

/-- Count of `C`: `[r₀,s][h,k-s] 2^{(r₀-s)(k-s)} ≤ 16 · 2^{-s(h-k+s)} [n,k]`, written with
`r₀ = s + a`, `h = t + b`, `k = s + t` (so `h - k + s = b`, `n - k = a + b`). -/
theorem C_count (s t a b : Nat) :
    gb (s + a) s * gb (t + b) t * 2 ^ (a * t) * 2 ^ (s * b)
      ≤ 16 * gb (s + t + (a + b)) (s + t) := by
  have u1 := gb_upper (s + a) s (by omega)
  have u2 := gb_upper (t + b) t (by omega)
  have l := gb_lower (s + t + (a + b)) (s + t) (by omega)
  rw [show s + a - s = a by omega] at u1
  rw [show t + b - t = b by omega] at u2
  rw [show s + t + (a + b) - (s + t) = a + b by omega] at l
  have e : (s + t) * (a + b) = s * a + t * b + a * t + s * b := by grind
  rw [e, Nat.pow_add, Nat.pow_add, Nat.pow_add] at l
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u1 u2) (Nat.le_refl (2 ^ (a * t))))
    (Nat.le_refl (2 ^ (s * b)))
  calc _ ≤ 4 * 2 ^ (s * a) * (4 * 2 ^ (t * b)) * 2 ^ (a * t) * 2 ^ (s * b) := this
    _ = 4 * 4 * (2 ^ (s * a) * 2 ^ (t * b) * 2 ^ (a * t) * 2 ^ (s * b)) := by ac_rfl
    _ ≤ 16 * gb (s + t + (a + b)) (s + t) := Nat.mul_le_mul_left _ l

/-- Count of `D`: `[h-k+s, k-s] 2^{(r₀-s)(k-s)} ≤ [n-k, k-s]`. -/
theorem D_count (t a b : Nat) : gb b t * 2 ^ (a * t) ≤ gb (a + b) t := by
  have := gb_shift b t a
  rwa [Nat.add_comm b a] at this

/-- `[n-k,k-s]/[n-k,k] ≤ 4 · 2^{-s(n-3k+s)}`, written with `k = s + t`, `n - 2k = c`. -/
theorem shift_ratio (s t c : Nat) :
    gb (s + t + c) t * 2 ^ (s * c) ≤ 4 * 2 ^ (s * t) * gb (s + t + c) (s + t) := by
  have u := gb_upper (s + t + c) t (by omega)
  have l := gb_lower (s + t + c) (s + t) (by omega)
  rw [show s + t + c - t = s + c by omega] at u
  rw [show s + t + c - (s + t) = c by omega] at l
  have e : t * (s + c) + s * c = s * t + (s + t) * c := by grind
  calc gb (s + t + c) t * 2 ^ (s * c) ≤ 4 * 2 ^ (t * (s + c)) * 2 ^ (s * c) :=
        Nat.mul_le_mul_right _ u
    _ = 4 * (2 ^ (s * t) * 2 ^ ((s + t) * c)) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, e, Nat.pow_add]
    _ ≤ 4 * (2 ^ (s * t) * gb (s + t + c) (s + t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)
    _ = 4 * 2 ^ (s * t) * gb (s + t + c) (s + t) := by ac_rfl

/-! ## Lemma `relaxed` -/

/-- **Lemma `relaxed`** (symplectic, with `c_{n-2k+s} b_{h-2k+2s} ≤ 1` dropped). The term of the
exact pair law at `l = k`,
`[r₀,s] [h,k-s] [h-k+s,k-s] 2^{2(r₀-s)(k-s)} p_{2k-s}`, is at most `192 μ² 2^{f_h(s)}` where
`μ = [n,k] p_k`, `p_w = M(n-w)/M n` and
`f_h(s) = sk - s(h-k+s) - s(s-1)/2`. Cross-multiplied:
`term · M n · 2^{s(h-k+s)} · 2^{s(s-1)/2} ≤ 192 [n,k]² M(n-k)² 2^{sk}`. -/
theorem relaxed_bound (n k h s : Nat) (hn : 2 * k ≤ n) (hs : s ≤ k) (hh : h ≤ n) :
    gb (n - h) s * gb h (k - s) * gb (h - (k - s)) (k - s)
        * (2 ^ ((n - h - s) * (k - s)) * 2 ^ ((n - h - s) * (k - s)))
        * M (n - (2 * k - s)) * M n * 2 ^ (s * (h - (k - s))) * Qm s
      ≤ 192 * gb n k * gb n k * (M (n - k) * M (n - k)) * 2 ^ (s * k) := by
  by_cases h1 : s ≤ n - h
  · by_cases h2 : k - s ≤ h
    · obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
      obtain ⟨a, ha⟩ : ∃ a, n - h = s + a := ⟨n - h - s, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, h = t + b := ⟨h - t, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, n - 2 * (s + t) = c := ⟨_, rfl⟩
      have hab : a + b = s + t + c := by omega
      have en : n = s + t + (a + b) := by omega
      have e1 : s + t - s = t := by omega
      have e2 : h - t = b := by omega
      have e3 : n - h - s = a := by omega
      have e4 : n - (2 * (s + t) - s) = c + s := by omega
      have e5 : n - (s + t) = a + b := by omega
      have e6 : n - 2 * (s + t) = c := hc
      rw [e1, e2, e3, e4, ha, hb]
      -- the five estimates
      have C := C_count s t a b
      have Dc := D_count t a b
      have R3 := shift_ratio s t c
      have R4 := M_add_bound c s
      have R5 := relaxed_ratio n (s + t) hn
      rw [e5, e6] at R5
      rw [← en] at C
      rw [show s + t + c = a + b by omega] at R3
      rw [e5]
      have QQ : Q s * Qm s * 2 ^ (s * t) = 2 ^ (s * (s + t)) := by
        rw [Q_mul_Qm, ← Nat.pow_add, Nat.mul_add]
      generalize gb (s + a) s = G1 at *
      generalize gb (t + b) t = G2 at *
      generalize gb b t = G3 at *
      generalize gb (a + b) t = E at *
      generalize gb (a + b) (s + t) = F at *
      generalize gb n (s + t) = G at *
      generalize 2 ^ (a * t) = X at *
      generalize 2 ^ (s * b) = Y at *
      generalize 2 ^ (s * c) = Z at *
      generalize 2 ^ (s * t) = W at *
      generalize 2 ^ (s * (s + t)) = V at *
      generalize M (c + s) = Mcs at *
      generalize M c = Mc at *
      generalize M n = Mn at *
      generalize M (a + b) = Mk at *
      generalize Q s = Qs at *
      generalize Qm s = Qms at *
      calc G1 * G2 * G3 * (X * X) * Mcs * Mn * Y * Qms
          = (G1 * G2 * X * Y) * (G3 * X) * Mcs * Mn * Qms := by ac_rfl
        _ ≤ (16 * G) * E * (3 * Z * Qs * Mc) * Mn * Qms :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul C Dc) R4))
        _ = 48 * G * (E * Z) * (Qs * Qms) * Mc * Mn := by ac_rfl
        _ ≤ 48 * G * (4 * W * F) * (Qs * Qms) * Mc * Mn :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ R3)))
        _ = 192 * G * (Qs * Qms * W) * (F * Mc * Mn) := by ac_rfl
        _ ≤ 192 * G * (Qs * Qms * W) * (G * (Mk * Mk)) := Nat.mul_le_mul_left _ R5
        _ = 192 * G * G * (Mk * Mk) * V := by rw [← QQ]; ac_rfl
    · rw [gb_eq_zero h (k - s) (by omega)]; simp
  · rw [gb_eq_zero (n - h) s (by omega)]; simp

/-- **Lemma `orthrelaxed`**: as `relaxed_bound` with `p'` (`NO`) in place of `p` (`M`), for
`n ≥ 2k+1`; the extra factor `2^s` on the left is the gain `2^{f_h(s)-s}`. -/
theorem relaxed_bound_orth (n k h s : Nat) (hn : 2 * k + 1 ≤ n) (hs : s ≤ k) (hh : h ≤ n) :
    gb (n - h) s * gb h (k - s) * gb (h - (k - s)) (k - s)
        * (2 ^ ((n - h - s) * (k - s)) * 2 ^ ((n - h - s) * (k - s)))
        * NO (n - (2 * k - s)) * NO n * 2 ^ (s * (h - (k - s))) * Qm s * 2 ^ s
      ≤ 192 * gb n k * gb n k * (NO (n - k) * NO (n - k)) * 2 ^ (s * k) := by
  by_cases h1 : s ≤ n - h
  · by_cases h2 : k - s ≤ h
    · obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
      obtain ⟨a, ha⟩ : ∃ a, n - h = s + a := ⟨n - h - s, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, h = t + b := ⟨h - t, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, n - 2 * (s + t) = c + 1 := ⟨n - 2 * (s + t) - 1, by omega⟩
      have hab : a + b = s + t + (c + 1) := by omega
      have en : n = s + t + (a + b) := by omega
      have e1 : s + t - s = t := by omega
      have e2 : h - t = b := by omega
      have e3 : n - h - s = a := by omega
      have e4 : n - (2 * (s + t) - s) = c + 1 + s := by omega
      have e5 : n - (s + t) = a + b := by omega
      rw [e1, e2, e3, e4, ha, hb]
      have C := C_count s t a b
      have Dc := D_count t a b
      have R3 := shift_ratio s t (c + 1)
      have R4 := NO_add_bound c s
      have R5 := relaxed_ratio_orth n (s + t) (by omega)
      rw [e5, hc] at R5
      rw [← en] at C
      rw [show s + t + (c + 1) = a + b by omega] at R3
      rw [e5]
      have QQ : Q s * Qm s * 2 ^ (s * t) = 2 ^ (s * (s + t)) := by
        rw [Q_mul_Qm, ← Nat.pow_add, Nat.mul_add]
      have ZZ : 2 ^ (s * (c + 1)) = 2 ^ (s * c) * 2 ^ s := by
        rw [Nat.mul_succ, Nat.pow_add]
      rw [ZZ] at R3
      generalize gb (s + a) s = G1 at *
      generalize gb (t + b) t = G2 at *
      generalize gb b t = G3 at *
      generalize gb (a + b) t = E at *
      generalize gb (a + b) (s + t) = F at *
      generalize gb n (s + t) = G at *
      generalize 2 ^ (a * t) = X at *
      generalize 2 ^ (s * b) = Y at *
      generalize 2 ^ (s * c) = Z at *
      generalize 2 ^ s = S at *
      generalize 2 ^ (s * t) = W at *
      generalize 2 ^ (s * (s + t)) = V at *
      generalize NO (c + 1 + s) = Mcs at *
      generalize NO (c + 1) = Mc at *
      generalize NO n = Mn at *
      generalize NO (a + b) = Mk at *
      generalize Q s = Qs at *
      generalize Qm s = Qms at *
      calc G1 * G2 * G3 * (X * X) * Mcs * Mn * Y * Qms * S
          = (G1 * G2 * X * Y) * (G3 * X) * Mcs * Mn * Qms * S := by ac_rfl
        _ ≤ (16 * G) * E * (3 * Z * Qs * Mc) * Mn * Qms * S :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul C Dc) R4)))
        _ = 48 * G * (E * (Z * S)) * (Qs * Qms) * Mc * Mn := by ac_rfl
        _ ≤ 48 * G * (4 * W * F) * (Qs * Qms) * Mc * Mn :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ R3)))
        _ = 192 * G * (Qs * Qms * W) * (F * Mc * Mn) := by ac_rfl
        _ ≤ 192 * G * (Qs * Qms * W) * (G * (Mk * Mk)) := Nat.mul_le_mul_left _ R5
        _ = 192 * G * G * (Mk * Mk) * V := by rw [← QQ]; ac_rfl
    · rw [gb_eq_zero h (k - s) (by omega)]; simp
  · rw [gb_eq_zero (n - h) s (by omega)]; simp

/-- **Lemma `relaxed`, `s = 0`**: the term is at most `[n,k][n-k,k] p_{2k} ≤ μ²`. -/
theorem relaxed_zero (n k h : Nat) (hn : 2 * k ≤ n) (hh : h ≤ n) :
    gb h k * gb (h - k) k * (2 ^ ((n - h) * k) * 2 ^ ((n - h) * k)) * M (n - 2 * k) * M n
      ≤ gb n k * gb (n - k) k * M (n - 2 * k) * M n
    ∧ gb n k * gb (n - k) k * M (n - 2 * k) * M n
      ≤ gb n k * gb n k * (M (n - k) * M (n - k)) := by
  refine ⟨?_, ?_⟩
  · have c1 := gb_shift h k (n - h)
    have c2 := gb_shift (h - k) k (n - h)
    rw [show h + (n - h) = n by omega, Nat.mul_comm (n - h) k] at c1
    rw [Nat.mul_comm (n - h) k] at c2
    rw [Nat.mul_comm (n - h) k]
    by_cases hk : k ≤ h
    · rw [show h - k + (n - h) = n - k by omega] at c2
      have := Nat.mul_le_mul c1 c2
      calc gb h k * gb (h - k) k * (2 ^ (k * (n - h)) * 2 ^ (k * (n - h))) * M (n - 2 * k) * M n
          = gb h k * 2 ^ (k * (n - h)) * (gb (h - k) k * 2 ^ (k * (n - h)))
              * M (n - 2 * k) * M n := by ac_rfl
        _ ≤ gb n k * gb (n - k) k * M (n - 2 * k) * M n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    · rw [gb_eq_zero h k (by omega)]; simp
  · have := Nat.mul_le_mul_left (gb n k) (relaxed_ratio n k hn)
    calc gb n k * gb (n - k) k * M (n - 2 * k) * M n
        = gb n k * (gb (n - k) k * M (n - 2 * k) * M n) := by ac_rfl
      _ ≤ gb n k * (gb n k * (M (n - k) * M (n - k))) := this
      _ = gb n k * gb n k * (M (n - k) * M (n - k)) := by ac_rfl

theorem relaxed_zero_orth (n k h : Nat) (hn : 2 * k ≤ n) (hh : h ≤ n) :
    gb h k * gb (h - k) k * (2 ^ ((n - h) * k) * 2 ^ ((n - h) * k)) * NO (n - 2 * k) * NO n
      ≤ gb n k * gb (n - k) k * NO (n - 2 * k) * NO n
    ∧ gb n k * gb (n - k) k * NO (n - 2 * k) * NO n
      ≤ gb n k * gb n k * (NO (n - k) * NO (n - k)) := by
  refine ⟨?_, ?_⟩
  · have c1 := gb_shift h k (n - h)
    have c2 := gb_shift (h - k) k (n - h)
    rw [show h + (n - h) = n by omega, Nat.mul_comm (n - h) k] at c1
    rw [Nat.mul_comm (n - h) k] at c2
    rw [Nat.mul_comm (n - h) k]
    by_cases hk : k ≤ h
    · rw [show h - k + (n - h) = n - k by omega] at c2
      have := Nat.mul_le_mul c1 c2
      calc gb h k * gb (h - k) k * (2 ^ (k * (n - h)) * 2 ^ (k * (n - h))) * NO (n - 2 * k) * NO n
          = gb h k * 2 ^ (k * (n - h)) * (gb (h - k) k * 2 ^ (k * (n - h)))
              * NO (n - 2 * k) * NO n := by ac_rfl
        _ ≤ gb n k * gb (n - k) k * NO (n - 2 * k) * NO n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    · rw [gb_eq_zero h k (by omega)]; simp
  · have := Nat.mul_le_mul_left (gb n k) (relaxed_ratio_orth n k hn)
    calc gb n k * gb (n - k) k * NO (n - 2 * k) * NO n
        = gb n k * (gb (n - k) k * NO (n - 2 * k) * NO n) := by ac_rfl
      _ ≤ gb n k * (gb n k * (NO (n - k) * NO (n - k))) := this
      _ = gb n k * gb n k * (NO (n - k) * NO (n - k)) := by ac_rfl

/-- The constraint `h ≥ k + l - 2s` of Lemma `exactpair` (at `l = k`): the `D`-count
factor `[h-k+s, k-s]` vanishes when `h + 2s < 2k`. -/
theorem close_vanish (k h s : Nat) (hs : s ≤ k) (h' : h + 2 * s < 2 * k) :
    gb (h - (k - s)) (k - s) = 0 := gb_eq_zero _ _ (by omega)

/-! ## Lemma `first`: `μ_k ≤ 4 · 2^{-k(k+1)/2}` -/

theorem Pp_lower (n : Nat) : ∀ k, k ≤ n → 2 ^ (k * (n - k)) * Q k ≤ Pp n k
  | 0, _ => by simp [Q, Pp]
  | k + 1, hk => by
      have ih := Pp_lower n k (by omega)
      show 2 ^ ((k + 1) * (n - (k + 1))) * (Q k * 2 ^ (k + 1)) ≤ Pp n k * (2 ^ (n - k) + 1)
      obtain ⟨c, rfl⟩ : ∃ c, n = k + 1 + c := ⟨n - (k + 1), by omega⟩
      have e1 : k + 1 + c - (k + 1) = c := by omega
      have e2 : k + 1 + c - k = c + 1 := by omega
      rw [e2] at ih
      rw [e1, e2]
      have e : 2 ^ ((k + 1) * c) * (Q k * 2 ^ (k + 1)) = 2 ^ (k * (c + 1)) * Q k * 2 ^ (c + 1) := by
        rw [Nat.mul_comm (Q k), ← Nat.mul_assoc, ← Nat.pow_add,
          show (k + 1) * c + (k + 1) = k * (c + 1) + (c + 1) by grind, Nat.pow_add]; ac_rfl
      rw [e]
      exact Nat.mul_le_mul ih (Nat.le_succ _)

/-- `[n,k] p_k · 2^{k(k+1)/2} ≤ 4`, i.e. `[n,k] M(n-k) Q k ≤ 4 M n`. -/
theorem first_moment_count (n k : Nat) (hk : k ≤ n) : gb n k * M (n - k) * Q k ≤ 4 * M n := by
  have u := gb_upper n k hk
  have l := Pp_lower n k hk
  have s := M_split n k hk
  calc gb n k * M (n - k) * Q k ≤ 4 * 2 ^ (k * (n - k)) * M (n - k) * Q k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)
    _ = 4 * (2 ^ (k * (n - k)) * Q k) * M (n - k) := by ac_rfl
    _ ≤ 4 * Pp n k * M (n - k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l)
    _ = 4 * M n := by rw [s]; ac_rfl

end VertexMinor
