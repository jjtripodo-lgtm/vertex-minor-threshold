import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
/-!
# The probability steps, over a finite uniform space

The random Lagrangian (or graph) lives on a finite set with the uniform measure, so every
probability step of the paper is a statement about finite averages. Here `Ω` is any finite
type, `E f = (∑ f)/|Ω|`, `Pr A = |A|/|Ω|`, `Var f = E (f - E f)²`.

* `var_eq`: `Var f = E f² - (E f)²`;
* `second_moment`: `Pr(Y = 0) · (E Y)² ≤ Var Y` (Chebyshev at zero; in fact the
  Paley–Zygmund/Cauchy–Schwarz form), and `chebyshev_event` for any event inside `{Y = 0}`
  (the step `P(F < k) ≤ Var Y_k / λ_k²`);
* `var_ratio_identity`: `Var Y/λ² = 1/λ + E[Y(Y-1)]/λ² - 1`;
* `var_le_quarter`, `l2_triangle`, `var_clip`: the variance clipping
  `Var F ≤ (1/2 + √E(F-F')²)²` when `F'` takes values in an interval of length one, and
  `clip_error`: `E(F-F')² ≤ n² Pr(F ≠ F')` when `|F - F'| ≤ n`;
* `cond_prob_le`, `cond_sq_le`: the graph patch `P(A | 𝓔) ≤ 3 P(A)` and
  `E[(F-c)² | 𝓔] ≤ 3 E(F-c)²` when `P(𝓔) ≥ 1/3`.
-/
namespace VertexMinorMathlib

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Uniform expectation. -/
noncomputable def E (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

/-- Uniform probability. -/
noncomputable def Pr (A : Ω → Prop) [DecidablePred A] : ℝ :=
  ((univ.filter A).card : ℝ) / Fintype.card Ω

noncomputable def Var (f : Ω → ℝ) : ℝ := E fun ω => (f ω - E f) ^ 2

theorem E_add (f g : Ω → ℝ) : E (fun ω => f ω + g ω) = E f + E g := by
  simp only [E, sum_add_distrib, add_div]

theorem E_sub (f g : Ω → ℝ) : E (fun ω => f ω - g ω) = E f - E g := by
  simp only [E, sum_sub_distrib, sub_div]

theorem E_const_mul (c : ℝ) (f : Ω → ℝ) : E (fun ω => c * f ω) = c * E f := by
  simp only [E, ← mul_sum, mul_div_assoc]

theorem E_const (c : ℝ) (hΩ : 0 < Fintype.card Ω) : E (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hΩ.ne'
  simp only [E, sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem card_eq_zero_E (hΩ : Fintype.card Ω = 0) (f : Ω → ℝ) : E f = 0 := by
  simp [E, hΩ]

/-- `E (f - c)² = Var f + (E f - c)²`. -/
theorem E_sq_sub_const (f : Ω → ℝ) (c : ℝ) (hpos : 0 < Fintype.card Ω) :
    E (fun ω => (f ω - c) ^ 2) = Var f + (E f - c) ^ 2 := by
  have e : ∀ ω, (f ω - c) ^ 2 = (f ω - E f) ^ 2 + 2 * (E f - c) * (f ω - E f) + (E f - c) ^ 2 :=
    fun ω => by ring
  simp only [e]
  rw [E_add, E_add, E_const_mul, E_sub, E_const _ hpos, E_const _ hpos]
  simp only [Var]; ring

theorem var_eq (f : Ω → ℝ) : Var f = E (fun ω => f ω ^ 2) - E f ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [Var, card_eq_zero_E h0]
  have := E_sq_sub_const f 0 hpos
  simp only [sub_zero] at this
  linarith

theorem var_nonneg (f : Ω → ℝ) : 0 ≤ Var f := E_nonneg fun _ => sq_nonneg _

/-- **Second moment at zero.** `Pr(Y = 0) · (E Y)² ≤ Var Y`. -/
theorem second_moment (Y : Ω → ℝ) : Pr (fun ω => Y ω = 0) * E Y ^ 2 ≤ Var Y := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [Pr, Var, card_eq_zero_E h0, h0]
  set N : ℝ := ((Fintype.card Ω : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast hpos
  set z : ℝ := ((univ.filter fun ω => Y ω = 0).card : ℝ) with hz
  set S1 := ∑ ω, Y ω
  set S2 := ∑ ω, Y ω ^ 2
  -- Cauchy–Schwarz on the support
  set g : Ω → ℝ := fun ω => if Y ω = 0 then 0 else 1
  have hfg : ∑ ω, Y ω * g ω = S1 := by
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : Y ω = 0 <;> simp [g, h]
  have hg2 : ∑ ω, g ω ^ 2 = N - z := by
    have : ∀ ω, g ω ^ 2 = 1 - (if Y ω = 0 then 1 else 0) := fun ω => by
      by_cases h : Y ω = 0 <;> simp [g, h]
    simp only [this, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have cs := sum_mul_sq_le_sq_mul_sq univ Y g
  rw [hfg, hg2] at cs
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have hzN : z ≤ N := by rw [hz, hN]; exact_mod_cast card_le_univ _
  have hS2 : 0 ≤ S2 := sum_nonneg fun ω _ => sq_nonneg _
  have key : (N + z) * S1 ^ 2 ≤ N ^ 2 * S2 := by
    have := mul_le_mul_of_nonneg_left cs (by linarith : 0 ≤ N + z)
    nlinarith [mul_nonneg (mul_nonneg hz0 hz0) hS2]
  rw [var_eq]
  simp only [Pr, E, div_pow]
  show z / N * (S1 ^ 2 / N ^ 2) ≤ S2 / N - S1 ^ 2 / N ^ 2
  have e : S2 / N - S1 ^ 2 / N ^ 2 - z / N * (S1 ^ 2 / N ^ 2)
      = (N ^ 2 * S2 - (N + z) * S1 ^ 2) / N ^ 3 := by
    field_simp; ring
  have : 0 ≤ (N ^ 2 * S2 - (N + z) * S1 ^ 2) / N ^ 3 :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Chebyshev for an event inside `{Y = 0}`: `Pr(A) · λ² ≤ Var Y`
(the step `P(F < k) ≤ Var Y_k/λ_k²`, since `F < k` forces `Y_k = 0`). -/
theorem chebyshev_event (Y : Ω → ℝ) (A : Ω → Prop) [DecidablePred A]
    (hA : ∀ ω, A ω → Y ω = 0) : Pr A * E Y ^ 2 ≤ Var Y := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (second_moment Y)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hA ω hω

/-- `Var Y/λ² = 1/λ + E[Y(Y-1)]/λ² - 1` for `λ = E Y ≠ 0`. -/
theorem var_ratio_identity (Y : Ω → ℝ) (h : E Y ≠ 0) :
    Var Y / E Y ^ 2 = 1 / E Y + E (fun ω => Y ω * (Y ω - 1)) / E Y ^ 2 - 1 := by
  have e : E (fun ω => Y ω * (Y ω - 1)) = E (fun ω => Y ω ^ 2) - E Y := by
    rw [← E_sub]; congr 1; funext ω; ring
  rw [e, var_eq]; field_simp; ring

/-- A variable with values in `[a, a+1]` has variance at most `1/4`. -/
theorem var_le_quarter (f : Ω → ℝ) (a : ℝ) (h : ∀ ω, a ≤ f ω ∧ f ω ≤ a + 1) :
    Var f ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [Var, card_eq_zero_E h0]
  have h1 := E_sq_sub_const f (a + 1 / 2) hpos
  have h2 : E (fun ω => (f ω - (a + 1 / 2)) ^ 2) ≤ E (fun _ : Ω => (1 / 4 : ℝ)) :=
    E_mono fun ω => by nlinarith [h ω]
  rw [E_const _ hpos] at h2
  nlinarith [sq_nonneg (E f - (a + 1 / 2))]

/-- Triangle inequality in `L²`: `E (u+v)² ≤ (√E u² + √E v²)²`. -/
theorem l2_triangle (u v : Ω → ℝ) :
    E (fun ω => (u ω + v ω) ^ 2)
      ≤ (Real.sqrt (E fun ω => u ω ^ 2) + Real.sqrt (E fun ω => v ω ^ 2)) ^ 2 := by
  set a := E fun ω => u ω ^ 2
  set b := E fun ω => v ω ^ 2
  have ha : 0 ≤ a := E_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := E_nonneg fun _ => sq_nonneg _
  have huv : E (fun ω => u ω * v ω) ≤ Real.sqrt a * Real.sqrt b := by
    rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
    · rw [card_eq_zero_E h0]; positivity
    have cs := sum_mul_sq_le_sq_mul_sq univ u v
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hpos
    have : E (fun ω => u ω * v ω) ^ 2 ≤ a * b := by
      simp only [a, b, E, div_pow]
      rw [div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right cs (by positivity)
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le this
  have e : E (fun ω => (u ω + v ω) ^ 2) = a + 2 * E (fun ω => u ω * v ω) + b := by
    have : (fun ω => (u ω + v ω) ^ 2) = fun ω => (u ω ^ 2 + 2 * (u ω * v ω)) + v ω ^ 2 := by
      funext ω; ring
    rw [this, E_add, E_add, E_const_mul]
  rw [e, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- **Variance clipping.** `Var F ≤ (√Var F' + √E(F-F')²)²`. -/
theorem var_clip (F F' : Ω → ℝ) :
    Var F ≤ (Real.sqrt (Var F') + Real.sqrt (E fun ω => (F ω - F' ω) ^ 2)) ^ 2 := by
  have h1 : Var F ≤ E (fun ω => (F ω - E F') ^ 2) := by
    rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
    · simp [Var, card_eq_zero_E h0]
    rw [E_sq_sub_const _ _ hpos]; nlinarith [sq_nonneg (E F - E F')]
  have h2 := l2_triangle (fun ω => F' ω - E F') (fun ω => F ω - F' ω)
  have e : (fun ω => (F' ω - E F' + (F ω - F' ω)) ^ 2) = fun ω => (F ω - E F') ^ 2 := by
    funext ω; ring
  rw [e] at h2
  exact h1.trans h2

/-- `Var F ≤ (1/2 + √E(F-F')²)²` when `F'` takes values in `[a, a+1]`. -/
theorem var_clip_interval (F F' : Ω → ℝ) (a : ℝ) (h : ∀ ω, a ≤ F' ω ∧ F' ω ≤ a + 1) :
    Var F ≤ (1 / 2 + Real.sqrt (E fun ω => (F ω - F' ω) ^ 2)) ^ 2 := by
  refine (var_clip F F').trans ?_
  have hq : Real.sqrt (Var F') ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (var_le_quarter F' a h)
  have h0 := Real.sqrt_nonneg (Var F')
  have h0' := Real.sqrt_nonneg (E fun ω => (F ω - F' ω) ^ 2)
  nlinarith

/-- `E(F-F')² ≤ n² Pr(B)` when `|F - F'| ≤ n` everywhere and `F = F'` off `B`. -/
theorem clip_error (F F' : Ω → ℝ) (n : ℝ) (B : Ω → Prop) [DecidablePred B]
    (hn : ∀ ω, |F ω - F' ω| ≤ n) (hB : ∀ ω, ¬ B ω → F ω = F' ω) :
    E (fun ω => (F ω - F' ω) ^ 2) ≤ n ^ 2 * Pr B := by
  have pt : ∀ ω, (F ω - F' ω) ^ 2 ≤ n ^ 2 * (if B ω then 1 else 0) := by
    intro ω
    by_cases hb : B ω
    · simp only [hb, if_true, mul_one]
      have := hn ω
      have h0 : 0 ≤ n := (abs_nonneg _).trans this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    · simp [hb, hB ω hb]
  refine (E_mono pt).trans (le_of_eq ?_)
  simp only [E, Pr, ← mul_sum, mul_div_assoc]
  congr 2
  rw [sum_boole]

/-- **Graph patch.** If `Pr 𝓔 ≥ 1/3` then `P(A | 𝓔) ≤ 3 P(A)`. -/
theorem cond_prob_le (A Ev : Ω → Prop) [DecidablePred A] [DecidablePred Ev]
    (hE : (Fintype.card Ω : ℝ) ≤ 3 * (univ.filter Ev).card) :
    ((univ.filter fun ω => A ω ∧ Ev ω).card : ℝ) / (univ.filter Ev).card ≤ 3 * Pr A := by
  rcases Nat.eq_zero_or_pos (univ.filter Ev).card with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hE0 : (0 : ℝ) < (univ.filter Ev).card := by exact_mod_cast hpos
  have hN : (0 : ℝ) < Fintype.card Ω := lt_of_lt_of_le hE0 (by exact_mod_cast card_le_univ _)
  have hAE : ((univ.filter fun ω => A ω ∧ Ev ω).card : ℝ) ≤ (univ.filter A).card := by
    exact_mod_cast card_le_card fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hω.1
  simp only [Pr]
  rw [div_le_iff₀ hE0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hN]
  have hA0 : (0 : ℝ) ≤ (univ.filter A).card := Nat.cast_nonneg _
  nlinarith

/-- Conditional second moments under the patch: `E[(F-c)² | 𝓔] ≤ 3 E(F-c)²`, hence
`Var(F | 𝓔) ≤ 3 Var F` (take `c = E F`; the conditional variance is at most the
conditional second moment about any constant). -/
theorem cond_sq_le (F : Ω → ℝ) (c : ℝ) (Ev : Ω → Prop) [DecidablePred Ev]
    (hE : (Fintype.card Ω : ℝ) ≤ 3 * (univ.filter Ev).card) :
    (∑ ω ∈ univ.filter Ev, (F ω - c) ^ 2) / (univ.filter Ev).card
      ≤ 3 * E (fun ω => (F ω - c) ^ 2) := by
  rcases Nat.eq_zero_or_pos (univ.filter Ev).card with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero]
    exact mul_nonneg (by norm_num) (E_nonneg fun _ => sq_nonneg _)
  have hE0 : (0 : ℝ) < (univ.filter Ev).card := by exact_mod_cast hpos
  have hN : (0 : ℝ) < Fintype.card Ω := lt_of_lt_of_le hE0 (by exact_mod_cast card_le_univ _)
  have hsub : ∑ ω ∈ univ.filter Ev, (F ω - c) ^ 2 ≤ ∑ ω, (F ω - c) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hS : 0 ≤ ∑ ω, (F ω - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [E]
  rw [div_le_iff₀ hE0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hN]
  nlinarith

end VertexMinorMathlib
