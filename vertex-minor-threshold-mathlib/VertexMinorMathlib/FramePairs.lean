import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Sum
/-!
# Counting pairs of frames at a given distance

A frame chooses one of `q` lines at each of `n` coordinates (`q = 3` for all product
Lagrangians, `q = 2` for the `X/Z` frames, `q = ℓ + 1` over `𝔽_ℓ`), so frames are words
`Fin n → α` with `|α| = q`, and the distance of two frames is the number of coordinates where
they differ. We prove

* `card_sphere`: a fixed frame has exactly `C(n,h) (q-1)^h` frames at distance `h`;
* `card_pairs`: there are `N_h = q^n C(n,h) (q-1)^h` ordered pairs at distance `h`,

the counts used in Lemma `first`, Proposition `fm`, Theorem `corank` and Theorem `qudit`.
-/
namespace VertexMinorMathlib

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

set_option linter.unusedSectionVars false

/-- Number of coordinates where two words differ. -/
def wdist {n : ℕ} (x y : Fin n → α) : ℕ := (univ.filter fun i => x i ≠ y i).card

theorem wdist_cons {n : ℕ} (a b : α) (x y : Fin n → α) :
    wdist (Fin.cons a x : Fin (n + 1) → α) (Fin.cons b y)
      = (if a ≠ b then 1 else 0) + wdist x y := by
  unfold wdist
  rw [Fin.card_filter_univ_succ]
  by_cases hab : a = b <;> simp [hab, Fin.cons_succ, add_comm]

theorem card_sphere : ∀ (n : ℕ) (x : Fin n → α) (h : ℕ),
    (univ.filter fun y => wdist x y = h).card = n.choose h * (Fintype.card α - 1) ^ h
  | 0, x, h => by
      rcases h with _ | h
      · simp [wdist]
      · simp [wdist]
  | n + 1, x, h => by
      have step : (univ.filter fun y : Fin (n + 1) → α => wdist x y = h).card
          = ∑ a : α, (univ.filter fun t : Fin n → α =>
              (if x 0 ≠ a then 1 else 0) + wdist (Fin.tail x) t = h).card := by
        rw [card_eq_sum_ones, sum_filter, ← (Fin.consEquiv fun _ => α).sum_comp,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun t _ => ?_
        have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [show (Fin.consEquiv fun _ => α) (a, t) = Fin.cons a t from rfl]
        conv_lhs => rw [hx, wdist_cons]
      rw [step, Fintype.sum_eq_add_sum_compl (x 0)]
      have hc : ∀ a ∈ ({x 0}ᶜ : Finset α), (univ.filter fun t : Fin n → α =>
            (if x 0 ≠ a then 1 else 0) + wdist (Fin.tail x) t = h).card
          = (univ.filter fun t : Fin n → α => 1 + wdist (Fin.tail x) t = h).card := by
        intro a ha
        have hne : x 0 ≠ a := fun e => by simp [e] at ha
        simp [hne]
      rw [sum_congr rfl hc, sum_const, card_compl, card_singleton, smul_eq_mul]
      rw [if_neg (fun e => e rfl)]
      simp only [zero_add]
      rw [card_sphere n (Fin.tail x) h]
      rcases h with _ | h
      · have : (univ.filter fun t : Fin n → α => 1 + wdist (Fin.tail x) t = 0) = ∅ := by
          ext t; simp
        simp
      · have : (univ.filter fun t : Fin n → α => 1 + wdist (Fin.tail x) t = h + 1)
            = univ.filter fun t => wdist (Fin.tail x) t = h := by
          ext t; simp only [mem_filter, mem_univ, true_and]; omega
        rw [this, card_sphere n (Fin.tail x) h, Nat.choose_succ_succ']
        ring

/-- `N_h = q^n C(n,h) (q-1)^h` ordered pairs of frames at distance `h`. -/
theorem card_pairs (n h : ℕ) :
    (univ.filter fun p : (Fin n → α) × (Fin n → α) => wdist p.1 p.2 = h).card
      = Fintype.card α ^ n * (n.choose h * (Fintype.card α - 1) ^ h) := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have : ∀ x : Fin n → α, (∑ y : Fin n → α, if wdist x y = h then 1 else 0)
      = n.choose h * (Fintype.card α - 1) ^ h := by
    intro x; rw [← card_sphere n x h, card_eq_sum_ones, sum_filter]
  simp only [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]

/-- Summing over `h`: the pair counts add up to `q^{2n}` (used as `∑_h N_h ≤ q^{2n}`). -/
theorem sum_pairs (n : ℕ) :
    ∑ h ∈ range (n + 1), Fintype.card α ^ n * (n.choose h * (Fintype.card α - 1) ^ h)
      = Fintype.card α ^ n * Fintype.card α ^ n := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · rcases n with _ | n
    · simp
    · simp [h0]
  · rw [← mul_sum]
    congr 1
    have := (add_pow (Fintype.card α - 1) 1 n).symm
    simp only [one_pow, mul_one, Nat.sub_add_cancel hpos] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_id]; ring

end VertexMinorMathlib
