import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# Lemma `lip`: one-step changes move the frame statistic by at most one

For subspaces `L, M, P` of a finite-dimensional space, if `L ∩ M` has codimension at most one
in `M`, then `dim(M ∩ P) ≤ dim(L ∩ P) + 1`. Applied to every frame `P` and maximized, this is
Lemma `lip` of the paper: if `dim(L ∩ M) = n - 1` for Lagrangians `L, M` then
`|F(L) - F(M)| ≤ 1`, where `F(L) = max_P dim(L ∩ P)` over any finite menu of frames.
Remark `coupling` (`L_A`, `L_B` agreeing on a hyperplane) is the same statement.
-/
namespace VertexMinorMathlib

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_inf_le_of_codim_le_one (L M P : Submodule K V)
    (h : finrank K M ≤ finrank K (L ⊓ M : Submodule K V) + 1) :
    finrank K (M ⊓ P : Submodule K V) ≤ finrank K (L ⊓ P : Submodule K V) + 1 := by
  have key := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ M) (M ⊓ P)
  have hsup : finrank K ↥((L ⊓ M) ⊔ (M ⊓ P)) ≤ finrank K M :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
  have hinf : finrank K ↥((L ⊓ M) ⊓ (M ⊓ P)) ≤ finrank K ↥(L ⊓ P) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  omega

/-- The frame statistic `F(L) = max_i dim(L ∩ P_i)` over a finite menu `P`. -/
noncomputable def F {ι : Type*} [Fintype ι] (P : ι → Submodule K V) (L : Submodule K V) : ℕ :=
  Finset.univ.sup fun i => finrank K (L ⊓ P i : Submodule K V)

/-- **Lemma `lip`.** If `L ∩ M` has codimension `≤ 1` in both `L` and `M` (for Lagrangians:
`dim(L ∩ M) = n - 1`), then `F(M) ≤ F(L) + 1` and `F(L) ≤ F(M) + 1`. -/
theorem lip {ι : Type*} [Fintype ι] (P : ι → Submodule K V) (L M : Submodule K V)
    (hM : finrank K M ≤ finrank K (L ⊓ M : Submodule K V) + 1)
    (hL : finrank K L ≤ finrank K (L ⊓ M : Submodule K V) + 1) :
    F P M ≤ F P L + 1 ∧ F P L ≤ F P M + 1 := by
  constructor
  · refine Finset.sup_le fun i _ => ?_
    have := finrank_inf_le_of_codim_le_one L M (P i) hM
    have hle : finrank K (L ⊓ P i : Submodule K V) ≤ F P L :=
      Finset.le_sup (f := fun i => finrank K (L ⊓ P i : Submodule K V)) (Finset.mem_univ i)
    omega
  · refine Finset.sup_le fun i _ => ?_
    have hM' : finrank K L ≤ finrank K (M ⊓ L : Submodule K V) + 1 := by rwa [inf_comm]
    have := finrank_inf_le_of_codim_le_one M L (P i) hM'
    have hle : finrank K (M ⊓ P i : Submodule K V) ≤ F P M :=
      Finset.le_sup (f := fun i => finrank K (M ⊓ P i : Submodule K V)) (Finset.mem_univ i)
    omega

end VertexMinorMathlib
