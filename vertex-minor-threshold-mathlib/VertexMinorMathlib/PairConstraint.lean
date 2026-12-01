import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# The support constraint of the exact pair law

Let `B` be a nondegenerate bilinear form on a space `V` of dimension `2n`, and `P, Q` totally
isotropic subspaces of dimension `n` (Lagrangians), `L` any totally isotropic subspace. With
`k = dim(L ∩ P)`, `l = dim(L ∩ Q)`, `s = dim(L ∩ P ∩ Q)` and `n - h = dim(P ∩ Q)`,

  `k + l - 2s ≤ h`.

This is the first paragraph of the proof of Lemma `exactpair` ("the event forces
`h ≥ k + l - 2s`"), which makes the close-pair terms vanish unless `s ≥ k - h/2`
(Proposition `fm`). The paper's argument goes through the perfect pairing of `P/R` and `Q/R`;
we use the equivalent count: `(L ∩ Q) + (P ∩ Q)` lies in the orthogonal of `(L ∩ P) + Q`.
Only isotropy of `L` is used (not its dimension), and the field is arbitrary, so the
statement also covers the orthogonal model and the prime fields `𝔽_ℓ`.
-/
namespace VertexMinorMathlib

open Module LinearMap LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `W` is totally isotropic for `B`. -/
def Isotropic (B : LinearMap.BilinForm K V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, B x y = 0

theorem pair_constraint (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (n : ℕ)
    (hV : finrank K V = 2 * n) (L P Q : Submodule K V)
    (hL : Isotropic B L) (hP : Isotropic B P) (hQ : Isotropic B Q)
    (hPn : finrank K P = n) (hQn : finrank K Q = n) :
    finrank K (L ⊓ P : Submodule K V) + finrank K (L ⊓ Q : Submodule K V)
        + finrank K (P ⊓ Q : Submodule K V)
      ≤ n + 2 * finrank K (L ⊓ P ⊓ Q : Submodule K V) := by
  set C := L ⊓ P
  set D := L ⊓ Q
  set R := P ⊓ Q
  set S := L ⊓ P ⊓ Q
  -- dim (C ⊔ Q) + dim S = dim C + n
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C Q
  have eCQ : C ⊓ Q = S := rfl
  rw [eCQ, hQn] at h1
  -- D ⊓ R = S
  have eDR : D ⊓ R = S := by
    ext x; simp only [D, R, S, Submodule.mem_inf]; tauto
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq D R
  rw [eDR] at h2
  -- D ⊔ R ≤ (C ⊔ Q)ᗮ
  have hDR : D ⊔ R ≤ B.orthogonal (C ⊔ Q) := by
    have key : ∀ v, (∀ c ∈ C, B c v = 0) → (∀ q ∈ Q, B q v = 0) → v ∈ B.orthogonal (C ⊔ Q) := by
      intro v hc hq
      rw [mem_orthogonal_iff]
      intro w hw
      obtain ⟨c, hcC, q, hqQ, rfl⟩ := Submodule.mem_sup.1 hw
      rw [LinearMap.BilinForm.isOrtho_def, map_add, LinearMap.add_apply, hc c hcC, hq q hqQ, add_zero]
    refine sup_le (fun d hd => key d ?_ ?_) (fun r hr => key r ?_ ?_)
    · intro c hc; exact hL c (Submodule.mem_inf.1 hc).1 d (Submodule.mem_inf.1 hd).1
    · intro q hq; exact hQ q hq d (Submodule.mem_inf.1 hd).2
    · intro c hc; exact hP c (Submodule.mem_inf.1 hc).2 r (Submodule.mem_inf.1 hr).1
    · intro q hq; exact hQ q hq r (Submodule.mem_inf.1 hr).2
  have h3 := Submodule.finrank_mono hDR
  rw [finrank_orthogonal hB, hV] at h3
  have h4 : finrank K ↥(C ⊔ Q) ≤ finrank K V := Submodule.finrank_le _
  rw [hV] at h4
  omega

end VertexMinorMathlib
