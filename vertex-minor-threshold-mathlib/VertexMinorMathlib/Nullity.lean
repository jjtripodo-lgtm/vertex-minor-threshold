import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# Equation `(nullity)`: intersections of graph Lagrangians with frames

On `V = K^n × K^n` (coordinates `(x, z)`), the graph of a matrix `A` is
`L_A = {(x, A x)}` and the frame of type `t : Fin n → {X, Y, Z}` is the product of the lines
`X = ⟨(1,0)⟩`, `Y = ⟨(1,1)⟩`, `Z = ⟨(0,1)⟩`. With `S = {i : t i ≠ Z}` and `d = 1_{t = Y}`,

  `dim (L_A ∩ P_t) = dim ker (A[S] - diag d)`.

Over `𝔽₂` this is the paper's `L_A ∩ P ≅ ker(A[S] + diag(d))`. In particular, for the `X/Z`
frames (`d = 0`) the intersection dimensions are the coranks of the principal submatrices
of `A` (Theorem `corank`), and changing the diagonal of `A` only permutes the frames.
-/
namespace VertexMinorMathlib

open Module Matrix

inductive Line | X | Y | Z
  deriving DecidableEq

variable {K : Type*} [Field K] {n : ℕ}

/-- The graph Lagrangian `L_A = {(x, A x)}`. -/
def graphSub (A : Matrix (Fin n) (Fin n) K) : Submodule K ((Fin n → K) × (Fin n → K)) :=
  LinearMap.range (LinearMap.prod LinearMap.id A.mulVecLin)

/-- The frame of type `t`. -/
def frameSub (t : Fin n → Line) : Submodule K ((Fin n → K) × (Fin n → K)) where
  carrier := {p | ∀ i, (t i = .Z → p.1 i = 0) ∧ (t i = .X → p.2 i = 0) ∧ (t i = .Y → p.2 i = p.1 i)}
  add_mem' := by
    intro a b ha hb i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [(ha i).1 h, (hb i).1 h]
    · simp [(ha i).2.1 h, (hb i).2.1 h]
    · simp [(ha i).2.2 h, (hb i).2.2 h]
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro c a ha i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [(ha i).1 h]
    · simp [(ha i).2.1 h]
    · simp [(ha i).2.2 h]

variable (t : Fin n → Line)

/-- The support `S = {i : t i ≠ Z}`. -/
abbrev Supp := {i : Fin n // t i ≠ .Z}

/-- Extension by zero from `S` to `Fin n`. -/
def extZ : (Supp t → K) →ₗ[K] (Fin n → K) where
  toFun y i := if h : t i = .Z then 0 else y ⟨i, h⟩
  map_add' y y' := by funext i; by_cases h : t i = .Z <;> simp [h]
  map_smul' c y := by funext i; by_cases h : t i = .Z <;> simp [h]

/-- The modified principal submatrix `A[S] - diag(1_{t = Y})`. -/
def nullMat (A : Matrix (Fin n) (Fin n) K) : Matrix (Supp t) (Supp t) K :=
  A.submatrix Subtype.val Subtype.val - diagonal fun i => if t i.1 = .Y then 1 else 0

theorem mulVec_extZ (A : Matrix (Fin n) (Fin n) K) (y : Supp t → K) (i : Fin n) :
    (A *ᵥ extZ t y) i = ∑ j : Supp t, A i j.1 * y j := by
  simp only [mulVec, dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => t j ≠ .Z)]
  have h2 : ∑ j : {j // ¬ t j ≠ .Z}, A i j.1 * extZ t y j.1 = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [extZ, j.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extZ, j.2]

theorem extZ_injective : Function.Injective (extZ (K := K) t) := by
  intro y y' h
  funext j
  have := congrFun h j.1
  simpa [extZ, j.2] using this

/-- **Equation `(nullity)`.** -/
theorem finrank_graph_inf_frame (A : Matrix (Fin n) (Fin n) K) :
    finrank K (graphSub A ⊓ frameSub t : Submodule K _)
      = finrank K (LinearMap.ker (nullMat t A).mulVecLin) := by
  set φ : (Supp t → K) →ₗ[K] ((Fin n → K) × (Fin n → K)) :=
    (LinearMap.prod LinearMap.id A.mulVecLin).comp (extZ t)
  have hφ : Function.Injective φ := by
    intro y y' h
    exact extZ_injective t (congrArg Prod.fst h)
  have himg : (LinearMap.ker (nullMat t A).mulVecLin).map φ = graphSub A ⊓ frameSub t := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ∀ i : Supp t, ∑ j : Supp t, A i.1 j.1 * y j
          = (if t i.1 = .Y then 1 else 0) * y i := by
        intro i
        have := congrFun (LinearMap.mem_ker.1 hy) i
        simp only [mulVecLin_apply, nullMat, sub_mulVec, Pi.sub_apply, Pi.zero_apply,
          mulVec_diagonal, sub_eq_zero] at this
        simpa [mulVec, dotProduct, submatrix] using this
      refine ⟨⟨extZ t y, rfl⟩, fun i => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
      · simp [φ, extZ, h]
      · have hi : t i ≠ .Z := by rw [h]; decide
        show (A *ᵥ extZ t y) i = 0
        rw [mulVec_extZ, hy' ⟨i, hi⟩]; simp [h]
      · have hi : t i ≠ .Z := by rw [h]; decide
        show (A *ᵥ extZ t y) i = extZ t y i
        rw [mulVec_extZ, hy' ⟨i, hi⟩]; simp [h, extZ]
    · rintro ⟨⟨x, rfl⟩, hP⟩
      refine ⟨fun j => x j.1, ?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        funext i
        have hx : extZ t (fun j : Supp t => x j.1) = x := by
          funext k
          by_cases hk : t k = .Z
          · simpa [extZ, hk] using ((hP k).1 hk).symm
          · simp [extZ, hk]
        have hA := mulVec_extZ t A (fun j : Supp t => x j.1) i.1
        rw [hx] at hA
        simp only [mulVecLin_apply, nullMat, sub_mulVec, Pi.sub_apply, Pi.zero_apply,
          mulVec_diagonal, sub_eq_zero]
        have e : (A.submatrix Subtype.val Subtype.val *ᵥ fun j : Supp t => x j.1) i
            = (A *ᵥ x) i.1 := by
          rw [hA]; simp [mulVec, dotProduct, submatrix]
        rw [e]
        cases ht : t i.1 with
        | X =>
          have h2 := (hP i.1).2.1 ht
          simp only [LinearMap.prod_apply, Function.prod, LinearMap.id_apply,
            mulVecLin_apply] at h2
          simp [h2]
        | Y =>
          have h2 := (hP i.1).2.2 ht
          simp only [LinearMap.prod_apply, Function.prod, LinearMap.id_apply,
            mulVecLin_apply] at h2
          simp [h2]
        | Z => exact absurd ht i.2
      · show (LinearMap.prod LinearMap.id A.mulVecLin) (extZ t fun j : Supp t => x j.1)
            = (LinearMap.prod LinearMap.id A.mulVecLin) x
        congr 1
        funext k
        by_cases hk : t k = .Z
        · simpa [extZ, hk] using ((hP k).1 hk).symm
        · simp [extZ, hk]
  rw [← himg]
  exact ((Submodule.equivMapOfInjective φ hφ _).finrank_eq).symm

end VertexMinorMathlib
