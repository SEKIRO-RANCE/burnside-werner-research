module

public import CupColumnProjection22
public import Mathlib.LinearAlgebra.Matrix.PosDef

public section

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage22

section
variable {I n m : Type*} [Fintype I] [Fintype n] [Fintype m]

/-- Two successive cup insertions cover every vector by zero-, one- and two-cup terms. -/
theorem exists_two_cup_layers {J K p : Type*} [Fintype J] [Fintype K] [Fintype p]
    (W : I → Matrix n m ℂ) (V : J → Matrix m p ℂ) (Z : K → Matrix n p ℂ)
    (index : I → J → K) (h : ∀ i j, W i * V j = Z (index i j)) (x : n → ℂ) :
    ∃ (u : n → ℂ) (v : I → m → ℂ) (w : K → p → ℂ),
      x = u + (∑ i, W i *ᵥ v i) + (∑ k, Z k *ᵥ w k) ∧
      (∀ i, (W i)ᴴ *ᵥ u = 0) ∧ (∀ i j, (V j)ᴴ *ᵥ v i = 0) := by
  classical
  obtain ⟨y, u, hx, hu⟩ := exists_cup_columns_and_adjoint_kernel W x
  choose a v hy hv using fun i => exists_cup_columns_and_adjoint_kernel V (y i)
  let w (k : K) : p → ℂ := ∑ i : I × J with index i.1 i.2 = k, a i.1 i.2
  have hw : (∑ k, Z k *ᵥ w k) = ∑ i, ∑ j, W i *ᵥ (V j *ᵥ a i j) := by
    calc
      _ = ∑ k, ∑ i : I × J with index i.1 i.2 = k, Z (index i.1 i.2) *ᵥ a i.1 i.2 := by
        simp only [w, Matrix.mulVec_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : I × J, Z (index i.1 i.2) *ᵥ a i.1 i.2 :=
        Finset.sum_fiberwise Finset.univ (fun i : I × J => index i.1 i.2) _
      _ = _ := by simp only [Fintype.sum_prod_type, Matrix.mulVec_mulVec, h]
  refine ⟨u, v, w, ?_, hu, hv⟩
  calc
    x = (∑ i, W i *ᵥ y i) + u := hx
    _ = ((∑ i, ∑ j, W i *ᵥ (V j *ᵥ a i j)) + (∑ i, W i *ᵥ v i)) + u := by
      simp only [hy, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_add_distrib]
    _ = _ := by rw [← hw]; ac_rfl

#print axioms exists_two_cup_layers

end

section
variable {I J K n m p : Type*}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype n] [Fintype m] [Fintype p]

private theorem cup_columns_dotProduct_zero {L a b : Type*}
    [Fintype L] [Fintype a] [Fintype b]
    (U : L → Matrix a b ℂ) (v : L → b → ℂ) (y : a → ℂ)
    (h : ∀ i, (U i)ᴴ *ᵥ y = 0) : star (∑ i, U i *ᵥ v i) ⬝ᵥ y = 0 := by
  rw [star_sum, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by
    rw [star_mulVec, ← dotProduct_mulVec, h i, dotProduct_zero]

/-- Nonnegative forms on the three cup layers imply a nonnegative form on the full space. -/
theorem quadratic_nonneg_of_cup_layers
    (W : I → Matrix n m ℂ) (V : J → Matrix m p ℂ) (Z : K → Matrix n p ℂ)
    (index : I → J → K) (h : ∀ i j, W i * V j = Z (index i j))
    (C : Matrix n n ℂ) (hC : C.IsHermitian)
    (hCrossZero : ∀ x : n → ℂ, (∀ i, (W i)ᴴ *ᵥ x = 0) →
      (∀ i, (W i)ᴴ *ᵥ (C *ᵥ x) = 0) ∧ (∀ k, (Z k)ᴴ *ᵥ (C *ᵥ x) = 0))
    (hCrossOne : ∀ (i : I) (v : m → ℂ), (∀ j, (V j)ᴴ *ᵥ v = 0) →
      ∀ k, (Z k)ᴴ *ᵥ (C *ᵥ (W i *ᵥ v)) = 0)
    (hZero : ∀ x : n → ℂ, (∀ i, (W i)ᴴ *ᵥ x = 0) → 0 ≤ star x ⬝ᵥ (C *ᵥ x))
    (hOne : ∀ v : I → m → ℂ, (∀ i j, (V j)ᴴ *ᵥ v i = 0) →
      let x := ∑ i, W i *ᵥ v i
      0 ≤ star x ⬝ᵥ (C *ᵥ x))
    (hTwo : ∀ w : K → p → ℂ,
      let x := ∑ k, Z k *ᵥ w k
      0 ≤ star x ⬝ᵥ (C *ᵥ x)) (x : n → ℂ) : 0 ≤ star x ⬝ᵥ (C *ᵥ x) := by
  obtain ⟨u, v, w, hx, hu, hv⟩ := exists_two_cup_layers W V Z index h x
  let x₁ := ∑ i, W i *ᵥ v i
  let x₂ := ∑ k, Z k *ᵥ w k
  have hx' : x = u + x₁ + x₂ := hx
  have cross₁₀ : star x₁ ⬝ᵥ (C *ᵥ u) = 0 :=
    cup_columns_dotProduct_zero W v _ (hCrossZero u hu).1
  have cross₂₀ : star x₂ ⬝ᵥ (C *ᵥ u) = 0 :=
    cup_columns_dotProduct_zero Z w _ (hCrossZero u hu).2
  have cross₂₁ : star x₂ ⬝ᵥ (C *ᵥ x₁) = 0 := by
    refine cup_columns_dotProduct_zero Z w _ fun k => ?_
    simp only [x₁, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => hCrossOne i (v i) (hv i) k
  have cross₀₁ : star u ⬝ᵥ (C *ᵥ x₁) = 0 := by
    rw [← hC.star_dotProduct_mulVec_comm x₁ u, cross₁₀, star_zero]
  have cross₀₂ : star u ⬝ᵥ (C *ᵥ x₂) = 0 := by
    rw [← hC.star_dotProduct_mulVec_comm x₂ u, cross₂₀, star_zero]
  have cross₁₂ : star x₁ ⬝ᵥ (C *ᵥ x₂) = 0 := by
    rw [← hC.star_dotProduct_mulVec_comm x₂ x₁, cross₂₁, star_zero]
  have hform : star x ⬝ᵥ (C *ᵥ x) =
      (star u ⬝ᵥ (C *ᵥ u)) + (star x₁ ⬝ᵥ (C *ᵥ x₁)) + (star x₂ ⬝ᵥ (C *ᵥ x₂)) := by
    rw [hx']
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      cross₁₀, cross₂₀, cross₂₁, cross₀₁, cross₀₂, cross₁₂, zero_add, add_zero]
  rw [hform]
  exact add_nonneg (add_nonneg (hZero u hu) (hOne v hv)) (hTwo w)

#print axioms quadratic_nonneg_of_cup_layers

end

/-- Positive real parts on the three cup layers suffice for matrix positivity in every dimension. -/
theorem posSemidef_of_three_cup_layers {I J K n m p : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype n] [Fintype m] [Fintype p]
    (W : I → Matrix n m ℂ) (V : J → Matrix m p ℂ) (Z : K → Matrix n p ℂ)
    (index : I → J → K) (hWV : ∀ i j, W i * V j = Z (index i j))
    (C : Matrix n n ℂ) (hC : C.IsHermitian)
    (crossZero : ∀ x : n → ℂ, (∀ i, (W i)ᴴ *ᵥ x = 0) →
      (∀ i, (W i)ᴴ *ᵥ (C *ᵥ x) = 0) ∧ (∀ k, (Z k)ᴴ *ᵥ (C *ᵥ x) = 0))
    (crossOne : ∀ (i : I) (y : m → ℂ), (∀ j, (V j)ᴴ *ᵥ y = 0) →
      ∀ k, (Z k)ᴴ *ᵥ (C *ᵥ (W i *ᵥ y)) = 0)
    (zeroLayer : ∀ x : n → ℂ, (∀ i, (W i)ᴴ *ᵥ x = 0) → 0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re)
    (oneLayer : ∀ v : I → m → ℂ, (∀ i j, (V j)ᴴ *ᵥ v i = 0) →
      let x := ∑ i, W i *ᵥ v i
      0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re)
    (twoLayer : ∀ v : K → p → ℂ,
      let x := ∑ k, Z k *ᵥ v k
      0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re) : C.PosSemidef := by
  have realForm (x : n → ℂ) (hx : 0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re) :
      0 ≤ star x ⬝ᵥ (C *ᵥ x) :=
    Complex.nonneg_iff.mpr ⟨hx, (Complex.conj_eq_iff_im.mp (hC.star_dotProduct_mulVec_comm x x)).symm⟩
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hC
    (quadratic_nonneg_of_cup_layers W V Z index hWV C hC crossZero crossOne
      (fun x hx => realForm x (zeroLayer x hx)) (fun v hv => realForm _ (oneLayer v hv))
      (fun v => realForm _ (twoLayer v)))

#print axioms posSemidef_of_three_cup_layers

end WernerStage22
