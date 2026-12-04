module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel

public section

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage22

local instance : IsProperStar ℂ where
  eq_zero_of_star_mul_self_eq_zero h := (mul_eq_zero.mp h).elim (star_eq_zero.mp) id

private theorem pairing_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℂ) (s : Finset m) (y : m → ℂ) (z : n → ℂ)
    (hy : ∀ j ∉ s, y j = 0) (hz : ∀ j ∈ s, (Aᴴ *ᵥ z) j = 0) :
    star (A *ᵥ y) ⬝ᵥ z = 0 := by
  rw [star_mulVec, ← dotProduct_mulVec]
  exact Finset.sum_eq_zero fun j _ => by
    by_cases hj : j ∈ s
    · rw [hz j hj, mul_zero]
    · rw [Pi.star_apply, hy j hj, star_zero, zero_mul]

private theorem column_projection {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℂ) (s : Finset m) (x : n → ℂ) :
    ∃ (y : m → ℂ) (z : n → ℂ), x = A *ᵥ y + z ∧
      (∀ j ∉ s, y j = 0) ∧ (∀ j ∈ s, (Aᴴ *ᵥ z) j = 0) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨0, x, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,z,hx,hy,hz⟩ := ih x
    obtain ⟨a,w,hiSplit,ha,hw⟩ := ih (fun j => A j i)
    let c : ℂ := (star w ⬝ᵥ z) / (star w ⬝ᵥ w)
    let e : m → ℂ := Pi.single (M := fun _ => ℂ) i 1
    let r := z - c • w
    have he : A *ᵥ e = (fun j => A j i) := Matrix.mulVec_single_one A i
    have hOld : ∀ j ∈ s, (Aᴴ *ᵥ r) j = 0 := by
      intro j hj
      simp only [r, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        hz j hj, hw j hj, smul_zero, sub_zero]
    have hNew : star w ⬝ᵥ r = 0 := by
      by_cases hww : star w ⬝ᵥ w = 0
      · have hzero := dotProduct_star_self_eq_zero.mp hww
        simp [r, hzero]
      · rw [show r = z - c • w from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          show c = (star w ⬝ᵥ z) / (star w ⬝ᵥ w) from rfl, div_mul_cancel₀ _ hww, sub_self]
    refine ⟨y - c • a + c • e, r, ?_, ?_, ?_⟩
    · rw [hx, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, he, hiSplit]
      dsimp only [r]
      rw [smul_add]
      abel
    · intro j hj
      have hjs : j ∉ s := fun hs => hj (Finset.mem_insert.mpr (.inr hs))
      have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (.inl h))
      simp [hy j hjs, ha j hjs, e, Pi.single_eq_of_ne hji]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hs
      · change star (fun k => A k j) ⬝ᵥ r = 0
        rw [hiSplit, star_add, add_dotProduct, pairing_zero A s a r ha hOld, hNew, add_zero]
      · exact hOld j hs

theorem exists_cup_columns_and_adjoint_kernel {I m n : Type*}
    [Fintype I] [Fintype m] [Fintype n] (W : I → Matrix n m ℂ) (x : n → ℂ) :
    ∃ (y : I → m → ℂ) (z : n → ℂ),
      x = (∑ i, W i *ᵥ y i) + z ∧ ∀ i, (W i)ᴴ *ᵥ z = 0 := by
  let A : Matrix n (I × m) ℂ := fun v p => W p.1 v p.2
  obtain ⟨u,z,hx,_,hz⟩ := column_projection A Finset.univ x
  have hsum : A *ᵥ u = ∑ i, W i *ᵥ (fun j => u (i,j)) := by
    funext v
    simp only [Matrix.mulVec, dotProduct, A, Finset.sum_apply, Fintype.sum_prod_type]
  refine ⟨fun i j => u (i,j), z, hx.trans (congrArg (· + z) hsum), ?_⟩
  intro i
  funext j
  exact hz (i,j) (Finset.mem_univ (i,j))

end WernerStage22
