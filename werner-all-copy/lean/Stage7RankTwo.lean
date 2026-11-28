import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.IntervalCases

open Matrix
open scoped BigOperators

namespace WernerStage7RankTwo

private theorem pad_factors {ι : Type*} (r : ℕ) (hr : r ≤ 2)
    (u v : Fin r → ι → ℂ) : ∃ A B : Fin 2 → ι → ℂ, ∀ i j,
      (∑ h, u h i * v h j) = A 0 i * B 0 j + A 1 i * B 1 j := by
  interval_cases r
  · exact ⟨0, 0, fun i j => by simp⟩
  · exact ⟨![u 0, 0], ![v 0, 0], fun i j => by simp⟩
  · exact ⟨u, v, fun i j => by simp [Fin.sum_univ_two]⟩

/-- A complex matrix of rank at most two has a two-term bilinear factorization. -/
theorem factor_rank_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hr : M.rank ≤ 2) :
    ∃ A B : Fin 2 → ι → ℂ,
      ∀ i j, M i j = A 0 i * B 0 j + A 1 i * B 1 j := by
  obtain ⟨V,U,e,hV,hU,he⟩ := exists_rank_normal_form M
  let d : ι → ℂ := fun n => Sum.elim (fun _ => 1) (fun _ => 0) (e n)
  have heDiag : V * M * U = diagonal d := by
    rw [he, ← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv] <;> rfl
  have hM : M = V⁻¹ * diagonal d * U⁻¹ := by
    rw [← heDiag, ← mul_assoc V⁻¹ (V*M) U, Matrix.nonsing_inv_mul_cancel_left V M
      ((Matrix.isUnit_iff_isUnit_det _).mp hV), Matrix.mul_nonsing_inv_cancel_right U M
      ((Matrix.isUnit_iff_isUnit_det _).mp hU)]
  let u : Fin M.rank → ι → ℂ := fun h i => V⁻¹ i (e.symm (Sum.inl h))
  let v : Fin M.rank → ι → ℂ := fun h j => U⁻¹ (e.symm (Sum.inl h)) j
  obtain ⟨A,B,hAB⟩ := pad_factors M.rank hr u v
  refine ⟨A,B,fun i j => ?_⟩
  calc
    _ = (V⁻¹ * diagonal d * U⁻¹) i j := congrArg (fun X : Matrix ι ι ℂ => X i j) hM
    _ = ∑ k : Fin M.rank ⊕ Fin (Fintype.card ι - M.rank),
      V⁻¹ i (e.symm k) * Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0) k * U⁻¹ (e.symm k) j :=
      by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal]
        exact Fintype.sum_equiv e _ _ (fun k => by simp [d])
    _ = ∑ h, u h i * v h j := by simp [Fintype.sum_sum_type, u, v]
    _ = _ := hAB i j

end WernerStage7RankTwo
