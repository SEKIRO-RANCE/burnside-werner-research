module

public import D5TransferImports20
public import FiniteMatrixTensor22
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage22

open WernerStage7 (Square choiAction outer transposeInput CompletelyPositiveOnTwoBlocks
  CompletelyCopositiveOnTwoBlocks restricted_block_psd)

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square

set_option backward.isDefEq.respectTransparency false

theorem choi_kraus {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) :
    ∃ K : (ι × η) → Matrix η ι ℂ, ∀ X : Square ι,
      choiAction J X = ∑ z, K z * X * (K z)ᴴ := by
  classical
  obtain ⟨D, hD⟩ := finite_positive_gram hJ
  have h : Dᴴ * D = J := hD.symm
  refine ⟨fun z a i => star (D z (i,a)), fun X => ?_⟩
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * X i j) = _
  rw [← h]
  simp only [Matrix.sum_apply]
  change (∑ i, ∑ j, (∑ z : ι × η, star (D z (i,a)) * D z (j,b)) * X i j) =
    ∑ z : ι × η, ∑ j, (∑ i, star (D z (i,a)) * X i j) * star (star (D z (j,b)))
  simp_rw [star_star, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ z : ι × η, ∑ j, star (D z (i,a)) * D z (j,b) * X i j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem choi_positive {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) (X : Square ι) (hX : X.PosSemidef) :
    (choiAction J X).PosSemidef := by
  obtain ⟨K, hK⟩ := choi_kraus J hJ
  rw [hK]
  exact Matrix.posSemidef_sum _ fun z _ => hX.mul_mul_conjTranspose_same (K z)

theorem choi_completely_positive_two {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) :
    CompletelyPositiveOnTwoBlocks (choiAction J) := by
  classical
  obtain ⟨K, hK⟩ := choi_kraus J hJ
  intro A B C D hX
  simp only [hK]
  let K₂ (z : ι × η) : Matrix (η ⊕ η) (ι ⊕ ι) ℂ := fromBlocks (K z) 0 0 (K z)
  have hsum := Matrix.posSemidef_sum (Finset.univ : Finset (ι × η))
    (fun z _ => hX.mul_mul_conjTranspose_same (K₂ z))
  simp only [K₂, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply] at hsum
  convert hsum using 1
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

private theorem choi_transpose {ι η : Type*} [Fintype ι]
    (J : Square (ι × η)) (X : Square ι) :
    choiAction J Xᵀ = choiAction (transposeInput J) X := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * X j i) = ∑ i, ∑ j, J (j,a) (i,b) * X i j
  rw [Finset.sum_comm]

theorem choi_completely_copositive_two {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : (transposeInput J).PosSemidef) :
    CompletelyCopositiveOnTwoBlocks (choiAction J) := by
  intro A B C D hX
  simp only [choi_transpose]
  exact choi_completely_positive_two (transposeInput J) hJ A B C D hX

theorem choi_difference {ι η : Type*} [Fintype ι]
    (J Q : Square (ι × η)) (X : Square ι) :
    choiAction (J - Q) X = choiAction J X - choiAction Q X := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, (J (i,a) (j,b) - Q (i,a) (j,b)) * X i j) =
    (∑ i, ∑ j, J (i,a) (j,b) * X i j) - (∑ i, ∑ j, Q (i,a) (j,b) * X i j)
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem choi_apply_adjoint {ι η : Type*} [Fintype ι] [Fintype η]
    (J : Square (ι × η)) (hJ : J.PosSemidef) (X : Square ι) :
    choiAction J Xᴴ = (choiAction J X)ᴴ := by
  obtain ⟨K,hK⟩ := choi_kraus J hJ
  rw [hK, hK]
  have h := map_sum (Matrix.conjTransposeAddEquiv η η ℂ)
    (fun z => K z * X * (K z)ᴴ) Finset.univ
  change (∑ z, K z * Xᴴ * (K z)ᴴ) =
    Matrix.conjTransposeAddEquiv η η ℂ (∑ z, K z * X * (K z)ᴴ)
  rw [h]
  change (∑ z, K z * Xᴴ * (K z)ᴴ) = ∑ z, (K z * X * (K z)ᴴ)ᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem outer_adjoint {ι : Type*} (u v : ι → ℂ) : (outer u v)ᴴ = outer v u := by
  apply Matrix.ext
  intro i j
  change star (u j * star (v i)) = v i * star (u j)
  simp [mul_comm]

theorem choi_outer_right_kernel {ι η : Type*} [Fintype ι]
    (J : Square (ι × η)) (u : ι → ℂ)
    (hk : ∀ i a b, ∑ j, J (i,a) (j,b) * star (u j) = 0) (v : ι → ℂ) :
    choiAction J (outer v u) = 0 := by
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, J (i,a) (j,b) * (v i * star (u j))) = 0
  have := fun i j => mul_left_comm (J (i,a) (j,b)) (v i) (star (u j))
  simp only [this, ← Finset.mul_sum, hk, mul_zero, Finset.sum_const_zero]

theorem restricted_block_from_choi {ι η : Type*} [Fintype ι] [Fintype η]
    (J Q : Square (ι × η)) (u v : ι → ℂ)
    (hD : (J - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (J - Q) (i,a) (j,b) * star (u j) = 0) :
    let C := choiAction J
    (fromBlocks (C (outer (u - v) (u - v))) (C (outer v (u - v)))
      (C (outer (u - v) v)) (C (outer v v))).PosSemidef := by
  have hR (x : ι → ℂ) := choi_outer_right_kernel (J-Q) u hk x
  have hL : choiAction (J-Q) (outer u v) = 0 := by
    rw [← outer_adjoint v u, choi_apply_adjoint _ hD, hR v, conjTranspose_zero]
  apply restricted_block_psd (choiAction J) (choiAction Q) u v
    (choi_completely_copositive_two Q hQ)
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans (hR u))).symm
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans (hR v))).symm
  · exact (sub_eq_zero.mp ((choi_difference J Q _).symm.trans hL)).symm
  · rw [← choi_difference]
    exact choi_positive (J-Q) hD _ (posSemidef_vecMulVec_self_star v)

end WernerStage22
