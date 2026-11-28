import ChoiLocal

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

private def reorderChoi (p : Four 2) : Four 2 :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem counter_transposed_choi :
    transposeInput (familyChoi 2 (0 : ℂ) (-1) 1 (-1)) =
      (outer (maximallyCorrelated 2) (maximallyCorrelated 2) ⊗ₖ
        ((1 : Square (Pair 2)) - swapMatrix 2)).submatrix reorderChoi reorderChoi := by
  apply Matrix.ext
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  change (0 * delta (i,c) (a,k) - (-1:ℂ) * delta (i,c) (k,a)) *
    (1 * delta (j,d) (b,l) + (-1:ℂ) * delta j d * delta b l) =
      (delta a c * star (delta i k)) *
        ((1 : Square (Pair 2)) (b,d) (j,l) - delta (b,d) (l,j))
  have hA : (delta (i,c) (k,a) : ℂ) = delta a c * star (delta i k) := by
    by_cases h₁ : a = c <;> by_cases h₂ : i = k <;>
      simp [delta, Prod.mk.injEq, h₁,h₂, eq_comm]
  have hB : (delta (j,d) (b,l) : ℂ) = (1 : Square (Pair 2)) (b,d) (j,l) := by
    simp [delta, Matrix.one_apply, Prod.mk.injEq, eq_comm]
  have hC : (delta j d : ℂ) * delta b l = delta (b,d) (l,j) := by
    by_cases h₁ : j = d
    · subst d
      simp [delta,Prod.mk.injEq]
    · have h₁' : d ≠ j := Ne.symm h₁
      simp [delta, Prod.mk.injEq, h₁,h₁']
  have hC' : (-1 : ℂ) * delta j d * delta b l = -delta (b,d) (l,j) := by
    rw [neg_one_mul, neg_mul, hC]
  rw [hA,hB,hC']
  ring

/-- Dropping the completely positive hypotheses makes the unrestricted obstruction false. -/
theorem unrestricted_family_counterexample :
    IsNPT (choiAction (familyChoi 2 (0 : ℂ) (-1) 1 (-1))
      (outer (maximallyCorrelated 2) (maximallyCorrelated 2))) ∧
    ∀ v : Pair 2 → ℂ, (omega 0 (-1) 1 (-1) v).PosSemidef := by
  constructor
  · refine ⟨maximallyCorrelated 2,?_⟩
    rw [family_image]
    norm_num [transposeRight, maximallyCorrelated, swapMatrix, delta, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, dotProduct, mulVec, Prod.mk.injEq]
    have h0 : (Finset.univ.filter fun x : Fin 2 => 0 = x ∧ x = 0).card = 1 := by decide
    have h1 : (Finset.univ.filter fun x : Fin 2 => 1 = x ∧ x = 1).card = 1 := by decide
    norm_num [h0,h1]
  · intro v
    let C := choiAction (familyChoi 2 (0 : ℂ) (-1) 1 (-1))
    let w := maximallyCorrelated 2 - v
    have hP : (transposeInput (familyChoi 2 (0 : ℂ) (-1) 1 (-1))).PosSemidef := by
      rw [counter_transposed_choi]
      exact ((posSemidef_vecMulVec_self_star (maximallyCorrelated 2)).kronecker
        (swap_psd 2)).submatrix reorderChoi
    have hc := choi_completely_copositive_two _ hP
    have hg : (fromBlocks (outer w w) (outer w v) (outer v w) (outer v v)).PosSemidef := by
      convert posSemidef_vecMulVec_self_star (Sum.elim w v) using 1
      ext (i|i) (j|j) <;> rfl
    change (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef
    have ht := hc (outer w w)ᵀ (outer v w)ᵀ (outer w v)ᵀ (outer v v)ᵀ
      (by simpa only [Matrix.fromBlocks_transpose] using hg.transpose)
    simpa only [Matrix.transpose_transpose] using ht

#print axioms unrestricted_family_counterexample

end WernerStage7
