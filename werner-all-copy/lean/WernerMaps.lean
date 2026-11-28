import ChoiLocal
import ChoiTensor
import AppendixComplete

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

theorem appendixJ_complex :
    appendixJ.map (Rat.cast : ℚ → ℂ) = familyChoi 8 (5 : ℂ) 3 18 37 := by
  apply Matrix.ext
  intro p q
  simp only [Matrix.map_apply, appendixJ, familyChoi, choiL, choiM]
  push_cast
  simp only [delta, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_zero, Rat.cast_one]

theorem all_copies_local_image (n : ℕ) :
    let J := appendixJ.map (Rat.cast : ℚ → ℂ)
    let u := tensorVector (maximallyCorrelated 8) n
    (choiAction (jointTensor J n) (outer u u)).submatrix (copyShuffle n) (copyShuffle n) =
      ((37 * 1448 : ℂ) ^ n) • rhoCopies n := by
  dsimp only
  rw [jointTensor_action_outer, appendixJ_complex, one_copy_local_image, tensorPower_pair_word]
  apply Matrix.ext
  intro p q
  change (∏ i : Fin n, (37 * 1448 : ℂ) * werner8Pair (p.1 i,p.2 i) (q.1 i,q.2 i)) =
    (37 * 1448 : ℂ) ^ n * (∏ i : Fin n, werner8Pair (p.1 i,p.2 i) (q.1 i,q.2 i))
  rw [Finset.prod_mul_distrib]
  simp

theorem all_copies_werner_restricted_block (h : AppendixA) (n : ℕ)
    (v : PowerIndex (Pair 8) n → ℂ) :
    let J := appendixJ.map (Rat.cast : ℚ → ℂ)
    let u := tensorVector (maximallyCorrelated 8) n
    let C := choiAction (jointTensor J n)
    let w := u - v
    (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef := by
  let J := appendixJ.map (Rat.cast : ℚ → ℂ)
  let Q := appendixQ.map (Rat.cast : ℚ → ℂ)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  apply all_copies_block_from_choi J Q (maximallyCorrelated 8) h₀ h₁ h₂ _ n v
  intro i a b
  change (∑ j : Pair 8, (J - Q) (i,a) (j,b) * star (delta j.1 j.2)) = 0
  simp only [Fintype.sum_prod_type, delta, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact h₃ (i,a) b

end WernerStage7
