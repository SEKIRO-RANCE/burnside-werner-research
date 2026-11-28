import WernerMaps
import AppendixD8
import WernerCoherence

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7Audit

open WernerStage7

theorem npt_state : IsState werner8Pair ∧ IsNPT werner8Pair :=
  ⟨werner8_state, werner8_npt⟩

theorem appendix_a : AppendixA := appendix_d8

theorem exact_annihilation (p : Four 8) (y : Pair 8) :
    ∑ i : Fin 8, ((appendixJ.map Rat.cast - appendixQ.map Rat.cast) : Square (Four 8))
      p ((i,i),y) = 0 :=
  appendix_complex_kernel p y

theorem choi_sandwich {ι : Type} [Fintype ι] (J Q : Square ι)
    (h₁ : (J + Q).PosSemidef) (h₂ : (J - Q).PosSemidef) (n : ℕ) :
    (tensorPower J n + tensorPower Q n).PosSemidef ∧
    (tensorPower J n - tensorPower Q n).PosSemidef :=
  all_copies_choi_sandwich J Q h₁ h₂ n

theorem image_all_copies (n : ℕ) :
    let J := appendixJ.map (Rat.cast : ℚ → ℂ)
    let u := tensorVector (maximallyCorrelated 8) n
    (choiAction (jointTensor J n) (outer u u)).submatrix (copyShuffle n) (copyShuffle n) =
      ((37 * 1448 : ℂ) ^ n) • rhoCopies n :=
  all_copies_local_image n

theorem restricted_block_all_copies (n : ℕ) (v : PowerIndex (Pair 8) n → ℂ) :
    let J := appendixJ.map (Rat.cast : ℚ → ℂ)
    let u := tensorVector (maximallyCorrelated 8) n
    let C := choiAction (jointTensor J n)
    let w := u - v
    (fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))).PosSemidef :=
  all_copies_werner_restricted_block appendix_d8 n v

theorem copies_psd (n : ℕ) : (rhoCopies n).PosSemidef := rho_copies_psd n

theorem scalar_block_cauchy_schwarz {ι : Type*} [Fintype ι]
    (A B C D : Square ι) (h : (fromBlocks A B C D).PosSemidef) (x y : ι → ℂ) :
    ‖sesq B x y‖ ≤ Real.sqrt ((sesq A x x).re * (sesq D y y).re) :=
  block_scalar_coherence A B C D h x y

theorem product_filter_population_split {k : ℕ} (A B : LocalFilter k) :
    RankOnePopulationSplit A B :=
  rank_one_population_split A B

theorem branch_coherence_all_copies (k : ℕ) (hk : 1 ≤ k) (A B : LocalFilter k) :
    branchCoherence (krausBranch A B) :=
  strong_branch_of_weak (fun _ _ A B => weak_branch_of_population_split A B
    (rank_one_population_split A B)) k hk A B

theorem main_a : MainA := werner_bell_all_copies

end WernerStage7Audit

#print axioms WernerStage7Audit.npt_state
#print axioms WernerStage7Audit.appendix_a
#print axioms WernerStage7Audit.exact_annihilation
#print axioms WernerStage7Audit.choi_sandwich
#print axioms WernerStage7Audit.image_all_copies
#print axioms WernerStage7Audit.restricted_block_all_copies
#print axioms WernerStage7Audit.copies_psd
#print axioms WernerStage7Audit.scalar_block_cauchy_schwarz
#print axioms WernerStage7Audit.product_filter_population_split
#print axioms WernerStage7Audit.branch_coherence_all_copies
#print axioms WernerStage7Audit.main_a
