import WernerMaps
import AppendixD8
import WeakCoherence

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev CopyPair (k : ℕ) := PowerIndex (Pair 8) k

def normalization (k : ℕ) : ℂ := (37 * 1448 : ℂ) ^ k

noncomputable def normalizedCopyMap (k : ℕ) : Square (CopyPair k) →ₗ[ℂ] Square (CopyPair k) :=
  (normalization k)⁻¹ • choiAction (jointTensor (appendixJ.map Rat.cast) k)

private theorem normalization_nonzero (k : ℕ) : normalization k ≠ 0 :=
  pow_ne_zero k (by norm_num)

private theorem inverse_normalization_nonneg (k : ℕ) : (0 : ℂ) ≤ (normalization k)⁻¹ := by
  let r : ℝ := ((37 * 1448 : ℝ) ^ k)⁻¹
  have hc : (normalization k)⁻¹ = Complex.ofReal r := by
    dsimp [normalization,r]
    push_cast
    rfl
  rw [hc]
  exact Complex.nonneg_iff.mpr ⟨by change 0 ≤ r; dsimp [r]; positivity, by rfl⟩

theorem normalized_copy_image (k : ℕ) :
    let u := tensorVector (maximallyCorrelated 8) k
    (normalizedCopyMap k (outer u u)).submatrix (copyShuffle k) (copyShuffle k) = rhoCopies k := by
  dsimp only
  have h := all_copies_local_image k
  apply Matrix.ext
  intro p q
  change (normalization k)⁻¹ * choiAction (jointTensor (appendixJ.map Rat.cast) k)
    (outer (tensorVector (maximallyCorrelated 8) k) (tensorVector (maximallyCorrelated 8) k))
      (copyShuffle k p) (copyShuffle k q) = rhoCopies k p q
  have he := congrFun (congrFun h p) q
  change choiAction (jointTensor (appendixJ.map Rat.cast) k)
    (outer (tensorVector (maximallyCorrelated 8) k) (tensorVector (maximallyCorrelated 8) k))
      (copyShuffle k p) (copyShuffle k q) = normalization k * rhoCopies k p q at he
  rw [he, ← mul_assoc, inv_mul_cancel₀ (normalization_nonzero k), one_mul]

private theorem appendix_J_psd :
    (appendixJ.map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  let J := appendixJ.map (Rat.cast : ℚ → ℂ)
  let Q := appendixQ.map (Rat.cast : ℚ → ℂ)
  obtain ⟨hp,hm,_,_⟩ := appendix_d8
  have hh : (1 / 2 : ℝ) • ((J+Q)+(J-Q)) = J := by
    apply Matrix.ext
    intro i j
    change ((1 / 2 : ℝ) : ℂ) * ((J i j + Q i j) + (J i j - Q i j)) = J i j
    push_cast
    ring
  change J.PosSemidef
  exact hh ▸ (hp.add hm).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)

private theorem normalized_copy_cp (k : ℕ) : CompletelyPositiveOnTwoBlocks (normalizedCopyMap k) := by
  let J := appendixJ.map (Rat.cast : ℚ → ℂ)
  have hj := (tensorPower_psd J appendix_J_psd k).submatrix (choiShuffle k)
  have hc := choi_completely_positive_two (jointTensor J k) hj
  intro A B C D h
  have hp := (hc A B C D h).smul (inverse_normalization_nonneg k)
  convert hp using 1
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

private theorem normalized_copy_block (k : ℕ) (v : CopyPair k → ℂ) :
    let u := tensorVector (maximallyCorrelated 8) k
    let w := u-v
    let C := normalizedCopyMap k
    (fromBlocks (C (outer w w)) (C (outer v w))
      (C (outer w v)) (C (outer v v))).PosSemidef := by
  have h := (all_copies_werner_restricted_block appendix_d8 k v).smul (inverse_normalization_nonneg k)
  dsimp only
  convert h using 1
  apply Matrix.ext
  rintro (i|i) (j|j) <;> rfl

def filterKet {k : ℕ} (A B : LocalFilter k) (a : Qubit) : CopyPair k → ℂ :=
  fun x =>
    let p := (copyShuffle k).symm x
    star (A a.1 p.1 * B a.2 p.2)

theorem normalized_copy_filter_entry {k : ℕ} (A B : LocalFilter k) (a b : Qubit) :
    let u := tensorVector (maximallyCorrelated 8) k
    sesq (normalizedCopyMap k (outer u u)) (filterKet A B a) (filterKet A B b) =
      krausBranch A B a b := by
  let e := copyShuffle k
  let u := tensorVector (maximallyCorrelated 8) k
  let R := normalizedCopyMap k (outer u u)
  let f (i j : CopyPair k) :=
    star (filterKet A B a i) * (R i j * filterKet A B b j)
  have h : R.submatrix e e = rhoCopies k := normalized_copy_image k
  change (∑ i, star (filterKet A B a i) * (∑ j, R i j * filterKet A B b j)) = _
  simp_rw [Finset.mul_sum]
  change (∑ i, ∑ j, f i j) = _
  calc
    _ = ∑ p, ∑ q, f (e p) (e q) := by
      rw [show (∑ i, ∑ j, f i j) = ∑ p, ∑ j, f (e p) j from
        (Equiv.sum_comp e (fun i : CopyPair k => ∑ j : CopyPair k, f i j)).symm]
      apply Finset.sum_congr rfl
      intro p _
      exact (Equiv.sum_comp e (fun j => f (e p) j)).symm
    _ = _ := by
      rw [kraus_entry, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      have he := congrFun (congrFun h q) p
      change R (e q) (e p) = rhoCopies k q p at he
      change star (star (A a.1 ((e.symm (e q)).1) * B a.2 ((e.symm (e q)).2))) *
        (R (e q) (e p) * star (A b.1 ((e.symm (e p)).1) * B b.2 ((e.symm (e p)).2))) = _
      simp only [Equiv.symm_apply_apply, he, star_star]
      ring

/-- Rank-one specialization of the population inequalities needed in equation (5). -/
def RankOnePopulationSplit {k : ℕ} (A B : LocalFilter k) : Prop :=
  let u := tensorVector (maximallyCorrelated 8) k
  let x := filterKet A B (0,0)
  let y := filterKet A B (1,1)
  let C := normalizedCopyMap k
  let T := krausBranch A B
  ∃ v : CopyPair k → ℂ,
    let w := u-v
    (sesq (C (outer v v)) x x).re ≤ population T 0 0 ∧
      (sesq (C (outer v v)) y y).re ≤ population T 0 1 ∧
      (sesq (C (outer w w)) x x).re ≤ population T 1 0 ∧
      (sesq (C (outer w w)) y y).re ≤ population T 1 1

theorem weak_branch_of_population_split {k : ℕ} (A B : LocalFilter k)
    (h : RankOnePopulationSplit A B) : WeakBranchCoherence (krausBranch A B) := by
  obtain ⟨v,ha0,ha1,hb0,hb1⟩ := h
  let T := krausBranch A B
  have ht : T.PosSemidef := (rho_copies_psd k).mul_mul_conjTranspose_same _
  have hpop (i j : Fin 2) : 0 ≤ population T i j :=
    (Complex.nonneg_iff.mp (ht.diag_nonneg (i := (i,j)))).1
  have hw := weak_coherence_of_split (normalizedCopyMap k) (normalized_copy_cp k)
    (tensorVector (maximallyCorrelated 8) k) v (filterKet A B (0,0)) (filterKet A B (1,1))
    (population T 0 0) (population T 0 1) (population T 1 0) (population T 1 1)
    (hpop 0 0) (hpop 1 0) (normalized_copy_block k v) ha0 ha1 hb0 hb1
  rw [normalized_copy_filter_entry] at hw
  exact hw

theorem mainA_of_population_splits
    (h : ∀ k, 1 ≤ k → ∀ A B : LocalFilter k, RankOnePopulationSplit A B) : MainA :=
  mainA_of_weak (fun k hk A B => weak_branch_of_population_split A B (h k hk A B))

end WernerStage7
