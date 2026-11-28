import LocalEffects
import Stage7TensorDominance

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem sesq_smul {ι : Type*} [Fintype ι] (s : ℂ) (M : Square ι) (x y : ι → ℂ) :
    sesq (s • M) x y = s * sesq M x y := by
  change (∑ a, star (x a) * (∑ b, (s * M a b) * y b)) =
    s * (∑ a, star (x a) * (∑ b, M a b * y b))
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem sesq_reindex {ι η : Type*} [Fintype ι] [Fintype η]
    (e : ι ≃ η) (M : Square η) (x y : η → ℂ) :
    sesq (M.submatrix e e) (x ∘ e) (y ∘ e) = sesq M x y := by
  change (∑ i, star (x (e i)) * (∑ j, M (e i) (e j) * y (e j))) =
    (∑ i, star (x i) * (∑ j, M i j * y j))
  calc
    _ = ∑ i, star (x (e i)) * (∑ j : η, M (e i) j * y j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∑ j, M (e i) (e j) * y (e j)) = ∑ j : η, M (e i) j * y j from
        Equiv.sum_comp e (fun j : η => M (e i) j * y j)]
    _ = _ := Equiv.sum_comp e (fun i : η => star (x i) * (∑ j : η, M i j * y j))

private noncomputable def copyScale (k : ℕ) : ℝ := ((37 * 1448 : ℝ) ^ k)⁻¹

private theorem copyScale_cast (k : ℕ) : (normalization k)⁻¹ = Complex.ofReal (copyScale k) := by
  dsimp [normalization,copyScale]
  push_cast
  rfl

private theorem local_effect_energy {k : ℕ} (A B : LocalFilter k) (i j : Fin 2)
    (v : CopyPair k → ℂ) :
    (sesq (normalizedCopyMap k (outer v v)) (filterKet A B (i,j)) (filterKet A B (i,j))).re =
      copyScale k * (sesq (EffA A i ⊗ₖ EffB B j) (v ∘ sideBasis k) (v ∘ sideBasis k)).re := by
  change (sesq ((normalization k)⁻¹ • choiAction (jointTensor (appendixJ.map Rat.cast) k) (outer v v))
      (filterKet A B (i,j)) (filterKet A B (i,j))).re = _
  rw [sesq_smul, pullEffect_sesq, ← sesq_reindex (sideBasis k), local_effect_tensor, copyScale_cast,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem local_effect_population {k : ℕ} (A B : LocalFilter k) (i j : Fin 2) :
    let u := tensorVector (maximallyCorrelated 8) k
    population (krausBranch A B) i j =
      copyScale k * (sesq (EffA A i ⊗ₖ EffB B j) (u ∘ sideBasis k) (u ∘ sideBasis k)).re := by
  change (krausBranch A B (i,j) (i,j)).re = _
  rw [← normalized_copy_filter_entry A B (i,j) (i,j)]
  apply local_effect_energy

theorem rank_one_population_split {k : ℕ} (A B : LocalFilter k) :
    RankOnePopulationSplit A B := by
  classical
  by_cases hA : A = 0
  · subst A
    refine ⟨0, ?_⟩
    have h0 (i j : Fin 2) : population (krausBranch (0 : LocalFilter k) B) i j = 0 := by
      rw [population, kraus_entry]
      simp
    have hz (p : Qubit) : filterKet (0 : LocalFilter k) B p = 0 := by
      funext i
      change star ((0 : ℂ) * B p.2 ((copyShuffle k).symm i).2) = 0
      simp
    simp [h0, hz, sesq]
  · obtain ⟨T,U,hTU, h00,h11,h00',h11',h01,h10⟩ :=
      soft_effect_split (EffA A 0) (EffA A 1) (effA_psd A 0) (effA_psd A 1) (effA_sum_pd A hA)
    let u := tensorVector (maximallyCorrelated 8) k
    let e := sideBasis k
    let z := u ∘ e
    let v₀ := (T ⊗ₖ (1 : Square (OneLocal k))).mulVec z
    let w₀ := (U ⊗ₖ (1 : Square (OneLocal k))).mulVec z
    let v := v₀ ∘ e.symm
    have hsum : v₀+w₀ = z := tensor_effect_complements T U hTU z
    have hv : v ∘ e = v₀ := by funext i; simp [v]
    have hw : (u-v) ∘ e = w₀ := by
      funext i
      have he := congrFun hsum i
      have hv' := congrFun hv i
      change u (e i)-v (e i) = w₀ i
      change v₀ i + w₀ i = u (e i) at he
      change v (e i) = v₀ i at hv'
      rw [hv', ← he, add_comm, add_sub_cancel_right]
    have hn : 0 ≤ copyScale k := by dsimp [copyScale]; positivity
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [local_effect_energy, local_effect_population, hv]
      exact mul_le_mul_of_nonneg_left
        (tensor_effect_dominance (EffA A 0) (EffA A 0) T (EffB B 0) h00 (effB_psd B 0) z) hn
    · rw [local_effect_energy, local_effect_population, hv]
      exact mul_le_mul_of_nonneg_left
        (tensor_effect_dominance (EffA A 0) (EffA A 1) T (EffB B 1) h01 (effB_psd B 1) z) hn
    · rw [local_effect_energy, local_effect_population, hw]
      exact mul_le_mul_of_nonneg_left
        (tensor_effect_dominance (EffA A 1) (EffA A 0) U (EffB B 0) h10 (effB_psd B 0) z) hn
    · rw [local_effect_energy, local_effect_population, hw]
      exact mul_le_mul_of_nonneg_left
        (tensor_effect_dominance (EffA A 1) (EffA A 1) U (EffB B 1) h11' (effB_psd B 1) z) hn

theorem werner_bell_all_copies : MainA :=
  mainA_of_population_splits (fun _ _ => rank_one_population_split)

end WernerStage7
