import OrbitRecovery
import Fam2KernelRestore
import Fam2Bareiss0
import Fam2Bareiss1
import Fam2Bareiss2
import Fam2Reflect_0_0
import Fam2Reflect_0_1
import Fam2Reflect_0_2
import Fam2Reflect_0_3
import Fam2Reflect_0_4
import Fam2Reflect_1_0
import Fam2Reflect_1_1
import Fam2Reflect_1_2
import Fam2Reflect_1_3
import Fam2Reflect_1_4
import Fam2Reflect_2_0
import Fam2Reflect_2_1
import Fam2Reflect_2_2
import Fam2Reflect_2_3
import Fam2Reflect_2_4

open Matrix WernerPeak
open scoped ComplexOrder

namespace WernerStage12

open WernerStage7 (Four appendixSite)
open WernerStage8 (Square)
open WernerPeak11 (invSqrtDimension)
open WernerStage11 (fam2Forms)

private theorem unscale_psd {ι : Type} [Fintype ι] {A : Square ι} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : (a • (b • A)).PosSemidef) : A.PosSemidef := by
  rw [smul_smul] at h
  have hh := h.smul (inv_nonneg.mpr (mul_pos ha hb).le)
  rwa [smul_smul, inv_mul_cancel₀ (mul_pos ha hb).ne', one_smul] at hh

private theorem psd_full_of_surj {ι κ : Type} [Fintype ι] [Fintype κ] {A : Square κ}
    (f : ι → κ) (hf : Function.Surjective f) (h : (A.submatrix f f).PosSemidef) : A.PosSemidef := by
  classical
  have he : (A.submatrix f f).submatrix (Function.surjInv hf) (Function.surjInv hf) = A := by
    ext i j
    have hright (i : κ) : f (Function.surjInv hf i) = i := Function.rightInverse_surjInv hf i
    simp only [Matrix.submatrix_apply, hright]
  exact he ▸ h.submatrix (Function.surjInv hf)

private theorem zero_tail_psd {d : ℕ} (hd : 6 ≤ d) (k : Fin 3) (b : Fin 5)
    (hb : repTailSize b = 0) : (zeroSumForm hd k b).PosSemidef := by
  have he : zeroSumForm hd k b = 0 := by
    ext i
    exact Fin.elim0 (Fin.cast hb i)
  rw [he]
  exact Matrix.PosSemidef.zero

theorem fam2_constant_blocks_psd {d : ℕ} (hd : 2^20 ≤ d) (k : Fin 3) (b : Fin 5) :
    (constantForm (show 6 ≤ d by omega) k b).PosSemidef := by
  let u := invSqrtDimension d
  have hs : 6 ≤ d := by omega
  have ⟨hu,hub⟩ := WernerPeak11.fam2_parameter_range hd
  have hz : 0 < 1024*u := mul_pos (by norm_num) (show 0 < u from hu)
  have hz₁ : 1024*u ≤ 1 := by linarith [show u ≤ 1/1024 from hub]
  fin_cases k <;> fin_cases b
  · have hdata := fam2Bareiss_pos_0_0_constant (1024*u) hz hz₁
    rw [fam2_reflect_0_0_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_0_0_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_0_0_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] : Fin 4 → BlockCoreTail 0) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_0_1_constant (1024*u) hz hz₁
    rw [fam2_reflect_0_1_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_0_1_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_0_1_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5] : Fin 12 → BlockCoreTail 1) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_0_2_constant (1024*u) hz hz₁
    rw [fam2_reflect_0_2_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_0_2_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_0_2_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0] : Fin 1 → BlockCoreTail 2) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_0_3_constant (1024*u) hz hz₁
    rw [fam2_reflect_0_3_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_0_3_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_0_3_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2] : Fin 3 → BlockCoreTail 3) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_0_4_constant (1024*u) hz hz₁
    rw [fam2_reflect_0_4_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_0_4_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_0_4_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5] : Fin 6 → BlockCoreTail 4) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_1_0_constant (1024*u) hz hz₁
    rw [fam2_reflect_1_0_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_1_0_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_1_0_constant]) (pow_pos hu 3) hdata
    exact constantForm_one_rep0_psd hs h
  · have hdata := fam2Bareiss_pos_1_1_constant (1024*u) hz hz₁
    rw [fam2_reflect_1_1_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_1_1_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_1_1_constant]) (pow_pos hu 3) hdata
    exact constantForm_one_rep1_psd hs h
  · have hdata := fam2Bareiss_pos_1_2_constant (1024*u) hz hz₁
    rw [fam2_reflect_1_2_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_1_2_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_1_2_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0] : Fin 1 → BlockCoreTail 2) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_1_3_constant (1024*u) hz hz₁
    rw [fam2_reflect_1_3_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_1_3_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_1_3_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2] : Fin 3 → BlockCoreTail 3) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_1_4_constant (1024*u) hz hz₁
    rw [fam2_reflect_1_4_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_1_4_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_1_4_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5] : Fin 6 → BlockCoreTail 4) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_2_0_constant (1024*u) hz hz₁
    rw [fam2_reflect_2_0_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_2_0_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_2_0_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] : Fin 4 → BlockCoreTail 0) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_2_1_constant (1024*u) hz hz₁
    rw [fam2_reflect_2_1_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_2_1_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_2_1_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5] : Fin 12 → BlockCoreTail 1) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_2_2_constant (1024*u) hz hz₁
    rw [fam2_reflect_2_2_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_2_2_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_2_2_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0] : Fin 1 → BlockCoreTail 2) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_2_3_constant (1024*u) hz hz₁
    rw [fam2_reflect_2_3_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_2_3_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_2_3_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2] : Fin 3 → BlockCoreTail 3) (by decide +kernel) h
  · have hdata := fam2Bareiss_pos_2_4_constant (1024*u) hz hz₁
    rw [fam2_reflect_2_4_constant u, constSmall_eq hs] at hdata
    have h := unscale_psd (a := (fam2Scale_2_4_constant : ℝ)) (b := u^3)
      (by norm_num [fam2Scale_2_4_constant]) (pow_pos hu 3) hdata
    exact psd_full_of_surj (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5] : Fin 6 → BlockCoreTail 4) (by decide +kernel) h

theorem fam2_zero_sum_blocks_psd {d : ℕ} (hd : 2^20 ≤ d) (k : Fin 3) (b : Fin 5) :
    (zeroSumForm (show 6 ≤ d by omega) k b).PosSemidef := by
  let u := invSqrtDimension d
  have hs : 6 ≤ d := by omega
  have ⟨hu,hub⟩ := WernerPeak11.fam2_parameter_range hd
  have hz : 0 < 1024*u := mul_pos (by norm_num) (show 0 < u from hu)
  have hz₁ : 1024*u ≤ 1 := by linarith [show u ≤ 1/1024 from hub]
  fin_cases k <;> fin_cases b
  · have hdata := fam2Bareiss_pos_0_0_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_0_0_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_0_0_zero_sum]) hu hdata
  · have hdata := fam2Bareiss_pos_0_1_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_0_1_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_0_1_zero_sum]) hu hdata
  · exact zero_tail_psd hs 0 2 (by decide)
  · exact zero_tail_psd hs 0 3 (by decide)
  · exact zero_tail_psd hs 0 4 (by decide)
  · have hdata := fam2Bareiss_pos_1_0_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_1_0_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_1_0_zero_sum]) hu hdata
  · have hdata := fam2Bareiss_pos_1_1_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_1_1_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_1_1_zero_sum]) hu hdata
  · exact zero_tail_psd hs 1 2 (by decide)
  · exact zero_tail_psd hs 1 3 (by decide)
  · exact zero_tail_psd hs 1 4 (by decide)
  · have hdata := fam2Bareiss_pos_2_0_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_2_0_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_2_0_zero_sum]) hu hdata
  · have hdata := fam2Bareiss_pos_2_1_zero_sum (1024*u) hz hz₁
    rw [fam2_reflect_2_1_zero_sum u, zeroSmall_eq hs] at hdata
    exact unscale_psd (by norm_num [fam2Scale_2_1_zero_sum]) hu hdata
  · exact zero_tail_psd hs 2 2 (by decide)
  · exact zero_tail_psd hs 2 3 (by decide)
  · exact zero_tail_psd hs 2 4 (by decide)

private def repTailIndex {d : ℕ} {b : Fin 5} :
    RepresentativeIndex d b → Option (Fin (d-repLabels b) × Fin (repTailSize b))
  | .inl _ => none
  | .inr a => some a

theorem fam2_representatives_psd {d : ℕ} (hd : 2^20 ≤ d) (k : Fin 3) (b : Fin 5) :
    (representativeForm (show 6 ≤ d by omega) k b).PosSemidef := by
  have hm : 0 < d-repLabels b := by have := repLabels_le_four b; omega
  have hs : 6 ≤ d := by omega
  refine orbitBlock_pos hm (representativeForm hs k b) (constantForm hs k b) (zeroSumForm hs k b)
    representativeBase repTailIndex (fam2_constant_blocks_psd hd k b) (fam2_zero_sum_blocks_psd hd k b) ?_
  intro i j
  have h := representative_block_entries hs k b i j
  cases i <;> cases j <;> simpa [repTailIndex, orbitCorrection] using h

/-- The full four-parameter Fam2 certificate follows from its 21 concrete blocks. -/
theorem fam2_psd_all_large {d : ℕ} (hd : 2^20 ≤ d) : WernerPeak11.Fam2PSD d := by
  letI : NeZero d := ⟨by omega⟩
  let w (k : Fin 3) (b : Fin 5) (i : Fin (Fintype.card (RepresentativeIndex d b))) :=
    representativeWord ((repLabels_le_four b).trans (by omega)) k ((Fintype.equivFin _).symm i)
  apply WernerStage11.fam2_psd_of_phase_blocks w
  · intro k b x hx
    obtain ⟨i,hi⟩ := representative_word_cover (show 4 ≤ d by omega) k b x hx
    exact ⟨Fintype.equivFin _ i, by simpa [w] using hi⟩
  · intro k b
    exact (fam2_representatives_psd hd k b).submatrix (Fintype.equivFin (RepresentativeIndex d b)).symm

/-- The explicit Fam2 witness transfers directly to both all-copy claims. -/
theorem fam2_main_all_large {d : ℕ} (hd : 2^20 ≤ d) :
    WernerStage8.MainA d (WernerPeak11.alphaFam2 d) ∧
      WernerStage8.MainB d (WernerPeak11.alphaFam2 d) :=
  WernerStage11.fam2_main_of_psd hd (fam2_psd_all_large hd)

#print axioms fam2_constant_blocks_psd
#print axioms fam2_zero_sum_blocks_psd
#print axioms fam2_representatives_psd
#print axioms fam2_psd_all_large
#print axioms fam2_main_all_large

end WernerStage12


