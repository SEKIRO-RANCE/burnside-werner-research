import CovariantUpperSource
import CovariantThreeBlockLimit13
import CovariantSlotBound13

open Matrix Set Filter
open scoped BigOperators ComplexOrder

namespace WernerStage13

set_option maxHeartbeats 1400000

open WernerStage7 (Four Square familyChoi)
open WernerPeak11 (invSqrtDimension)
open WernerStage12 (cStar)

theorem covariant_frontier_eventual_upper {bU : ℝ} (hbU : cStar < bU) :
    ∀ᶠ d : ℕ in atTop, ∀ w, CovariantFeasible d w → Real.sqrt (d : ℝ)*w ≤ bU := by
  apply covariant_upper_of_three_blocks _ hbU
  intro d hd w hw
  have hd₄ : 4 ≤ d := by omega
  have hd₆ : 6 ≤ d := by omega
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨t,z,ht₀,ht₁,hz₀,hz₁,hw,Q,hQ,p,hP,c,hc,hslot⟩ := covariantFeasible_has_coordinates hd₄ hw
  let b := ((1-z)/(d-t) : ℝ)
  let u := invSqrtDimension d
  let C := u*z/b
  let W := t*C
  let A := p 0/b
  let B := p 1/b
  let H := p 11/b
  let M := p 15/b
  let I := p 12/b
  let x := upperCoordinates t C W A B H M I
  let J := normalizedChoi d t z
  have hplus := hQ.1
  have hminus := hQ.2.1
  have hS := hQ.2.2.1
  have hK := hQ.2.2.2
  obtain ⟨hb,_,hC₀,hC₂,_,_,hscale⟩ :=
    normalized_witness_scaled_coordinates hd t z ht₀ ht₁ hz₀ hz₁ Q hminus hS hK
  change 0 < b at hb
  have hRem : (2 • familyChoi d (1 : ℂ) t b z - (J-Q)).PosSemidef := by
    have he : 2 • familyChoi d (1 : ℂ) t b z - (J-Q) = J+Q := by
      ext i j
      change (2 • J - (J-Q)) i j = (J+Q) i j
      simp only [two_nsmul, Matrix.sub_apply, Matrix.add_apply]
      ring
    exact he.symm ▸ hplus
  have hbound (i : Fin 17) (hi : i = 0 ∨ i = 1 ∨ i = 11 ∨ i = 12 ∨ i = 15) : |p i/b| ≤ 2 := by
    have hperm : slotRepresentative i 1 ≠ 3 ∧ slotRepresentative i 3 ≠ 1 := by
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rw [abs_div, abs_of_pos hb, hc]
    apply (div_le_iff₀ hb).2
    simpa [hperm.1,hperm.2] using
      abs_slot_coefficient_le_choi_diagonal_sum hd₄ b z (J-Q) hminus hRem c hslot (slotRepresentative i)
  have hp := evaluateForm_psd_of_mem_covariantWitnessSet hQ hP
  have hrawP := upperRawPositive_psd hd₆ (choiCoefficients (b : ℂ) t z) p (hp 1)
  have hrawB := upperRawCorrection_psd hd₆ b t z p (hp 2)
  have hrawS := upperRawS_psd hd₆ ht₁ hQ p hP u
  have hden : b⁻¹*u^2 = 1+C*u-t*u^2 := by
    have hnorm := normalizedChoi_normalization (d := d) (t := t) (z := z) hd₂ ht₁
    change ((d : ℝ)-t)*b+z = 1 at hnorm
    have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdu : (d : ℝ)*u^2 = 1 := by
      dsimp [u,invSqrtDimension]
      rw [inv_pow, Real.sq_sqrt hdR.le, mul_inv_cancel₀ hdR.ne']
    dsimp only [C]
    field_simp [hb.ne']
    linear_combination -u^2*hnorm+b*hdu
  have eP : b⁻¹ • upperRawPositive p = upperPositiveBlock x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperRawPositive, upperPositiveBlock, x, upperCoordinates, A,B,H,M,I] <;> ring
  have eB : b⁻¹ • upperRawCorrection b p = upperCorrectionBlock x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperRawCorrection, upperCorrectionBlock, x, upperCoordinates, A,B] <;>
      field_simp [hb.ne'] <;> ring
  have eS : b⁻¹ • upperRawS (d-2 : ℕ) u b t z p = finiteUpperS (u,x) := by
    have hu := upperCorrectionScale_dimension hd
    change upperCorrectionScale u = ((d : ℝ)-2)⁻¹ at hu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperRawS, upperRawSTop, upperRawCorrection, finiteUpperS, hu, x, upperCoordinates,
        Nat.cast_sub hd₂, A,B,H,M,I,W,C, hden] <;>
      field_simp [hb.ne'] <;> ring
  refine ⟨t,C,W,A,B,H,M,I,x,rfl,⟨ht₀,ht₁⟩,⟨hC₀,hC₂.le⟩,rfl,
    hbound 0 (by simp),hbound 1 (by simp),hbound 11 (by simp),hbound 15 (by simp),hbound 12 (by simp),
    eP ▸ hrawP.smul (inv_nonneg.mpr hb.le),eS ▸ hrawS.smul (inv_nonneg.mpr hb.le),
    eB ▸ hrawB.smul (inv_nonneg.mpr hb.le),?_⟩
  rw [hw]
  exact hscale

#print axioms covariant_frontier_eventual_upper

end WernerStage13
