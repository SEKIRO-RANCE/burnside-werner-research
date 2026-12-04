module

public import D5TransferImports20
public import D5PhysicalCones22
public import RectangularWerner22
public import IntervalSlices22
import Mathlib.Tactic.NormNum

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

namespace WernerStage13
end WernerStage13

open Matrix WernerStage8 WernerStage13 WernerStage18
open WernerStage7 (choiAction outer transposeInput)
open scoped BigOperators ComplexOrder Complex.SMul

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage7.Pair WernerStage8.Square WernerStage8.Pair

namespace WernerStage19

noncomputable def d5HistoricalSourceScale20 : ℝ :=
  20839457901301470420831667363 / 500000000000000000000000000000

theorem d5_rectangular_product_choi :
    d5RectangularJoint = rectangularProductChoi d5RectangularLeft d5RectangularRight :=
  Matrix.ext d5_rectangular_joint_entry

theorem d5_rectangular_source_action :
    choiAction d5RectangularJoint (outer (maximallyCorrelated 25) (maximallyCorrelated 25)) =
      d5HistoricalSourceScale20 • ((1 : Square (Pair 5)) + rectangularAlpha5 • swapMatrix 5) := by
  apply Matrix.ext
  intro a b
  change (∑ i : Pair 25, ∑ j : Pair 25, d5RectangularJoint (i,a) (j,b) *
      (maximallyCorrelated 25 i * star (maximallyCorrelated 25 j))) = _
  simp only [Fintype.sum_prod_type (α₁ := Fin 25) (α₂ := Fin 25), maximallyCorrelated, delta,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdiag (p : Fin 25) : (∑ r : Fin 25, ∑ q : Fin 25,
      if p = r then d5RectangularJoint ((p,r),a) ((q,q),b) else 0) =
      ∑ q : Fin 25, d5RectangularJoint ((p,p),a) ((q,q),b) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hdiag]
  rw [d5_rectangular_source_image a b]
  have hI : ((41678915802602940841663334726 : ℂ) / d5PTScale) =
      (d5HistoricalSourceScale20 : ℂ) := by
    norm_num [d5HistoricalSourceScale20, d5PTScale]
  have hF : ((-8394579013044595978728468234 : ℂ) / d5PTScale) =
      ((d5HistoricalSourceScale20 * rectangularAlpha5 : ℝ) : ℂ) := by
    norm_num [d5HistoricalSourceScale20, rectangularAlpha5, d5PTScale]
  rw [hI, hF, smul_add, smul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.one_apply,
    swapMatrix, delta]

/-- Historical five-dimensional endpoint and its closed interval of undistillability. -/
theorem npt_bound_entanglement_d5_historical_uncond :
    rectangularAlpha5 < -(1 : ℝ) / 5 ∧
      IsState (rhoW 5 rectangularAlpha5) ∧ IsNPT (rhoW 5 rectangularAlpha5) ∧
      MainA 5 rectangularAlpha5 ∧
      ∀ α : ℝ, rectangularAlpha5 ≤ α → α ≤ 1 →
        ∀ k : ℕ, 1 ≤ k → IsUndistillable 5 k α := by
  let J := rectangularProductChoi d5RectangularLeft d5RectangularRight
  have hj : d5RectangularJoint = J := d5_rectangular_product_choi
  have hcancel : J - d5RectangularAuxiliary = d5RectangularLower := by
    rw [d5RectangularAuxiliary, hj, sub_sub_cancel]
  have hUpper : (J + d5RectangularAuxiliary).PosSemidef :=
    hj ▸ d5_rectangular_upper_psd
  have hLower : (J - d5RectangularAuxiliary).PosSemidef := by
    rw [hcancel]
    exact d5_rectangular_lower_psd
  have hPartial : (transposeInput d5RectangularAuxiliary).PosSemidef :=
    d5_rectangular_partial_psd
  have hKernel : ∀ i a b, ∑ j, (J - d5RectangularAuxiliary) (i,a) (j,b) *
      star (maximallyCorrelated 25 j) = 0 := by
    intro i a b
    rw [hcancel]
    simp only [Fintype.sum_prod_type, maximallyCorrelated, delta, apply_ite star, star_one, star_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact d5_rectangular_source_kernel (i,a) b
  have hSource : choiAction J (outer (maximallyCorrelated 25) (maximallyCorrelated 25)) =
      d5HistoricalSourceScale20 • ((1 : Square (Pair 5)) + rectangularAlpha5 • swapMatrix 5) :=
    hj ▸ d5_rectangular_source_action
  have hs : 0 < d5HistoricalSourceScale20 := by norm_num [d5HistoricalSourceScale20]
  obtain ⟨hState, hNpt, hBell, hAll⟩ := WernerStage22.rectangular_werner_main (p := 25) (d := 5)
    (by decide +kernel) _ _ rectangular_alpha5_range.1 rectangular_alpha5_range.2 hs
    d5RectangularLeft d5RectangularRight d5RectangularAuxiliary (maximallyCorrelated 25)
    d5_rectangular_left_posDef d5_rectangular_right_posDef.posSemidef
    hUpper hLower hPartial hKernel hSource
  have hNeg : rectangularAlpha5 < 0 := rectangular_alpha5_range.2.trans (by norm_num)
  exact ⟨rectangular_alpha5_range.2, hState, hNpt, hBell,
    WernerStage22.all_copies_interval_slices 5 (by decide +kernel) rectangularAlpha5
      rectangular_alpha5_range.1 hNeg hAll⟩

#print axioms d5_rectangular_product_choi
#print axioms d5_rectangular_source_action
#print axioms npt_bound_entanglement_d5_historical_uncond

end WernerStage19
