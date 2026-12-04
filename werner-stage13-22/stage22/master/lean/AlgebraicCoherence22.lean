module

public import D5TransferImports20
import Mathlib.Tactic.Ring

public section

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage22

local instance : IsProperStar ℂ where
  eq_zero_of_star_mul_self_eq_zero h := (mul_eq_zero.mp h).elim (star_eq_zero.mp) id

/-- The two-entry coherence bound follows from the quadratic form on a single vector
when the first diagonal entry is positive. A zero pivot forces its column to vanish. -/
theorem psd_2x2_coherence_algebraic (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) :
    Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  have h₀₀ := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))
  have hstar₀₀ : star (M 0 0) = M 0 0 := congrFun (congrFun hM.isHermitian.eq 0) 0
  have h₁₀ : M 1 0 = star (M 0 1) := (congrFun (congrFun hM.isHermitian.eq 1) 0).symm
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rcases h₀₀.1.eq_or_lt with hpivot | hpivot
  · have hz₀₀ : M 0 0 = 0 := Complex.ext hpivot.symm h₀₀.2.symm
    let e : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    have hquad : star e ⬝ᵥ (M *ᵥ e) = 0 := by
      simp [e, dotProduct, Matrix.mulVec, hz₀₀]
    have hz := congrFun (hM.dotProduct_mulVec_zero_iff.mp hquad) (1 : Fin 2)
    have hz₁₀ : M 1 0 = 0 := by
      simpa [e, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hne] using hz
    have hz₀₁ : M 0 1 = 0 := by simpa [h₁₀] using hz₁₀
    simp [hz₀₀, hz₀₁]
  · let v : Fin 2 → ℂ := fun i => if i = 0 then M 0 1 else -M 0 0
    have hquad : star v ⬝ᵥ (M *ᵥ v) =
        M 0 0 * (M 0 0 * M 1 1 - star (M 0 1) * M 0 1) := by
      simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        ite_true, ite_eq_right hne, h₁₀, star_neg, hstar₀₀]
      ring
    have hre : (star (M 0 1)).re = (M 0 1).re := rfl
    have him : (star (M 0 1)).im = -(M 0 1).im := rfl
    have hnorm : (star (M 0 1) * M 0 1).re = Complex.normSq (M 0 1) := by
      rw [Complex.mul_re, hre, him, Complex.normSq_apply]
      ring
    have hreal : (star v ⬝ᵥ (M *ᵥ v)).re =
        (M 0 0).re * ((M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1)) := by
      rw [hquad, Complex.mul_re, ← h₀₀.2, zero_mul, sub_zero, Complex.sub_re, hnorm,
        Complex.mul_re, ← h₀₀.2, zero_mul, sub_zero]
    have hnonneg := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    rw [hreal] at hnonneg
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg hpivot)

end WernerStage22
