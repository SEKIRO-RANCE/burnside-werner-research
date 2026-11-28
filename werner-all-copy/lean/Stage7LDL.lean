import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexOrder

namespace WernerStage7Blocks

/-- An integer Gram equality certifies positive semidefiniteness over ℂ. -/
theorem pos_of_int_ldl {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n → ℤ) (den : ℤ) (hden : 0 < den) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, den * A i j = ∑ k, L i k * p k * L j k) :
    Matrix.PosSemidef (fun i j : Fin n => (A i j : ℂ)) := by
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (L i j : ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (p i : ℂ))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    rw [← Complex.ofReal_intCast]
    exact Complex.zero_le_real.mpr (by exact_mod_cast hp i)
  have hG : (B * D * B.conjTranspose).PosSemidef := hD.mul_mul_conjTranspose_same B
  have hscalar : 0 ≤ (den : ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast hden.le)
  rw [show (fun i j : Fin n => (A i j : ℂ)) = (den : ℝ)⁻¹ • (B * D * B.conjTranspose) by
    ext i j
    have hC : (den : ℂ) * (A i j : ℂ) = ∑ k, (L i k : ℂ) * (p k : ℂ) * (L j k : ℂ) := by
      exact_mod_cast h i j
    have hne : (den : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
    change (A i j : ℂ) = (((den : ℝ)⁻¹ : ℝ) : ℂ) * (B * D * B.conjTranspose) i j
    rw [Complex.ofReal_inv, Complex.ofReal_intCast, Matrix.mul_apply]
    calc
      _ = (den : ℂ)⁻¹ * ((den : ℂ) * (A i j : ℂ)) := by simp [hne]
      _ = _ := by
        rw [hC]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [show (B * D) i k = B i k * (p k : ℂ) from Matrix.mul_diagonal _ _ _ _,
          Matrix.conjTranspose_apply]
        simp [B]]
  exact hG.smul hscalar

end WernerStage7Blocks
