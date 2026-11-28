import Stage7Seed

open Matrix
open scoped Kronecker ComplexOrder

namespace WernerStage7

/-- A local positive effect comparison survives tensoring and testing against a joint vector. -/
theorem tensor_effect_dominance {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq η]
    (X E T : Square ι) (F : Square η) (h : (X-Tᴴ*E*T).PosSemidef) (hF : F.PosSemidef)
    (u : ι × η → ℂ) :
    let v := (T ⊗ₖ (1 : Square η)).mulVec u
    (star v ⬝ᵥ ((E ⊗ₖ F).mulVec v)).re ≤ (star u ⬝ᵥ ((X ⊗ₖ F).mulVec u)).re := by
  let Z := T ⊗ₖ (1 : Square η)
  have heq : Zᴴ * (E ⊗ₖ F) * Z = (Tᴴ * E * T) ⊗ₖ F := by
    dsimp [Z]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hp : (X ⊗ₖ F - Zᴴ * (E ⊗ₖ F) * Z).PosSemidef := by
    rw [heq]
    convert h.kronecker hF using 1
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [sub_mul]
  have hquad : star u ⬝ᵥ ((Zᴴ * (E ⊗ₖ F) * Z).mulVec u) =
      star (Z.mulVec u) ⬝ᵥ ((E ⊗ₖ F).mulVec (Z.mulVec u)) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using local_filter_quadratic (E ⊗ₖ F) Zᴴ u
  have hu := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad] at hu
  exact sub_nonneg.mp hu

theorem tensor_effect_complements {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η] (T0 T1 : Square ι) (h : T0+T1=1) (u : ι × η → ℂ) :
    (T0 ⊗ₖ (1 : Square η)).mulVec u + (T1 ⊗ₖ (1 : Square η)).mulVec u = u := by
  rw [← Matrix.add_mulVec, ← Matrix.add_kronecker, h, Matrix.one_kronecker_one, Matrix.one_mulVec]

end WernerStage7
