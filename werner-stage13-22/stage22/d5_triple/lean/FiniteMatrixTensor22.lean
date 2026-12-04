module

public import AlgebraicGram22
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace WernerStage22

theorem finite_positive_gram {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : ∃ G : Matrix n n ℂ, A = Gᴴ * G :=
  algebraic_positive_gram hA

theorem finite_kronecker_posSemidef {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨G, hG⟩ := finite_positive_gram hA
  obtain ⟨H, hH⟩ := finite_positive_gram hB
  rw [hG, hH, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact posSemidef_conjTranspose_mul_self _

theorem finite_kronecker_posDef {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef :=
  (finite_kronecker_posSemidef hA.posSemidef hB.posSemidef).posDef_iff_isUnit.mpr
    (hA.isUnit.kronecker hB.isUnit)

end WernerStage22

