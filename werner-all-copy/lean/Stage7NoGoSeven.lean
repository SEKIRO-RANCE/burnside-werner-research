import Stage7SevenData
import Stage7WitnessCoefficients
import NoGoWitness

open Matrix WernerStage7NoGo

namespace WernerStage7

private def realQuadratic (s : RationalWitness 7) (a t b c : ℝ) : ℝ :=
  (star s.test ⬝ᵥ ((omega (a:ℂ) (t:ℂ) (b:ℂ) (c:ℂ) s.vector).mulVec s.test)).re

private def unscaled (p : ParameterForm) (a t b c : ℝ) : ℝ :=
  a*b*p.a + t*b*p.b + a*c*p.c + t*c*p.e

private theorem outer_identity (a t b c : ℝ) :
    realQuadratic sevenOuterWitness a t b c = unscaled sevenOuter a t b c := by
  rw [realQuadratic, RationalWitness.quadratic, sevenOuterWitness_coeff0, sevenOuterWitness_coeff1,
    sevenOuterWitness_coeff2, sevenOuterWitness_coeff3]
  norm_num [unscaled, sevenOuter]

private theorem inner_identity (a t b c : ℝ) :
    realQuadratic sevenInnerWitness a t b c = unscaled sevenInner a t b c := by
  rw [realQuadratic, RationalWitness.quadratic, sevenInnerWitness_coeff0, sevenInnerWitness_coeff1,
    sevenInnerWitness_coeff2, sevenInnerWitness_coeff3]
  norm_num [unscaled, sevenInner]

theorem seven_lower_witness (ell beta : ℝ) (hl : 1/7 < ell) (hh : ell ≤ 1)
    (hβ : boundary 7 ell < beta) :
    ∃ v : Pair 7 → ℂ, ∃ x : Pair 7 ⊕ Pair 7 → ℂ,
      (star x ⬝ᵥ ((omega 1 (ell:ℂ) 1 (beta:ℂ) v).mulVec x)).re < 0 := by
  rcases seven_coefficient_negative ell beta hl hh hβ with hn | hn
  · refine ⟨sevenOuterWitness.vector, sevenOuterWitness.test, ?_⟩
    change realQuadratic sevenOuterWitness 1 ell 1 beta < 0
    rw [outer_identity]
    unfold unscaled ParameterForm.eval at *
    nlinarith only [hn]
  · refine ⟨sevenInnerWitness.vector, sevenInnerWitness.test, ?_⟩
    change realQuadratic sevenInnerWitness 1 ell 1 beta < 0
    rw [inner_identity]
    unfold unscaled ParameterForm.eval at *
    nlinarith only [hn]

theorem lower_dimensional_no_go : LowerDimensionalNoGo :=
  lower_no_go_of_seven seven_lower_witness

#print axioms lower_dimensional_no_go

end WernerStage7
