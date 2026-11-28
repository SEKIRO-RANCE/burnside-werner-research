import NoGoEntries
import Stage7WitnessData
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {d : ℕ}

private theorem cast_delta {ι : Type*} [DecidableEq ι] (i j : ι) :
    ((delta i j : ℚ) : ℂ) = delta i j := by by_cases h : i = j <;> simp [delta,h]

private theorem star_rat (x : ℚ) : star (x : ℂ) = x := by simp

private theorem choi_rational_entry (L R : Pair d → ℚ) (i j : Pair d) (a t b c : ℂ) :
    choiAction (familyChoi d a t b c) (outer (fun p => L p) (fun p => R p)) i j =
      a*b*(entryCoefficient L R i j 0 : ℂ) + t*b*(entryCoefficient L R i j 1 : ℂ) +
      a*c*(entryCoefficient L R i j 2 : ℂ) + t*c*(entryCoefficient L R i j 3 : ℂ) := by
  rcases i with ⟨i₀,i₁⟩
  rcases j with ⟨j₀,j₁⟩
  rw [family_choi_entry]
  simp only [Matrix.trace, Matrix.diag, outer, vecMulVec_apply, Pi.star_apply, star_rat,
    entryCoefficient, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  by_cases hi : i₀ = j₀ <;> by_cases hj : i₁ = j₁ <;>
    simp [delta, Prod.mk.injEq, hi, hj] <;> ring

theorem RationalWitness.quadratic (s : RationalWitness d) (a t b c : ℝ) :
    (star s.test ⬝ᵥ ((omega (a:ℂ) (t:ℂ) (b:ℂ) (c:ℂ) s.vector).mulVec s.test)).re =
      a*b*(s.coefficient 0 : ℝ) + t*b*(s.coefficient 1 : ℝ) +
      a*c*(s.coefficient 2 : ℝ) + t*c*(s.coefficient 3 : ℝ) := by
  have hw : maximallyCorrelated d - s.vector = fun p => ((s.w p : ℚ) : ℂ) := by
    funext p
    change _ = ((delta p.1 p.2 - s.v p : ℚ) : ℂ)
    push_cast
    rw [cast_delta]
    rfl
  unfold omega
  rw [hw]
  unfold RationalWitness.vector RationalWitness.test
  simp only [dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, star_rat, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, choi_rational_entry]
  simp only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  unfold RationalWitness.coefficient RationalWitness.coefficientRow
  push_cast
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  abel

end WernerStage7
