import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WernerStage7A1

def spectator (d : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then d^2 else d) else if j = 0 then d else 1

/-- The two-copy spectator contraction has rank one with the stated exact factors. -/
theorem spectator_factorization (d : ℝ) (hd : d ≠ 0) (A B : Fin 2 → ℝ) :
    (∑ i, ∑ j, A i * B j * spectator d i j) =
      d^2 * (A 0 + A 1 / d) * (B 0 + B 1 / d) := by
  simp [Fin.sum_univ_two, spectator]
  field_simp [hd]

end WernerStage7A1
