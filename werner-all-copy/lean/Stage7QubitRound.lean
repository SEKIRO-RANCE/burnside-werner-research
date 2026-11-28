import Stage7Scalars

open scoped BigOperators

namespace WernerStage7Scalars

def bellCoefficient (a b i j : Bool) : ℤ :=
  if j == (i ^^ a) then (if b && i then -1 else 1) else 0

def acceptedAmplitude (a b c d m i j : Bool) : ℤ :=
  ∑ s : Bool, ∑ t : Bool,
    if (i ^^ s) == m && (j ^^ t) == m then bellCoefficient a b i j * bellCoefficient c d s t else 0

/-- Exact matrix-element law for matching target measurements after both controlled-NOT gates. -/
theorem matching_target_amplitude (a b c d m i j : Bool) :
    acceptedAmplitude a b c d m i j =
      if a == c then (if d && m then -1 else 1) * bellCoefficient a (b ^^ d) i j else 0 := by
  revert a b c d m i j
  decide

theorem recurrence_from_pair_weights (f : ℝ) :
    let q := (1-f)/3
    recurrence f = (f^2+q^2)/((f+q)^2+4*q^2) ∧ 0 < (f+q)^2+4*q^2 := by
  let q := (1-f)/3
  change recurrence f = _ ∧ 0 < (f+q)^2+4*q^2
  have hscalar : 0 < 8*f^2-4*f+5 := by nlinarith [sq_nonneg (f-1/4)]
  have hs : (f+q)^2+4*q^2 = (8*f^2-4*f+5)/9 := by dsimp [q]; ring
  constructor
  · rw [hs, recurrence]
    field_simp [hscalar.ne']
    ring
  · rw [hs]
    positivity

end WernerStage7Scalars
