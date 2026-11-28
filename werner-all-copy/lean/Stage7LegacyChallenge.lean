import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

namespace WernerStage4

abbrev Index (d k : ℕ) := Fin k → Fin d
abbrev Op (d k : ℕ) := Matrix (Index d k) (Index d k) ℂ
abbrev Outside {k : ℕ} (s : Finset (Fin k)) := {i : Fin k // i ∉ s}

def splice {d k : ℕ} (s : Finset (Fin k))
    (x : Outside s → Fin d) (z : s → Fin d) : Index d k :=
  fun i => if hi : i ∈ s then z ⟨i, hi⟩ else x ⟨i, hi⟩

def partialTrace {d k : ℕ} (s : Finset (Fin k)) (X : Op d k) :
    Matrix (Outside s → Fin d) (Outside s → Fin d) ℂ :=
  fun x y => ∑ z : s → Fin d, X (splice s x z) (splice s y z)

noncomputable def frobeniusSq {i j : Type*} [Fintype i] [Fintype j] (X : Matrix i j ℂ) : ℝ :=
  ∑ x, ∑ y, Complex.normSq (X x y)

noncomputable def qWord {d k : ℕ} (α : ℝ) (X : Op d k) : ℝ :=
  ∑ s : Finset (Fin k), α ^ s.card * frobeniusSq (partialTrace s X)

/-- Lexicographic base-`d` coordinates, with the first tensor site most significant. -/
def wordIndex (d k : ℕ) : Index d k ≃ Fin (d ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin d))).trans finFunctionFinEquiv

/-- The sum of the squared partial traces over every subset of copies. -/
noncomputable def Q_dk (d k : ℕ) (α : ℝ)
    (X : Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ) : ℝ :=
  qWord α (X.submatrix (wordIndex d k) (wordIndex d k))

def IsUndistillable (d k : ℕ) (α : ℝ) : Prop :=
  ∀ X : Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ, X.rank ≤ 2 → 0 ≤ Q_dk d k α X

/-- Signature for the six-copy certificate using only uniform single-copy placements. -/
def SingletonSixGoal : Prop :=
  IsUndistillable 3 1 (-1 / 2) → IsUndistillable 3 2 (-1 / 2) → IsUndistillable 3 3 (-1 / 2) →
    IsUndistillable 3 6 (-2 / 5)

/-- Signature for the combined-register certificate. -/
def GroupedSixGoal : Prop :=
  IsUndistillable 27 1 (-1 / 2) → IsUndistillable 243 1 (-1 / 2) → IsUndistillable 3 3 (-1 / 2) →
    IsUndistillable 3 6 (-413539 / 1000000)

/-- The combined-register endpoint with the uniform one-copy bound proved inside Lean. -/
def ThreeCopySixGoal : Prop :=
  IsUndistillable 3 3 (-1 / 2) → IsUndistillable 3 6 (-413539 / 1000000)

end WernerStage4

namespace WernerStage4

def Qutrit6Statement : Prop :=
  IsUndistillable 3 1 (-1 / 2) →
  IsUndistillable 3 2 (-1 / 2) →
  IsUndistillable 3 3 (-1 / 2) →
  IsUndistillable 3 6 (-440140709463 / 1099511627776)

def Qutrit6ConditionalStatement : Prop :=
  IsUndistillable 3 1 (-1 / 2) →
  IsUndistillable 3 2 (-1 / 2) →
  IsUndistillable 3 3 (-1 / 2) →
  IsUndistillable 3 4 (-497911 / 1000000) →
  IsUndistillable 3 5 (-235 / 498) →
  IsUndistillable 3 6 (-11645729816671 / 26388279066624)

def Qutrit7Statement : Prop :=
  IsUndistillable 3 1 (-1 / 2) →
  IsUndistillable 3 2 (-1 / 2) →
  IsUndistillable 3 3 (-1 / 2) →
  IsUndistillable 3 7 (-6846938472929 / 17592186044416)

def UniformStatement (k : ℕ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → IsUndistillable d 1 (-1/2) → IsUndistillable d 2 (-1/2) →
    IsUndistillable d 3 (-1/2) →
    IsUndistillable d k (-(k : ℝ) / ((d : ℝ)*((k : ℝ)-3)+6))

end WernerStage4

namespace WernerStage4

/-- The closed endpoint with just the three-copy input. -/
def UniversalClosedStatement : Prop :=
  ∀ d k : ℕ, 3 ≤ d → 4 ≤ k → IsUndistillable d 3 (-1 / 2) →
    IsUndistillable d k (-(k : ℝ) / ((d : ℝ) * ((k : ℝ) - 3) + 6))

/-- Every finite-copy closed endpoint is strictly below the partial-transpose threshold. -/
def StrictNPTStatement : Prop :=
  ∀ d k : ℕ, 3 ≤ d → 4 ≤ k →
    -(k : ℝ) / ((d : ℝ) * ((k : ℝ) - 3) + 6) < -(1 : ℝ) / (d : ℝ)

def QutritRootStatement : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃! K : ℝ, K ∈ Set.Ioo (3 : ℝ) (243 / 80) ∧
    3 * (1 - K / (k : ℝ)) ^ k + 12 - 4 * K = 0

end WernerStage4
