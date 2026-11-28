import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

abbrev Square (ι : Type*) := Matrix ι ι ℂ
abbrev Pair (d : ℕ) := Fin d × Fin d
abbrev Four (d : ℕ) := Pair d × Pair d
abbrev Index (d k : ℕ) := Fin k → Fin d
abbrev Outside {k : ℕ} (s : Finset (Fin k)) := {i : Fin k // i ∉ s}
abbrev Qubit := Pair 2

def delta {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (x y : ι) : R :=
  if x = y then 1 else 0

def swapMatrix (d : ℕ) : Square (Pair d) :=
  fun a b => delta a (b.2, b.1)

noncomputable def werner8Pair : Square (Pair 8) :=
  (1 / 1448 : ℂ) • ((23 : ℂ) • 1 - (3 : ℂ) • swapMatrix 8)

noncomputable def rhoW8 : Square (Fin 64) :=
  let e : Pair 8 ≃ Fin 64 := finProdFinEquiv
  werner8Pair.submatrix e.symm e.symm

def transposeRight {ι η : Type*} {R : Type*}
    (X : Matrix (ι × η) (ι × η) R) : Matrix (ι × η) (ι × η) R :=
  fun a b => X (a.1, b.2) (b.1, a.2)

def IsNPT {ι η : Type*} [Fintype ι] [Fintype η] (X : Square (ι × η)) : Prop :=
  ∃ v : ι × η → ℂ, (star v ⬝ᵥ ((transposeRight X).mulVec v)).re < 0

def IsState {ι : Type*} [Fintype ι] (X : Square ι) : Prop :=
  X.PosSemidef ∧ X.trace = 1

noncomputable def rhoCopies (k : ℕ) : Square (Index 8 k × Index 8 k) :=
  fun a b => ∏ i : Fin k, werner8Pair (a.1 i, a.2 i) (b.1 i, b.2 i)

noncomputable def krausBranch {k : ℕ}
    (A B : Matrix (Fin 2) (Index 8 k) ℂ) : Square Qubit :=
  (A ⊗ₖ B) * rhoCopies k * (A ⊗ₖ B)ᴴ

noncomputable def separableOutput {k m : ℕ}
    (A B : Fin m → Matrix (Fin 2) (Index 8 k) ℂ) : Square Qubit :=
  ∑ i, krausBranch (A i) (B i)

noncomputable def bellNumerator (τ : Square Qubit) : ℝ :=
  ((τ (0, 0) (0, 0) + τ (0, 0) (1, 1) + τ (1, 1) (0, 0) + τ (1, 1) (1, 1)).re) / 2

noncomputable def bellBound : ℝ := (1 + Real.sqrt 2) / 4

/-- Multiplying by the positive success trace gives the normalized fidelity inequality. -/
def MainA : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ A B : Fin m → Matrix (Fin 2) (Index 8 k) ℂ,
    0 < (separableOutput A B).trace.re →
      bellNumerator (separableOutput A B) ≤ bellBound * (separableOutput A B).trace.re

def splice {d k : ℕ} (s : Finset (Fin k))
    (x : Outside s → Fin d) (z : s → Fin d) : Index d k :=
  fun i => if hi : i ∈ s then z ⟨i, hi⟩ else x ⟨i, hi⟩

def partialTrace {d k : ℕ} (s : Finset (Fin k)) (X : Square (Index d k)) :
    Matrix (Outside s → Fin d) (Outside s → Fin d) ℂ :=
  fun x y => ∑ z : s → Fin d, X (splice s x z) (splice s y z)

noncomputable def frobeniusSq {i j : Type*} [Fintype i] [Fintype j]
    (X : Matrix i j ℂ) : ℝ := ∑ x, ∑ y, Complex.normSq (X x y)

noncomputable def qWord {d k : ℕ} (α : ℝ) (X : Square (Index d k)) : ℝ :=
  ∑ s : Finset (Fin k), α ^ s.card * frobeniusSq (partialTrace s X)

def wordIndex (d k : ℕ) : Index d k ≃ Fin (d ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin d))).trans finFunctionFinEquiv

noncomputable def Q_dk (d k : ℕ) (α : ℝ) (X : Square (Fin (d ^ k))) : ℝ :=
  qWord α (X.submatrix (wordIndex d k) (wordIndex d k))

def IsUndistillable (d k : ℕ) (α : ℝ) : Prop :=
  ∀ X : Square (Fin (d ^ k)), X.rank ≤ 2 → 0 ≤ Q_dk d k α X

def MainB : Prop := ∀ k : ℕ, 1 ≤ k → IsUndistillable 8 k (-3 / 23)

def outer {ι : Type*} (v w : ι → ℂ) : Square ι := vecMulVec v (star w)

def maximallyCorrelated (d : ℕ) : Pair d → ℂ := fun x => delta x.1 x.2

def PowerIndex (ι : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => ι × PowerIndex ι n

def tensorPower {ι : Type} (A : Square ι) : (n : ℕ) → Square (PowerIndex ι n)
  | 0 => (1 : Square Unit)
  | n + 1 => A ⊗ₖ tensorPower A n

def CompletelyCopositiveOnTwoBlocks {ι η : Type*}
    (S : Square ι →ₗ[ℂ] Square η) : Prop :=
  ∀ A B C D : Square ι, (fromBlocks A B C D).PosSemidef →
    (fromBlocks (S Aᵀ) (S Bᵀ) (S Cᵀ) (S Dᵀ)).PosSemidef

def CompletelyPositiveOnTwoBlocks {ι η : Type*}
    (S : Square ι →ₗ[ℂ] Square η) : Prop :=
  ∀ A B C D : Square ι, (fromBlocks A B C D).PosSemidef →
    (fromBlocks (S A) (S B) (S C) (S D)).PosSemidef

def choiAction {ι η : Type*} [Fintype ι] (J : Square (ι × η)) :
    Square ι →ₗ[ℂ] Square η where
  toFun X := fun a b => ∑ i, ∑ j, J (i,a) (j,b) * X i j
  map_add' X Y := by
    ext a b
    change (∑ i, ∑ j, J (i,a) (j,b) * (X i j + Y i j)) =
      (∑ i, ∑ j, J (i,a) (j,b) * X i j) + (∑ i, ∑ j, J (i,a) (j,b) * Y i j)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    change (∑ i, ∑ j, J (i,a) (j,b) * (c * X i j)) =
      c * (∑ i, ∑ j, J (i,a) (j,b) * X i j)
    simp only [Finset.mul_sum, mul_left_comm (J (_,_) (_,_)) c]

def transposeInput {ι η : Type*} {R : Type*}
    (J : Matrix (ι × η) (ι × η) R) : Matrix (ι × η) (ι × η) R :=
  fun a b => J (b.1, a.2) (a.1, b.2)

/-- Choi matrix of the local trace-transpose map. -/
def choiL {R : Type*} [Ring R] (d : ℕ) (a t : R) : Matrix (Pair d) (Pair d) R :=
  fun p q => a * delta p q - t * delta p (q.2, q.1)

/-- Choi matrix of the local trace-identity map. -/
def choiM {R : Type*} [Ring R] (d : ℕ) (b c : R) : Matrix (Pair d) (Pair d) R :=
  fun p q => b * delta p q + c * delta p.1 p.2 * delta q.1 q.2

def familyChoi {R : Type*} [Ring R] (d : ℕ) (a t b c : R) :
    Matrix (Four d) (Four d) R :=
  fun p q => choiL d a t (p.1.1, p.2.1) (q.1.1, q.2.1) *
    choiM d b c (p.1.2, p.2.2) (q.1.2, q.2.2)

def appendixJ : Matrix (Four 8) (Four 8) ℚ := familyChoi 8 5 3 18 37

def coord {d : ℕ} (x : Four d) (i : Fin 4) : Fin d :=
  ![x.1.1, x.1.2, x.2.1, x.2.2] i

def permutationsWithCoefficients : List ((Fin 4 → Fin 4) × ℚ) :=
  [(![0,1,2,3],88), (![0,1,3,2],77), (![0,2,1,3],16), (![0,2,3,1],24),
   (![0,3,1,2],24), (![0,3,2,1],16), (![1,0,2,3],380), (![1,0,3,2],40),
   (![1,2,0,3],-288), (![1,2,3,0],128), (![1,3,0,2],-525), (![1,3,2,0],760),
   (![2,0,1,3],-288), (![2,0,3,1],-525), (![2,1,0,3],884), (![2,1,3,0],-876),
   (![2,3,0,1],612), (![2,3,1,0],-756), (![3,0,1,2],128), (![3,0,2,1],760),
   (![3,1,0,2],-876), (![3,1,2,0],2060), (![3,2,0,1],-756), (![3,2,1,0],-172)]

def appendixQ40At (site : Fin 4) : Matrix (Four 8) (Four 8) ℚ :=
  fun p q =>
    (permutationsWithCoefficients.map fun (π, a) =>
      a * delta (if site = 0 then coord q 0 else coord p 0)
                (if site = π 0 then coord p (π 0) else coord q (π 0)) *
          delta (if site = 1 then coord q 1 else coord p 1)
                (if site = π 1 then coord p (π 1) else coord q (π 1)) *
          delta (if site = 2 then coord q 2 else coord p 2)
                (if site = π 2 then coord p (π 2) else coord q (π 2)) *
          delta (if site = 3 then coord q 3 else coord p 3)
                (if site = π 3 then coord p (π 3) else coord q (π 3))).sum

def appendixQ : Matrix (Four 8) (Four 8) ℚ := (1 / 40 : ℚ) • appendixQ40At 1

def appendixGram (kind : Fin 3) : Matrix (Four 8) (Four 8) ℚ :=
  if kind = 0 then (40 : ℚ) • appendixJ + appendixQ40At 1
  else if kind = 1 then (40 : ℚ) • appendixJ - appendixQ40At 1
  else appendixQ40At 0

def phase (site : Fin 4) (x : Four 8) (j : Fin 8) : ℤ :=
  2 * delta (coord x site) j - delta x.1.1 j - delta x.1.2 j -
    delta x.2.1 j - delta x.2.2 j

def appendixSite (kind : Fin 3) : Fin 4 := if kind = 2 then 0 else 1

def appendixRepresentative (kind : Fin 3) (block : Fin 5) : Four 8 :=
  let r : Four 8 := ![ ((0,0),(0,0)), ((0,0),(0,1)), ((1,0),(1,1)),
    ((1,0),(1,2)), ((1,0),(2,3)) ] block
  if kind = 2 then ((r.1.2,r.1.1),r.2) else r

def AppendixA : Prop :=
  let J : Square (Four 8) := appendixJ.map Rat.cast
  let Q : Square (Four 8) := appendixQ.map Rat.cast
  (J + Q).PosSemidef ∧ (J - Q).PosSemidef ∧ (transposeInput Q).PosSemidef ∧
    ∀ p : Four 8, ∀ y : Pair 8, ∑ i : Fin 8, (J - Q) p ((i,i),y) = 0

def omega {d : ℕ} (a t b c : ℂ) (v : Pair d → ℂ) : Square (Pair d ⊕ Pair d) :=
  let C := choiAction (familyChoi d a t b c)
  let w := maximallyCorrelated d - v
  fromBlocks (C (outer w w)) (C (outer v w)) (C (outer w v)) (C (outer v v))

def LowerDimensionalNoGo : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 7 → ∀ a t b c : ℝ,
    |t| ≤ a → 0 ≤ b → 0 ≤ b + d * c →
    IsNPT (choiAction (familyChoi d (a : ℂ) (t : ℂ) (b : ℂ) (c : ℂ))
      (outer (maximallyCorrelated d) (maximallyCorrelated d))) →
    ∃ v : Pair d → ℂ, ∃ x : Pair d ⊕ Pair d → ℂ,
      (star x ⬝ᵥ ((omega (a : ℂ) (t : ℂ) (b : ℂ) (c : ℂ) v).mulVec x)).re < 0

end WernerStage7
