import Challenge
import Stage7Scalars
import Mathlib.Basic.Complex.BigOperators

open Matrix
open scoped ComplexOrder BigOperators

namespace WernerStage7

abbrev LocalFilter (k : ℕ) := Matrix (Fin 2) (Index 8 k) ℂ

def population (T : Square Qubit) (i j : Fin 2) : ℝ := (T (i,j) (i,j)).re

def branchCoherence (T : Square Qubit) : Prop :=
  ‖T (0,0) (1,1)‖ ^ 4 ≤ population T 0 0 * population T 1 1 *
    (population T 0 1 * population T 1 0)

/-- Lemma 6 with arbitrary finite product Kraus sums, given the branch form of Lemma 5. -/
theorem mainA_of_branch_coherence
    (hρ : ∀ k, 1 ≤ k → (rhoCopies k).PosSemidef)
    (hcoh : ∀ k, 1 ≤ k → ∀ A B : LocalFilter k, branchCoherence (krausBranch A B)) :
    MainA := by
  intro k hk m A B _
  let T (i : Fin m) := krausBranch (A i) (B i)
  let z (i : Fin m) := T i (0,0) (1,1)
  have hPSD (i : Fin m) : (T i).PosSemidef := (hρ k hk).mul_mul_conjTranspose_same _
  have hpop (a b : Fin 2) (i : Fin m) : 0 ≤ population (T i) a b :=
    (Complex.nonneg_iff.mp (hPSD i).diag_nonneg).1
  have hrev (i : Fin m) : (T i (1,1) (0,0)).re = (z i).re := by
    have hh := congrArg (fun M : Square Qubit => (M (0,0) (1,1)).re) (hPSD i).isHermitian.eq
    simpa [Matrix.conjTranspose_apply, z] using hh
  have hbell : bellNumerator (separableOutput A B) =
      ((∑ i, (population (T i) 0 0 + population (T i) 1 1)) + 2 * ∑ i, (z i).re) / 2 := by
    unfold bellNumerator separableOutput
    simp only [Matrix.sum_apply, Complex.add_re, Complex.re_sum]
    change ((∑ i, population (T i) 0 0) + (∑ i, (z i).re) +
      (∑ i, (T i (1,1) (0,0)).re) + (∑ i, population (T i) 1 1)) / 2 = _
    simp only [hrev, Finset.sum_add_distrib]
    ring
  have htrace : (separableOutput A B).trace.re =
      (∑ i, (population (T i) 0 0 + population (T i) 1 1)) +
      ∑ i, (population (T i) 0 1 + population (T i) 1 0) := by
    unfold separableOutput Matrix.trace
    simp only [Matrix.diag_apply, Matrix.sum_apply, Complex.add_re, Complex.re_sum,
      Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    change (∑ i, population (T i) 0 0) + (∑ i, population (T i) 1 0) +
      ((∑ i, population (T i) 0 1) + (∑ i, population (T i) 1 1)) = _
    ring
  rw [hbell, htrace, bellBound]
  exact WernerStage7Scalars.aggregate_bell_bound _ _ _ _ z (hpop 0 0) (hpop 1 1)
    (hpop 0 1) (hpop 1 0) (fun i => hcoh k hk (A i) (B i))

def singletInt (x : Qubit) : ℤ :=
  if x = (0,1) then 1 else if x = (1,0) then -1 else 0

def phiInt (x : Qubit) : ℤ := if x.1 = x.2 then 1 else 0

/-- Twice the partial transpose of the singlet projection is identity minus twice the Bell projection. -/
theorem singlet_PT (i j : Qubit) :
    singletInt (i.1,j.2) * singletInt (j.1,i.2) = delta i j - phiInt i * phiInt j := by
  revert i j
  decide

end WernerStage7
