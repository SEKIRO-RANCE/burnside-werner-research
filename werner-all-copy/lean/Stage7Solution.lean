import Stage7NoGoScalars
import Stage7A1
import Stage7BellAssembly

open scoped BigOperators

namespace WernerStage7Master

open WernerStage7NoGo WernerStage7A1 WernerStage7Scalars WernerStage7

theorem a1_factorization (d : ℝ) (hd : d ≠ 0) (A B : Fin 2 → ℝ) :
    (∑ i, ∑ j, A i * B j * spectator d i j) =
      d^2 * (A 0 + A 1 / d) * (B 0 + B 1 / d) := spectator_factorization d hd A B

theorem subexponential_coherence {K g h a : ℝ} (loss : ℕ → ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hh : 0 ≤ h) (hKa : K ≤ a)
    (hga : g ^ 2 = a * h) (hsub : Subexponential loss)
    (hrep : ∀ n : ℕ, 1 ≤ n → K ^ n ≤ 2 * g ^ n + 2 * loss n * h ^ n) : K ≤ g :=
  coherence_amplification loss hK hg hh hKa hga hsub hrep

theorem qubit_singlet_partial_transpose (i j : Qubit) :
    singletInt (i.1,j.2) * singletInt (j.1,i.2) = delta i j - phiInt i * phiInt j := singlet_PT i j

theorem recurrence_reaches (f cap : ℝ) (hf : (1/2 : ℝ) < f) (hc : cap < 1) :
    ∃ n : ℕ, cap < (recurrence^[n]) f := recurrence_crosses f cap hf hc

theorem small_coefficient_obstruction (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 6)
    (ell beta : ℝ) (hl : 1/(d : ℝ) < ell) (hu : ell ≤ 1) (hb : boundary d ell < beta) :
    ∃ x : ℝ, normalizedMargin d ell beta x < 0 := two_coordinate_negative d hd hd' ell beta hl hu hb

theorem seven_coefficient_obstruction (ell beta : ℝ) (hl : 1/7 < ell) (hh : ell ≤ 1)
    (hb : boundary 7 ell < beta) : sevenOuter.eval ell beta < 0 ∨ sevenInner.eval ell beta < 0 :=
  seven_coefficient_negative ell beta hl hh hb

#print axioms a1_factorization
#print axioms subexponential_coherence
#print axioms qubit_singlet_partial_transpose
#print axioms recurrence_reaches
#print axioms small_coefficient_obstruction
#print axioms seven_coefficient_obstruction

end WernerStage7Master
