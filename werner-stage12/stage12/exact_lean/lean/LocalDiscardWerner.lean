import LocalDiscardTransfer
import stage8.all_d8.lean.WernerState

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage12

open WernerStage8 (Square Pair IsState IsNPT rhoW MainA MainB swapMatrix)
open WernerStage9 (elementaryTwirl)

private theorem swap_expectation_ge {d : ℕ} {ρ : Square (Pair d)} (hρ : IsState ρ) :
    -1 ≤ (swapMatrix d * ρ).trace.re := by
  let D := (1 : Square (Pair d)) + swapMatrix d
  have hD : Dᴴ = D := by simp [D, (WernerStage9.swapMatrix_hermitian d).eq]
  have hDD : D * D = (2 : ℂ) • D := by
    rw [two_smul]
    dsimp only [D]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, one_mul, one_mul, mul_one,
      WernerStage9.swapMatrix_sq]
    abel
  have h := (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same D).trace_nonneg).1
  rw [hD, trace_mul_cycle, hDD, Matrix.smul_mul, trace_smul, smul_eq_mul] at h
  dsimp only [D] at h
  rw [Matrix.add_mul, one_mul, trace_add, hρ.2] at h
  simp [Complex.mul_re] at h
  linarith

/-- A negative retained swap expectation yields an NPT Werner state by finite local operations. -/
theorem npt_werner_of_negative_retainedSwap {d m : ℕ} (hd : 2 ≤ d)
    {τ : Square ((Fin d × Fin m) × (Fin d × Fin m))} (hτ : IsState τ) (hA : MainAState τ)
    (hneg : (retainedSwap d m * τ).trace.re < 0) :
    ∃ α : ℝ, -1 ≤ α ∧ α < -(1 : ℝ)/d ∧
      elementaryTwirl (localMarginal τ) = rhoW d α ∧ IsState (rhoW d α) ∧
      IsNPT (rhoW d α) ∧ MainA d α ∧ MainB d α := by
  let σ := localMarginal τ
  let s := (swapMatrix d * σ).trace.re
  let α : ℝ := ((d : ℝ) * s - 1) / (d - s)
  have hs : s < 0 := by simpa only [retainedSwap_trace] using hneg
  have hσ := localMarginal_state hτ
  have hge : -1 ≤ s := swap_expectation_ge hσ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by positivity
  have hD : 0 < (d : ℝ) - s := by linarith
  have hr : elementaryTwirl σ = rhoW d α := WernerStage9.elementaryTwirl_eq_rhoW hd hσ
  have ha₀ : -1 ≤ α := by
    apply (le_div_iff₀ hD).mpr
    have h := mul_nonneg (show (0 : ℝ) ≤ d - 1 by linarith) (show 0 ≤ s + 1 by linarith)
    nlinarith only [h]
  have ha₁ : α < -(1 : ℝ)/d := by
    apply (div_lt_iff₀ hD).mpr
    apply (mul_lt_mul_iff_left₀ hd₀).mp
    have he : -(1 : ℝ)/d * (d-s) * d = -(d-s) := by field_simp [hd₀.ne']
    rw [he]
    nlinarith only [mul_neg_of_pos_of_neg (show (0 : ℝ) < d^2 - 1 by nlinarith) hs]
  have ⟨_, hstate, hnpt, _, _⟩ := WernerStage8.werner_state_valid_and_npt d hd α ha₀ ha₁
  have hR := (localMarginal_reach τ).trans (WernerStage9.elementaryTwirl_reach hd σ)
  rw [hr] at hR
  have hMainA := (mainAState_werner_iff d α).mp (mainAState_of_reach hR hA)
  exact ⟨α, ha₀,ha₁,hr,hstate,hnpt,hMainA,
    WernerStage8.mainA_implies_mainB (WernerStage8.normalization_pos hd ha₀) hstate.1 hMainA⟩

#print axioms npt_werner_of_negative_retainedSwap

end WernerStage12
