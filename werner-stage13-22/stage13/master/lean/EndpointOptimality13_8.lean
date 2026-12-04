import EndpointPrimalAttain13_8
import EndpointDualAttain13_8

open Polynomial Set
open scoped Topology

namespace WernerStage13

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem commonRoot : ∃ w : ℝ, (endpointDualLower8 : ℝ) ≤ w ∧
    w ≤ endpointDualUpper8 ∧
    endpointIntEval w endpointPrimalTail8 = (endpointPrimalLead8 : ℝ)*w^7 := by
  let f : ℝ → ℝ := fun w => endpointIntEval w endpointPrimalTail8-(endpointPrimalLead8 : ℝ)*w^7
  have hc : Continuous f := by unfold f endpointIntEval endpointEval; fun_prop
  have hL : f endpointDualLower8 ≤ 0 := by
    norm_num [f,endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead8,
      endpointPrimalTail8,endpointDualLower8,Fin.sum_univ_succ]
  have hU : 0 ≤ f endpointDualUpper8 := by
    norm_num [f,endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead8,
      endpointPrimalTail8,endpointDualUpper8,Fin.sum_univ_succ]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc
    (by norm_num [endpointDualLower8,endpointDualUpper8] :
      (endpointDualLower8 : ℝ) ≤ endpointDualUpper8) hc.continuousOn ⟨hL,hU⟩
  exact ⟨w,hw.1,hw.2,sub_eq_zero.mp he⟩

theorem covariant_wMaxCov8_exact :
    wMaxCov 8 ∈ Icc (132595081928210395/10^18) (132595081928210397/10^18) ∧
      aeval (-wMaxCov 8) P8 = 0 := by
  obtain ⟨w,hL,hU,hw⟩ := commonRoot
  let q := endpointRationalTail endpointPrimalLead8 endpointPrimalTail8
  have hq : endpointEval w q = w^7 := endpointRationalTail_eval (by decide +kernel) _ hw
  have hp := endpointPrimal_at_root8
    ((by norm_num [endpointPrimalLower8,endpointDualLower8] :
      (endpointPrimalLower8 : ℝ) ≤ endpointDualLower8).trans hL)
    (hU.trans (by norm_num [endpointPrimalUpper8,endpointDualUpper8])) hw
  have hs := endpoint_square_dual_checked (d := 8)
    (by decide +kernel) hL hU q endpointPrimalRatio8 endpointDualMu8 endpointDualNu8 hq
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by funext i; fin_cases i <;> decide +kernel) (by funext i; fin_cases i <;> decide +kernel)
  have ha := endpointDual_at_root8 hL hU hw
  have hW : wMaxCov 8 = w := wMaxCov_eq_of_endpoint_blocks hp
    (by simpa only [Rat.cast_ofNat,Nat.cast_ofNat] using hs.2.1) hs.1.le
    (by simpa only [Rat.cast_ofNat,Nat.cast_ofNat] using hs.2.2) ha
  rw [hW]
  refine ⟨⟨(by norm_num [endpointDualLower8] : (132595081928210395/10^18 : ℝ) ≤ endpointDualLower8).trans hL,
    hU.trans (by norm_num [endpointDualUpper8])⟩,?_⟩
  simp [P8]
  norm_num [endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead8,
    endpointPrimalTail8,Fin.sum_univ_succ] at hw
  linear_combination hw

#print axioms covariant_wMaxCov8_exact

end WernerStage13
