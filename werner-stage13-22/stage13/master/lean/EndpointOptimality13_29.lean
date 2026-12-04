import EndpointPrimalAttain13_29
import EndpointDualAttain13_29

open Polynomial Set
open scoped Topology

namespace WernerStage13

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem commonRoot : ∃ w : ℝ, (endpointDualLower29 : ℝ) ≤ w ∧
    w ≤ endpointDualUpper29 ∧
    endpointIntEval w endpointPrimalTail29 = (endpointPrimalLead29 : ℝ)*w^7 := by
  let f : ℝ → ℝ := fun w => endpointIntEval w endpointPrimalTail29-(endpointPrimalLead29 : ℝ)*w^7
  have hc : Continuous f := by unfold f endpointIntEval endpointEval; fun_prop
  have hL : f endpointDualLower29 ≤ 0 := by
    norm_num [f,endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead29,
      endpointPrimalTail29,endpointDualLower29,Fin.sum_univ_succ]
  have hU : 0 ≤ f endpointDualUpper29 := by
    norm_num [f,endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead29,
      endpointPrimalTail29,endpointDualUpper29,Fin.sum_univ_succ]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc
    (by norm_num [endpointDualLower29,endpointDualUpper29] :
      (endpointDualLower29 : ℝ) ≤ endpointDualUpper29) hc.continuousOn ⟨hL,hU⟩
  exact ⟨w,hw.1,hw.2,sub_eq_zero.mp he⟩

theorem covariant_wMaxCov29_exact :
    wMaxCov 29 ∈ Icc (75425224408359681/10^18) (75425224408359683/10^18) ∧
      aeval (wMaxCov 29) P29w = 0 := by
  obtain ⟨w,hL,hU,hw⟩ := commonRoot
  let q := endpointRationalTail endpointPrimalLead29 endpointPrimalTail29
  have hq : endpointEval w q = w^7 := endpointRationalTail_eval (by decide +kernel) _ hw
  have hp := endpointPrimal_at_root29
    ((by norm_num [endpointPrimalLower29,endpointDualLower29] :
      (endpointPrimalLower29 : ℝ) ≤ endpointDualLower29).trans hL)
    (hU.trans (by norm_num [endpointPrimalUpper29,endpointDualUpper29])) hw
  have hs := endpoint_square_dual_checked (d := 29)
    (by decide +kernel) hL hU q endpointPrimalRatio29 endpointDualMu29 endpointDualNu29 hq
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by funext i; fin_cases i <;> decide +kernel) (by funext i; fin_cases i <;> decide +kernel)
  have ha := endpointDual_at_root29 hL hU hw
  have hW : wMaxCov 29 = w := wMaxCov_eq_of_endpoint_blocks hp
    (by simpa only [Rat.cast_ofNat,Nat.cast_ofNat] using hs.2.1) hs.1.le
    (by simpa only [Rat.cast_ofNat,Nat.cast_ofNat] using hs.2.2) ha
  rw [hW]
  refine ⟨⟨(by norm_num [endpointDualLower29] : (75425224408359681/10^18 : ℝ) ≤ endpointDualLower29).trans hL,
    hU.trans (by norm_num [endpointDualUpper29])⟩,?_⟩
  simp [P29w]
  norm_num [endpointIntEval,endpointEval,endpointIntCast,endpointPrimalLead29,
    endpointPrimalTail29,Fin.sum_univ_succ] at hw
  linear_combination -hw

#print axioms covariant_wMaxCov29_exact

end WernerStage13
