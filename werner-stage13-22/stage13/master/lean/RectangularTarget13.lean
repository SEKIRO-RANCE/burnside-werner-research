import RectangularApplication13

open Filter WernerStage8
open scoped Topology

namespace WernerStage13

open WernerStage9 (penetration alphaLift alphaLift_bounds alphaLift_limit werner_transfer_mainA)

noncomputable def rectangularAlpha8 : ℝ :=
  -2650793652748835833083280894 / 15956349206593775710229842007

noncomputable def rectangularPenetration8 : ℝ := penetration 8 rectangularAlpha8

theorem rectangular8_range : -1 ≤ rectangularAlpha8 ∧ rectangularAlpha8 < -(1 : ℝ)/7 := by
  norm_num [rectangularAlpha8]

theorem rectangular8_penetration :
    rectangularPenetration8 = 1750000005132303651478801715 / 41666666666667123282918485054 ∧
    41049229489256837 / (10 : ℝ)^18 < rectangularPenetration8 ∧ rectangularPenetration8 ≤ 1 := by
  norm_num [rectangularPenetration8, rectangularAlpha8, penetration]

theorem rectangular8_lift29_scalars :
    alphaLift 29 rectangularPenetration8 = -4400793657881139484562082609 / 57623015873260898993148327061 ∧
    alphaLift 29 rectangularPenetration8 < -75425224408359683 / (10 : ℝ)^18 ∧
    penetration 29 (alphaLift 29 rectangularPenetration8) = rectangularPenetration8 := by
  rw [rectangular8_penetration.1]
  norm_num [alphaLift, penetration]

theorem rectangular8_lift_all {d : ℕ} (hd : 8 ≤ d) (h : MainA 8 rectangularAlpha8) :
    IsState (rhoW d (alphaLift d rectangularPenetration8)) ∧
    IsNPT (rhoW d (alphaLift d rectangularPenetration8)) ∧
    MainB d (alphaLift d rectangularPenetration8) := by
  have hd₂ : 2 ≤ d := (by decide : 2 ≤ 8).trans hd
  have hp : 0 < rectangularPenetration8 := (by norm_num : (0 : ℝ) < 41049229489256837/10^18).trans
    rectangular8_penetration.2.1
  have ha := werner_transfer_mainA (by decide : 2 ≤ 8) hd rectangular8_range.1 hp h
  obtain ⟨hl, hu⟩ := alphaLift_bounds hd₂ hp rectangular8_penetration.2.2
  obtain ⟨_, hR, hN, _, _⟩ := werner_state_valid_and_npt d hd₂ _ hl hu
  exact ⟨hR, hN, mainA_implies_mainB (normalization_pos hd₂ hl) hR.1 ha⟩

theorem rectangular8_lift_limit :
    Tendsto (fun d : ℕ => alphaLift d rectangularPenetration8) atTop (𝓝 (-rectangularPenetration8)) :=
  alphaLift_limit ((by norm_num : (0 : ℝ) < 41049229489256837/10^18).trans rectangular8_penetration.2.1)

#print axioms rectangular8_range
#print axioms rectangular8_penetration
#print axioms rectangular8_lift29_scalars
#print axioms rectangular8_lift_all
#print axioms rectangular8_lift_limit

end WernerStage13
