import CovariantApexPartial19
import ApexMatch01c
import ApexMatch21c

open Filter Set
open scoped Topology

namespace WernerStage13

open WernerStage12 (cStar)

theorem apex_blocks_eventually : ∀ᶠ v in 𝓝[>] (0 : ℝ), ApexBlocks v :=
  apex_blocks_eventually_of_two_constant_blocks apex_psd_01c apex_psd_21c

theorem covariant_frontier_eventual_lower {a : ℝ} (ha : a < cStar) :
    ∀ᶠ d : ℕ in atTop, ∃ w, CovariantFeasible d w ∧ a < Real.sqrt (d : ℝ)*w :=
  eventual_covariant_lower_of_apex_nhds apex_blocks_eventually ha

theorem eventually_scaled_frontier_above_cStar {a : ℝ} (ha : a < cStar) :
    ∀ᶠ d : ℕ in atTop, a < Real.sqrt (d : ℝ)*|alphaInfCov d| := by
  filter_upwards [covariant_frontier_eventual_lower ha] with d hd
  obtain ⟨w,hw,hlt⟩ := hd
  rw [alphaInfCov_abs]
  exact hlt.trans_le (mul_le_mul_of_nonneg_left (le_wMaxCov_of_feasible hw) (Real.sqrt_nonneg _))

#print axioms apex_blocks_eventually
#print axioms covariant_frontier_eventual_lower
#print axioms eventually_scaled_frontier_above_cStar

end WernerStage13
