import ApexInteger01c
import ApexInteger11c
import ApexInteger21c
import CovariantApexPartial
import CovariantApexUpper
import CovariantCompactUpper

open Filter Polynomial WernerStage13 WernerStage12 Set
open scoped Topology ComplexOrder

namespace WernerStage13Audit

private theorem integer_frontier_eventual_lower {a : ℝ} (ha : a < cStar) :
    ∀ᶠ d : ℕ in atTop, ∃ w, CovariantFeasible d w ∧ a < Real.sqrt (d : ℝ)*w :=
  eventual_covariant_lower_of_apex_nhds
    (apex_blocks_eventually_of_three_constant_blocks WernerStage14.ApexInteger01c.apex_psd
      WernerStage14.ApexInteger11c.apex_psd WernerStage14.ApexInteger21c.apex_psd) ha

theorem covariant_frontier_tendsto_c_star_of_remaining_bounds
    (h01c : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      (constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) 0 1).PosSemidef)
    (h11c : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ((constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) 1 1).submatrix keep1 keep1).PosSemidef)
    (h21c : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      (constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) 2 1).PosSemidef)
    (hUpper : ∀ b > cStar, ∀ᶠ d : ℕ in atTop,
      ∀ w, CovariantFeasible d w → Real.sqrt (d : ℝ)*w ≤ b) :
    Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*|alphaInfCov d|) atTop (𝓝 cStar) ∧
    Irreducible cStarPolynomial ∧ aeval cStar cStarPolynomial = 0 :=
  ⟨covariant_frontier_tendsto_of_eventual_comparisons
    (fun _ ha => eventual_covariant_lower_of_apex_nhds
      (apex_blocks_eventually_of_three_constant_blocks h01c h11c h21c) ha) hUpper,
    cStar_polynomial_irreducible, cStar_aeval⟩

theorem covariant_frontier_tendsto_c_star_of_sharp_upper
    (hUpper : ∀ b > cStar, ∀ᶠ d : ℕ in atTop,
      ∀ w, CovariantFeasible d w → Real.sqrt (d : ℝ)*w ≤ b) :
    Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*|alphaInfCov d|) atTop (𝓝 cStar) ∧
    Irreducible cStarPolynomial ∧ aeval cStar cStarPolynomial = 0 :=
  ⟨covariant_frontier_tendsto_of_eventual_comparisons
    (fun _ ha => integer_frontier_eventual_lower ha) hUpper,
    cStar_polynomial_irreducible, cStar_aeval⟩

theorem covariant_frontier_tendsto_c_star :
    Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*|alphaInfCov d|) atTop (𝓝 cStar) :=
  covariant_frontier_tendsto_of_eventual_comparisons
    (fun _ ha => integer_frontier_eventual_lower ha)
    (fun _ hb => covariant_frontier_eventual_upper hb)

theorem covariant_frontier_tendsto_c_star_with_polynomial :
    Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*|alphaInfCov d|) atTop (𝓝 cStar) ∧
    Irreducible cStarPolynomial ∧ aeval cStar cStarPolynomial = 0 :=
  ⟨covariant_frontier_tendsto_c_star, cStar_polynomial_irreducible, cStar_aeval⟩

#print axioms covariant_frontier_tendsto_c_star_of_remaining_bounds
#print axioms covariant_frontier_tendsto_c_star_of_sharp_upper
#print axioms covariant_frontier_tendsto_c_star
#print axioms covariant_frontier_tendsto_c_star_with_polynomial

end WernerStage13Audit
