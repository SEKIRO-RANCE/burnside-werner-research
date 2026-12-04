import CovariantAllParameters
import stage13.complete_cov.lean.Solution

open Filter
open scoped Topology

namespace WernerStage13

open WernerStage12 (cStar)

theorem physical_covariant_frontier_tendsto_c_star :
    Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*|alphaInfPhysicalCov d|) atTop (𝓝 cStar) :=
  WernerStage13Audit.covariant_frontier_tendsto_c_star.congr'
    (eventually_alphaInfPhysicalCov_eq.mono fun d he =>
      congrArg (fun a : ℝ => Real.sqrt (d : ℝ)*|a|) he.symm)

#print axioms physical_covariant_frontier_tendsto_c_star

end WernerStage13
