import EndpointOptimality13_8
import EndpointOptimality13_29
import EndpointIrreducible8
import PenetrationPolynomial13
import CovariantAllParameters

open Polynomial Set

namespace WernerStage13

theorem covariant_endpoint8_exact :
    (alphaInfCov 8 ∈ Icc (-132595081928210397/10^18) (-132595081928210395/10^18) ∧
      aeval (alphaInfCov 8) P8 = 0) ∧
    (∀ a, a ∈ Icc (-132595081928210397/10^18) (-132595081928210395/10^18) →
      aeval a P8 = 0 → a = alphaInfCov 8) ∧ Irreducible P8 := by
  have h := covariant_wMaxCov8_exact
  have ha : alphaInfCov 8 ∈ Icc (-132595081928210397/10^18) (-132595081928210395/10^18) ∧
      aeval (alphaInfCov 8) P8 = 0 := by
    refine ⟨⟨?_,?_⟩,h.2⟩
    · simpa only [alphaInfCov,neg_div] using neg_le_neg h.1.2
    · simpa only [alphaInfCov,neg_div] using neg_le_neg h.1.1
  exact ⟨ha,fun a hI hP => p8_isolated_root.unique ⟨hI,hP⟩ ha,p8_irreducible⟩

theorem covariant_endpoint29_exact :
    (alphaInfCov 29 ∈ Icc (-75425224408359683/10^18) (-75425224408359681/10^18) ∧
      aeval (-alphaInfCov 29) P29w = 0) ∧
    (rMaxCov 29 ∈ Icc (41049229489256834/10^18) (41049229489256837/10^18) ∧
      aeval (rMaxCov 29) P29r = 0) ∧
    (∀ r, r ∈ Icc (41049229489256834/10^18) (41049229489256837/10^18) →
      aeval r P29r = 0 → r = rMaxCov 29) ∧ Irreducible P29w ∧ Irreducible P29r := by
  have h := covariant_wMaxCov29_exact
  have ha : alphaInfCov 29 ∈ Icc (-75425224408359683/10^18) (-75425224408359681/10^18) ∧
      aeval (-alphaInfCov 29) P29w = 0 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [alphaInfCov,neg_div] using neg_le_neg h.1.2
    · simpa only [alphaInfCov,neg_div] using neg_le_neg h.1.1
    · simpa [alphaInfCov] using h.2
  have hr := p29_root_penetration h.1 h.2
  exact ⟨ha,hr,fun r hI hP => p29r_isolated_root.unique ⟨hI,hP⟩ hr,
    p29w_irreducible,p29r_irreducible⟩

theorem physical_endpoint8_eq : alphaInfPhysicalCov 8 = alphaInfCov 8 :=
  alphaInfPhysicalCov_eq_of_normalized_bound (by decide)
    ((by norm_num : 1/((8 : ℝ)^2-1) ≤ 132595081928210395/10^18).trans
      covariant_wMaxCov8_exact.1.1)

theorem physical_endpoint29_eq : alphaInfPhysicalCov 29 = alphaInfCov 29 :=
  alphaInfPhysicalCov_eq_of_normalized_bound (by decide)
    ((by norm_num : 1/((29 : ℝ)^2-1) ≤ 75425224408359681/10^18).trans
      covariant_wMaxCov29_exact.1.1)

#print axioms covariant_endpoint8_exact
#print axioms covariant_endpoint29_exact
#print axioms physical_endpoint8_eq
#print axioms physical_endpoint29_eq

end WernerStage13
