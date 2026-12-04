import EndpointIrreducible29w
import CovariantFrontier
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial Set IntermediateField

namespace WernerStage13

private theorem p29r_degree : P29r.natDegree = 7 := by
  unfold P29r
  compute_degree!

private theorem p29w_degree : P29w.natDegree = 7 := by
  unfold P29w
  compute_degree!

/-- The penetration coordinate of the isolated 29-dimensional magnitude root. -/
theorem p29_root_penetration {w : ℝ}
    (hw : w ∈ Icc (75425224408359681/10^18) (75425224408359683/10^18))
    (hroot : aeval w P29w = 0) :
    penetrationOf 29 w ∈ Icc (41049229489256834/10^18) (41049229489256837/10^18) ∧
      aeval (penetrationOf 29 w) P29r = 0 := by
  have hu : w ≤ 1 := hw.2.trans (by norm_num)
  refine ⟨⟨(by norm_num [penetrationOf] : (41049229489256834/10^18 : ℝ) ≤
    penetrationOf 29 (75425224408359681/10^18)).trans (penetrationOf_mono (by decide) hw.1 hu),
    (penetrationOf_mono (by decide) hw.2 (by norm_num)).trans (by norm_num [penetrationOf])⟩,?_⟩
  have hn : (29 : ℝ)-w ≠ 0 := (by linarith : 0 < (29 : ℝ)-w).ne'
  have he : ((29 : ℝ)-w)^7 * aeval (penetrationOf 29 w) P29r =
      98363448852480000000 * aeval w P29w := by
    simp [P29r,P29w,penetrationOf]
    field_simp [hn]
    ring
  rw [hroot,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 7 hn)

theorem p29r_irreducible : Irreducible P29r := by
  obtain ⟨w,⟨hw,hroot⟩,_⟩ := p29w_isolated_root
  let r := penetrationOf 29 w
  obtain ⟨hr,hrroot⟩ := p29_root_penetration hw hroot
  change r ∈ Icc (41049229489256834/10^18) (41049229489256837/10^18) at hr
  change aeval r P29r = 0 at hrroot
  have hpr : P29r ≠ 0 := by
    intro h
    have hd := p29r_degree
    rw [h,natDegree_zero] at hd
    omega
  have hiw : IsIntegral ℚ w := IsAlgebraic.isIntegral ⟨P29w,p29w_irreducible.ne_zero,hroot⟩
  have hir : IsIntegral ℚ r := IsAlgebraic.isIntegral ⟨P29r,hpr,hrroot⟩
  have hw₀ : w ≤ 1 := hw.2.trans (by norm_num)
  have hwn : (29 : ℝ)-w ≠ 0 := (by linarith : 0 < (29 : ℝ)-w).ne'
  have hrn : (29 : ℝ)+r ≠ 0 := (by linarith [hr.1] : 0 < (29 : ℝ)+r).ne'
  have hinv : (1+29*r)/(29+r) = w := by
    apply (div_eq_iff hrn).2
    dsimp [r,penetrationOf]
    norm_num
    field_simp [hwn]
    ring
  have hf : ℚ⟮w⟯ = ℚ⟮r⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff, ← hinv]
      exact div_mem (add_mem (one_mem _) (mul_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ r)))
        (add_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ r))
    · rw [adjoin_simple_le_iff]
      exact div_mem (sub_mem (mul_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ w)) (one_mem _))
        (sub_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ w))
  have hd : (minpoly ℚ r).natDegree = 7 := by
    rw [← adjoin.finrank hir, ← hf, adjoin.finrank hiw,
      ← minpoly.eq_of_irreducible p29w_irreducible hroot,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr p29w_irreducible.ne_zero)), p29w_degree]
  exact (associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ r hrroot) hpr
    (le_of_eq (p29r_degree.trans hd.symm))).irreducible (minpoly.irreducible hir)

#print axioms p29_root_penetration
#print axioms p29r_irreducible

end WernerStage13
