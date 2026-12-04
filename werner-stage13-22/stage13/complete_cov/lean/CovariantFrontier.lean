import Stage10CovariantUpper

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage13

open WernerStage7 (Four Square Pair familyChoi choiL choiM delta transposeInput)

noncomputable def normalizedChoi (d : ℕ) (t z : ℝ) : Square (Four d) :=
  familyChoi d (1 : ℂ) t (((1-z)/(d-t) : ℝ) : ℂ) z

/-- The three positive cones and the source-kernel condition of the normalized positive branch. -/
def CovariantFeasible (d : ℕ) (w : ℝ) : Prop :=
  ∃ t z : ℝ, ∃ Q : Square (Four d),
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ w = t*z ∧
    (normalizedChoi d t z + Q).PosSemidef ∧
    (normalizedChoi d t z - Q).PosSemidef ∧
    (transposeInput Q).PosSemidef ∧
    ∀ p : Four d, ∀ out : Pair d,
      ∑ i : Fin d, (normalizedChoi d t z - Q) p ((i,i),out) = 0

noncomputable def wMaxCov (d : ℕ) : ℝ := sSup {w : ℝ | CovariantFeasible d w}

noncomputable def alphaInfCov (d : ℕ) : ℝ := -wMaxCov d

noncomputable def penetrationOf (d : ℕ) (w : ℝ) : ℝ := (d*w-1)/(d-w)

noncomputable def rMaxCov (d : ℕ) : ℝ := penetrationOf d (wMaxCov d)

theorem normalizedChoi_normalization {d : ℕ} (hd : 2 ≤ d) {t z : ℝ} (ht : t ≤ 1) :
    ((d : ℝ)-t)*((1-z)/(d-t))+z = 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (d : ℝ)-t ≠ 0 := by linarith
  field_simp [h]
  ring

theorem covariantFeasible_bounds {d : ℕ} {w : ℝ} (h : CovariantFeasible d w) :
    0 ≤ w ∧ w ≤ 1 := by
  obtain ⟨t,z,Q,ht₀,ht₁,hz₀,hz₁,hw,-⟩ := h
  rw [hw]
  exact ⟨mul_nonneg ht₀ hz₀, (mul_le_mul_of_nonneg_right ht₁ hz₀).trans (by simpa using hz₁)⟩

theorem covariantFeasible_zero (d : ℕ) : CovariantFeasible d 0 := by
  let J := normalizedChoi d 0 0
  have hJ : J = ((d : ℝ)⁻¹) • (1 : Square (Four d)) := by
    ext ⟨⟨a,b⟩,c,e⟩ ⟨⟨f,g⟩,h,i⟩
    by_cases ha : a = f <;> by_cases hb : b = g <;>
      by_cases hc : c = h <;> by_cases he : e = i <;>
      simp [J, normalizedChoi, familyChoi, choiL, choiM, delta,
        Prod.ext_iff, ha, hb, hc, he, Complex.ofReal_inv, one_div]
  have hJT : transposeInput J = J := by
    rw [hJ]
    ext p q
    simp [transposeInput, Matrix.one_apply, Prod.ext_iff, eq_comm]
  have hp : J.PosSemidef := hJ ▸ Matrix.PosSemidef.one.smul (by positivity)
  refine ⟨0,0,J,le_rfl,zero_le_one,le_rfl,zero_le_one,by simp, hp.add hp, ?_, ?_, ?_⟩
  · change (J-J).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  · simpa only [hJT] using hp
  · intro p out
    change (∑ i : Fin d, (J-J) p ((i,i),out)) = 0
    simp

private theorem feasible_bdd (d : ℕ) : BddAbove {w : ℝ | CovariantFeasible d w} :=
  ⟨1, fun _ h => (covariantFeasible_bounds h).2⟩

theorem le_wMaxCov_of_feasible {d : ℕ} {w : ℝ} (h : CovariantFeasible d w) :
    w ≤ wMaxCov d := le_csSup (feasible_bdd d) h

theorem wMaxCov_le_of_bound {d : ℕ} {b : ℝ} (h : ∀ w, CovariantFeasible d w → w ≤ b) :
    wMaxCov d ≤ b :=
  csSup_le ⟨0, covariantFeasible_zero d⟩ h

theorem wMaxCov_bounds (d : ℕ) : 0 ≤ wMaxCov d ∧ wMaxCov d ≤ 1 :=
  ⟨le_wMaxCov_of_feasible (covariantFeasible_zero d),
    wMaxCov_le_of_bound (fun _ h => (covariantFeasible_bounds h).2)⟩

theorem alphaInfCov_abs (d : ℕ) : |alphaInfCov d| = wMaxCov d := by
  rw [alphaInfCov, abs_neg, abs_of_nonneg (wMaxCov_bounds d).1]

theorem penetrationOf_mono {d : ℕ} (hd : 2 ≤ d) {w W : ℝ}
    (h : w ≤ W) (hW : W ≤ 1) : penetrationOf d w ≤ penetrationOf d W := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ)-w := by linarith
  have hP : 0 < (d : ℝ)-W := by linarith
  apply (div_le_div_iff₀ hp hP).2
  have hh := mul_nonneg (show 0 ≤ (d : ℝ)^2-1 by nlinarith) (sub_nonneg.mpr h)
  linear_combination hh

theorem le_rMaxCov_of_feasible {d : ℕ} (hd : 2 ≤ d) {w : ℝ} (h : CovariantFeasible d w) :
    penetrationOf d w ≤ rMaxCov d :=
  penetrationOf_mono hd (le_wMaxCov_of_feasible h) (wMaxCov_bounds d).2

theorem rMaxCov_le_of_w_bound {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : b ≤ 1)
    (h : ∀ w, CovariantFeasible d w → w ≤ b) : rMaxCov d ≤ penetrationOf d b :=
  penetrationOf_mono hd (wMaxCov_le_of_bound h) hb

theorem feasible_square_le {d : ℕ} (hd : 2 ≤ d) {w t z : ℝ} (Q : Square (Four d))
    (ht : t ≤ 1) (hw : w = t*z)
    (hm : (normalizedChoi d t z - Q).PosSemidef) (hs : (transposeInput Q).PosSemidef)
    (hk : ∀ p : Four d, ∀ out : Pair d,
      ∑ i : Fin d, (normalizedChoi d t z-Q) p ((i,i),out) = 0) :
    w^2 ≤ (1-t)*((1-z)/(d-t)) := by
  rw [hw]
  exact WernerStage10.covariant_square_le hd t _ z (normalizedChoi_normalization hd ht) Q hm hs hk

#print axioms alphaInfCov_abs
#print axioms le_rMaxCov_of_feasible
#print axioms rMaxCov_le_of_w_bound
#print axioms feasible_square_le

end WernerStage13
