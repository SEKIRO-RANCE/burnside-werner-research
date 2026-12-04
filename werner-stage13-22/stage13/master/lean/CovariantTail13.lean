import CovariantMarginalSquare13
import CovariantSeed29

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage13

theorem covariant_short_tail_constraint {d : ℕ} (hd : 3 ≤ d) {w : ℝ}
    (h : CovariantFeasible d w) : ((d : ℝ)-1)*w^2 ≤ (233/610)*(1-w) := by
  obtain ⟨t,z,Q,ht₀,ht₁,hz₀,hz₁,hw,_,hminus,htrans,hkernel⟩ := h
  have hd₂ : 2 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd₂
  let b : ℝ := (1-z)/(d-t)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hz₁) (by linarith)
  have hnorm : ((d : ℝ)-t)*b+z=1 := normalizedChoi_normalization hd₂ ht₁
  have hz : z^2 ≤ b := covariant_z_square_le hd t b z hnorm Q hminus htrans hkernel
  have hw1 : w^2 ≤ (1-t)*b := feasible_square_le hd₂ Q ht₁ hw hminus htrans hkernel
  have hw2 : w^2 ≤ t^2*b := by
    rw [hw, mul_pow]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg t)
  have hbound : w^2 ≤ (233/610)*b := by
    by_cases ht : t ≤ 377/610
    · refine hw2.trans (mul_le_mul_of_nonneg_right ?_ hb)
      exact (pow_le_pow_left₀ ht₀ ht 2).trans (by norm_num)
    · exact hw1.trans (mul_le_mul_of_nonneg_right (by linarith) hb)
  have hzw : w ≤ z := by rw [hw]; simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hz₀
  calc
    _ ≤ ((d : ℝ)-t)*w^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
    _ ≤ ((d : ℝ)-t)*((233/610)*b) := mul_le_mul_of_nonneg_left hbound (by linarith)
    _ = (233/610)*(1-z) := by linear_combination (233/610 : ℝ)*hnorm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

noncomputable def peakCap13 : ℝ := 913/22243 - 1/10^9

private theorem peakCap_interval : 0 < peakCap13 ∧ peakCap13 < 1 := by norm_num [peakCap13]

private theorem cutoff_polynomial (D r : ℝ) (hd : 166 ≤ D)
    (hc : 0 < (1+166*r)^2-(233/610)*(1-r)*(166+r))
    (hl : 0 ≤ 2*r*(1+166*r)-(233/610)*(1-r)) :
    0 < (1+D*r)^2-(233/610)*(1-r)*(D+r) := by
  have he : (1+D*r)^2-(233/610)*(1-r)*(D+r) =
      ((1+166*r)^2-(233/610)*(1-r)*(166+r)) +
      (2*r*(1+166*r)-(233/610)*(1-r))*(D-166) + r^2*(D-166)^2 := by ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc (mul_nonneg hl (sub_nonneg.mpr hd)))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem cutoff_scalar (D r : ℝ) (hd : 1 < D) (hr : 0 < r) (hr₁ : r < 1)
    (hp : 0 < (1+D*r)^2-(233/610)*(1-r)*(D+r)) :
    let B := (1+D*r)/(D+r)
    0 ≤ B ∧ B ≤ 1 ∧ (233/610)*(1-B) < (D-1)*B^2 := by
  let B := (1+D*r)/(D+r)
  have hD : 0 < D := zero_lt_one.trans hd
  have hs : 0 < D+r := add_pos hD hr
  have hB₀ : 0 ≤ B := div_nonneg (by positivity) hs.le
  have hB₁ : B ≤ 1 := (div_le_iff₀ hs).2 (by
    rw [one_mul]
    have h := mul_pos (sub_pos.mpr hd) (sub_pos.mpr hr₁)
    linarith only [show (D-1)*(1-r) = D+r-(1+D*r) by ring, h])
  have hgap : (233/610)*(1-B) < (D-1)*B^2 := by
    apply sub_pos.mp
    apply (mul_pos_iff_of_pos_right (pow_pos hs 2)).1
    have he : ((D-1)*B^2-(233/610)*(1-B))*(D+r)^2 =
        (D-1)*((1+D*r)^2-(233/610)*(1-r)*(D+r)) := by
      dsimp only [B]
      field_simp [hs.ne'] <;> ring
    rw [he]
    exact mul_pos (sub_pos.mpr hd) hp
  exact ⟨hB₀,hB₁,hgap⟩

theorem short_tail_penetration_le {d : ℕ} (hd : 166 ≤ d) : rMaxCov d ≤ peakCap13 := by
  set r := peakCap13
  have hdR : (166 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : 1 < (d : ℝ) := (by norm_num : (1 : ℝ) < 166).trans_le hdR
  have hs : 0 < (d : ℝ)+r := add_pos (zero_lt_one.trans hd₁) peakCap_interval.1
  let B : ℝ := (1+d*r)/(d+r)
  have hpoly := cutoff_polynomial (d : ℝ) r hdR (by norm_num [r,peakCap13]) (by norm_num [r,peakCap13])
  obtain ⟨hB₀,hB₁,hgap⟩ := cutoff_scalar (d : ℝ) r hd₁ peakCap_interval.1 peakCap_interval.2 hpoly
  change 0 ≤ B at hB₀
  change B ≤ 1 at hB₁
  change (233/610)*(1-B) < ((d : ℝ)-1)*B^2 at hgap
  have hupper : rMaxCov d ≤ penetrationOf d B := rMaxCov_le_of_w_bound (by omega) hB₁ (by
    intro w hw
    by_contra! hh
    have h₁ := covariant_short_tail_constraint (show 3 ≤ d by omega) hw
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hh.le 2) (sub_nonneg.mpr hd₁.le)
    have h₃ : (233/610 : ℝ)*(1-w) ≤ (233/610)*(1-B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    exact (not_lt_of_ge ((h₂.trans h₁).trans h₃)) hgap)
  have hden : (d : ℝ)-B ≠ 0 := (sub_pos.mpr (hB₁.trans_lt hd₁)).ne'
  have he : penetrationOf d B = r := by
    unfold penetrationOf
    apply (div_eq_iff hden).2
    dsimp only [B]
    field_simp [hs.ne'] <;> ring
  simpa only [he,r] using hupper

theorem rMaxCov_tail_lt29 {d : ℕ} (hd : 166 ≤ d) : rMaxCov d < rMaxCov 29 :=
  (short_tail_penetration_le hd).trans_lt
    ((by norm_num [peakCap13] : peakCap13 < (913/22243 : ℝ)).trans_le seed29_le_rMaxCov)

#print axioms covariant_short_tail_constraint
#print axioms short_tail_penetration_le
#print axioms rMaxCov_tail_lt29

end WernerStage13
