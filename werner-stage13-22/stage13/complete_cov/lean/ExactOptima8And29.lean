import CStar

open Set Polynomial

namespace WernerStage13

noncomputable def P8 : ℚ[X] :=
  C 2048*X^7+C 14016*X^6+C 4800*X^5+C 1872*X^4+C 768*X^3+C 1440*X^2-C 68*X-C 33

noncomputable def P29w : ℚ[X] :=
  C 97556*X^7-C 2179872*X^6+C 204972*X^5-C 94440*X^4+C 6396*X^3-C 17400*X^2-C 236*X+C 117

noncomputable def P29r : ℚ[X] :=
  C 130109262590999*X^7-C 12408609229234883*X^6-C 1450588717715781*X^5-
    C 565819193495815*X^4-C 51566640556235*X^3-C 101347461586329*X^2-C 8077814324167*X+C 507764322211

private noncomputable def f8 (w : ℝ) : ℝ :=
  -2048*w^7+14016*w^6-4800*w^5+1872*w^4-768*w^3+1440*w^2+68*w-33

private noncomputable def f29w (w : ℝ) : ℝ :=
  97556*w^7-2179872*w^6+204972*w^5-94440*w^4+6396*w^3-17400*w^2-236*w+117

private noncomputable def f29r (r : ℝ) : ℝ :=
  130109262590999*r^7-12408609229234883*r^6-1450588717715781*r^5-
    565819193495815*r^4-51566640556235*r^3-101347461586329*r^2-8077814324167*r+507764322211

private theorem pow_sub_bound {x y m : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hym : y ≤ m) (n : ℕ) :
    0 ≤ y^(n+1)-x^(n+1) ∧ y^(n+1)-x^(n+1) ≤ ((n : ℝ)+1)*m^n*(y-x) := by
  have hm := (hx.trans hxy).trans hym
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)
  · induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : y*(y^(n+1)-x^(n+1)) ≤ m*(((n : ℝ)+1)*m^n*(y-x)) :=
        mul_le_mul hym ih (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)) hm
      have h₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx (hxy.trans hym) (n+1)) (sub_nonneg.mpr hxy)
      calc
        y^(n+1+1)-x^(n+1+1) = y*(y^(n+1)-x^(n+1)) + (y-x)*x^(n+1) := by simp only [pow_succ]; ring
        _ ≤ m*(((n : ℝ)+1)*m^n*(y-x))+(y-x)*m^(n+1) := add_le_add h₁ h₂
        _ = _ := by push_cast; rw [pow_succ m]; ring

private theorem f8_monotone : StrictMonoOn f8 (Icc (0 : ℝ) (7/50)) := by
  intro x hx y hy hxy
  have h2 := (pow_sub_bound hx.1 hxy.le hy.2 1).1
  have h3 := (pow_sub_bound hx.1 hxy.le hy.2 2).2
  have h4 := (pow_sub_bound hx.1 hxy.le hy.2 3).1
  have h5 := (pow_sub_bound hx.1 hxy.le hy.2 4).2
  have h6 := (pow_sub_bound hx.1 hxy.le hy.2 5).1
  have h7 := (pow_sub_bound hx.1 hxy.le hy.2 6).2
  norm_num at h2 h3 h4 h5 h6 h7
  unfold f8
  linarith only [h2,h3,h4,h5,h6,h7,hxy]

private theorem f29w_antitone : StrictAntiOn f29w (Icc (0 : ℝ) (2/25)) := by
  intro x hx y hy hxy
  have h2 := (pow_sub_bound hx.1 hxy.le hy.2 1).1
  have h3 := (pow_sub_bound hx.1 hxy.le hy.2 2).2
  have h4 := (pow_sub_bound hx.1 hxy.le hy.2 3).1
  have h5 := (pow_sub_bound hx.1 hxy.le hy.2 4).2
  have h6 := (pow_sub_bound hx.1 hxy.le hy.2 5).1
  have h7 := (pow_sub_bound hx.1 hxy.le hy.2 6).2
  norm_num at h2 h3 h4 h5 h6 h7
  unfold f29w
  linarith only [h2,h3,h4,h5,h6,h7,hxy]

private theorem f29r_antitone : StrictAntiOn f29r (Icc (0 : ℝ) (1/20)) := by
  intro x hx y hy hxy
  have h2 := (pow_sub_bound hx.1 hxy.le hy.2 1).1
  have h3 := (pow_sub_bound hx.1 hxy.le hy.2 2).1
  have h4 := (pow_sub_bound hx.1 hxy.le hy.2 3).1
  have h5 := (pow_sub_bound hx.1 hxy.le hy.2 4).1
  have h6 := (pow_sub_bound hx.1 hxy.le hy.2 5).1
  have h7 := (pow_sub_bound hx.1 hxy.le hy.2 6).2
  norm_num at h2 h3 h4 h5 h6 h7
  unfold f29r
  linarith only [h2,h3,h4,h5,h6,h7,hxy]

private theorem isolated_root_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  obtain ⟨r,hr,hval⟩ := intermediate_value_Icc hab hf ⟨ha.le,hb.le⟩
  exact ⟨r,⟨hr,hval⟩,fun y hy => hm.injOn hy.1 hr (hy.2.trans hval.symm)⟩

private theorem isolated_root_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hm : StrictAntiOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  obtain ⟨r,hr,hval⟩ := intermediate_value_Icc' hab hf ⟨hb.le,ha.le⟩
  exact ⟨r,⟨hr,hval⟩,fun y hy => hm.injOn hy.1 hr (hy.2.trans hval.symm)⟩

private theorem f8_eq (w : ℝ) : aeval (-w) P8 = f8 w := by
  simp [P8, f8]
  <;> ring

private theorem f29w_eq (w : ℝ) : aeval w P29w = f29w w := by
  simp [P29w, f29w]

private theorem f29r_eq (r : ℝ) : aeval r P29r = f29r r := by
  simp [P29r, f29r]

theorem p8_isolated_root :
    ∃! a : ℝ, a ∈ Icc (-132595081928210397/10^18) (-132595081928210395/10^18) ∧ aeval a P8 = 0 := by
  let lo : ℝ := 132595081928210395/10^18
  let hi : ℝ := 132595081928210397/10^18
  have hm : StrictMonoOn f8 (Icc lo hi) := f8_monotone.mono (Icc_subset_Icc (by norm_num [lo]) (by norm_num [hi]))
  obtain ⟨w,hw,hu⟩ := isolated_root_of_strictMonoOn
    (by norm_num [lo,hi] : lo ≤ hi) (by unfold f8; fun_prop) hm
      (by norm_num [lo,f8]) (by norm_num [hi,f8])
  refine ⟨-w,⟨⟨by simpa only [hi, neg_div] using neg_le_neg hw.1.2,
    by simpa only [lo, neg_div] using neg_le_neg hw.1.1⟩, ?_⟩,?_⟩
  · rw [f8_eq,hw.2]
  · intro a ha
    have hmem : -a ∈ Icc lo hi := ⟨le_neg.mp (by simpa only [lo, neg_div] using ha.1.2),
      neg_le.mp (by simpa only [hi, neg_div] using ha.1.1)⟩
    have hroot := f8_eq (-a)
    rw [neg_neg,ha.2] at hroot
    linarith only [hu (-a) ⟨hmem,hroot.symm⟩]

theorem p29w_isolated_root :
    ∃! w : ℝ, w ∈ Icc (75425224408359681/10^18) (75425224408359683/10^18) ∧ aeval w P29w = 0 := by
  simp_rw [f29w_eq]
  apply isolated_root_of_strictAntiOn
  · norm_num
  · unfold f29w
    fun_prop
  · exact f29w_antitone.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  · norm_num [f29w]
  · norm_num [f29w]

theorem p29r_isolated_root :
    ∃! r : ℝ, r ∈ Icc (41049229489256834/10^18) (41049229489256837/10^18) ∧ aeval r P29r = 0 := by
  simp_rw [f29r_eq]
  apply isolated_root_of_strictAntiOn
  · norm_num
  · unfold f29r
    fun_prop
  · exact f29r_antitone.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  · norm_num [f29r]
  · norm_num [f29r]

#print axioms p8_isolated_root
#print axioms p29w_isolated_root
#print axioms p29r_isolated_root

end WernerStage13
