module

public import D5TransferImports20
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace WernerStage8
end WernerStage8

namespace WernerStage4
end WernerStage4

open Matrix
open scoped BigOperators ComplexOrder Finset

namespace WernerStage22

open WernerStage8 (AllCopiesIntervalMonotonicity Index MainB Square qWord)
open WernerStage4 (Word activeKernel form pairVector splitWords tensorForm unitEntry unzip vector wordPair)

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage8.Square WernerStage8.Pair WernerStage8.Index
  WernerStage4.Word WernerStage4.Local WernerStage4.Index WernerStage4.Op

set_option backward.isDefEq.respectTransparency false

private theorem tensorForm_identity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix (ι × κ) (ι × κ) ℂ) (A : ι × ι → ι × ι → ℂ) :
    tensorForm X A (fun p q => if q = p then 1 else 0) =
      ∑ p : κ × κ, form (pairVector (X.submatrix (fun i => (i, p.1)) (fun j => (j, p.2)))) A := by
  classical
  unfold tensorForm form pairVector
  simp only [Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem identity_tail {d n : ℕ} (p q : Index d n × Index d n) :
    ∏ i, unitEntry (wordPair p i) (wordPair q i) = if q = p then 1 else 0 := by
  by_cases h : q = p
  · subst q
    simp [unitEntry]
  · obtain ⟨i, hi⟩ : ∃ i, wordPair p i ≠ wordPair q i := by
      by_contra! hall
      exact h (Prod.ext (funext fun i => (congrArg Prod.fst (hall i)).symm)
        (funext fun i => (congrArg Prod.snd (hall i)).symm))
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private noncomputable def mixedKernel {d k : ℕ} (α₀ : ℝ) (s : Finset (Fin k)) (p q : Word d k) : ℂ :=
  (∏ i ∈ s, activeKernel α₀ (p i) (q i)) * ∏ i ∈ sᶜ, unitEntry (p i) (q i)

private theorem mixedKernel_nonneg {d k : ℕ} (α₀ : ℝ) (h : MainB d α₀)
    (X : Square (Index d k)) (hX : X.rank ≤ 2) (s : Finset (Fin k)) :
    0 ≤ (form (vector X) (mixedKernel α₀ s)).re := by
  classical
  let eS : Fin s.card ≃ s := Fintype.equivOfCardEq (by simp)
  let eC : Fin sᶜ.card ≃ {i : Fin k // i ∉ s} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Fintype.card_coe sᶜ]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i => Finset.mem_compl))
  let sites := (Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ s))
  have he (p q : Word d k) :
      (∏ i, Sum.elim (fun _ => activeKernel α₀) (fun _ => unitEntry)
        (sites.symm i) (p i) (q i)) = mixedKernel α₀ s p q := by
    have hi (i : Fin k) : Sum.elim (fun _ => activeKernel α₀)
        (fun _ => unitEntry) (sites.symm i) (p i) (q i) =
        if i ∈ s then activeKernel α₀ (p i) (q i) else unitEntry (p i) (q i) := by
      by_cases hm : i ∈ s
      · simp [sites, Equiv.sumCompl_symm_apply_of_pos hm, hm]
      · simp [sites, Equiv.sumCompl_symm_apply_of_neg hm, hm]
    simp only [hi, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, mixedKernel]
    simp [Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  change 0 ≤ (form (vector X) (fun p q => mixedKernel α₀ s p q)).re
  simp_rw [← he]
  rw [WernerStage4.tensorForm_split, show (fun p q : Index d sᶜ.card × Index d sᶜ.card =>
    ∏ i, unitEntry (wordPair p i) (wordPair q i)) = (fun p q => if q = p then 1 else 0) from
    funext fun p => funext fun q => identity_tail p q, tensorForm_identity, Complex.re_sum]
  apply Finset.sum_nonneg
  intro p _
  let Y := (X.submatrix (splitWords sites (Fin d)) (splitWords sites (Fin d))).submatrix
    (fun i => (i, p.1)) (fun j => (j, p.2))
  have hY : Y.rank ≤ 2 := (Matrix.rank_submatrix_le _ _ _).trans (by simpa [Matrix.rank_submatrix] using hX)
  have hform : form (vector Y) (fun p q => ∏ i : Fin s.card, activeKernel α₀ (p i) (q i)) =
      form (pairVector Y) (fun p q => ∏ i : Fin s.card, activeKernel α₀ (wordPair p i) (wordPair q i)) := by
    unfold form
    rw [← (unzip (d := d) (k := s.card)).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    rw [← (unzip (d := d) (k := s.card)).symm.sum_comp]
    rfl
  change 0 ≤ (form (pairVector Y) (fun p q => ∏ i : Fin s.card,
    activeKernel α₀ (wordPair p i) (wordPair q i))).re
  have hQ : form (vector Y) (fun p q => ∏ i : Fin s.card, activeKernel α₀ (p i) (q i)) =
      (qWord α₀ Y : ℂ) := WernerStage4.form_Q α₀ Y
  rw [← hform, hQ, Complex.ofReal_re]
  by_cases hc : 1 ≤ s.card
  · exact WernerStage4.undistillable_words.mp (h s.card hc) Y hY
  · have hz : s.card = 0 := by omega
    have hzero (Z : Square (Index d 0)) : 0 ≤ qWord α₀ Z := by
      unfold qWord
      refine Finset.sum_nonneg fun t _ => ?_
      have ht : t = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => i.elim0
      rw [ht, Finset.card_empty, pow_zero, one_mul]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    exact (show ∀ Z : Square (Index d s.card), 0 ≤ qWord α₀ Z by rwa [hz]) Y

private theorem mixedKernel_expansion {d k : ℕ} {α α₀ w : ℝ} (h : w * α₀ = α) (p q : Word d k) :
    (∏ i, activeKernel α (p i) (q i)) = ∑ s : Finset (Fin k),
      ((w ^ s.card * (1 - w) ^ sᶜ.card : ℝ) : ℂ) * mixedKernel α₀ s p q := by
  have ha (u v : WernerStage8.Pair d) : activeKernel α u v = (w : ℂ) * activeKernel α₀ u v +
      ((1 - w : ℝ) : ℂ) * unitEntry u v := by
    have hc : (w : ℂ) * (α₀ : ℂ) = (α : ℂ) := by exact_mod_cast h
    unfold activeKernel
    push_cast
    linear_combination -WernerStage4.phi u v * hc
  simp_rw [ha]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, mixedKernel]
  push_cast
  ring

private theorem form_sum {ι σ : Type*} [Fintype ι] [Fintype σ] (x : ι → ℂ)
    (w : σ → ℂ) (M : σ → ι → ι → ℂ) :
    form x (fun p q => ∑ s, w s * M s p q) = ∑ s, w s * form x (M s) := by
  unfold form
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

/-- Closing the interval uses identity tails, whose quadratic forms are sums
of coordinate slices that preserve the rank bound. -/
theorem all_copies_interval_slices : AllCopiesIntervalMonotonicity := by
  intro d _ α₀ _ h₀ h α hle _ k _
  apply WernerStage4.undistillable_words.mpr
  intro X hX
  change 0 ≤ qWord α X
  by_cases hα : 0 ≤ α
  · unfold qWord
    exact Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg hα _)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  let w := α / α₀
  have hw : w * α₀ = α := div_mul_cancel₀ _ h₀.ne
  have hw₀ : 0 ≤ w := div_nonneg_of_nonpos (le_of_not_ge hα) h₀.le
  have hw₁ : w ≤ 1 := by
    unfold w
    rw [div_le_iff_of_neg h₀, one_mul]
    exact hle
  have hQ : form (vector X) (fun p q => ∏ i, activeKernel α (p i) (q i)) =
      (qWord α X : ℂ) := WernerStage4.form_Q α X
  rw [← Complex.ofReal_re (qWord α X), ← hQ]
  simp_rw [mixedKernel_expansion hw]
  rw [form_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (mul_nonneg (pow_nonneg hw₀ _) (pow_nonneg (sub_nonneg.mpr hw₁) _))
    (mixedKernel_nonneg α₀ h X hX s)

end WernerStage22
