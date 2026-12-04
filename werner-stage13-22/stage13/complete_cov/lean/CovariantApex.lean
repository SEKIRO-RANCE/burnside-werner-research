import CovariantKernelRestore
import CovariantAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Matrix Filter Set
open scoped Topology ComplexOrder

namespace WernerStage13

open WernerStage7 (Four Pair)
open WernerStage8 (Square)
open WernerPeak11 (invSqrtDimension realAtSite pTerms)
open WernerStage12 (cStar)

noncomputable def apexRatio : ℝ := (3/38)*cStar^4-(10/19)*cStar^2+14/19

noncomputable def apexC (v : ℝ) : ℝ :=
  (1-v)*((3/19)*cStar^5+(17/38)*cStar^3+(28/19)*cStar)+v*(437/640)

theorem apexRatio_range : 0 < apexRatio ∧ apexRatio < 1 := by
  have h0 : 0 < cStar := (by norm_num : (0 : ℝ) < 43772432606/10^11).trans
    WernerStage12.cStar_isolation.1
  have h1 : cStar ≤ 1 := WernerStage12.cStar_isolation.2.le.trans (by norm_num)
  have h2 : cStar^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0.le h1 2
  have h4 : cStar^4 ≤ 1 := by simpa using pow_le_pow_left₀ h0.le h1 4
  unfold apexRatio
  constructor <;> linarith only [h2,h4,sq_nonneg cStar,pow_nonneg h0.le 4]

theorem apex_value : apexRatio*apexC 0 = cStar := by
  unfold apexRatio apexC
  linear_combination ((3/722)*cStar^3-(31/1444)*cStar)*WernerStage12.cStar_polynomial_identity

noncomputable def apexScaledChoi (v : ℝ) := choiCoefficients ((v : ℂ)^3) apexRatio (apexC v)

def affineInterpolation (v a b : ℝ) : ℝ := (1-v)*a+v*b

private noncomputable def apexCorrection (v u : ℝ) (D : ℂ) :=
  kernelCoefficients D (affineInterpolation v 1 (999367/10^6))
    (affineInterpolation v 0 (-376/10^6)) ((u : ℂ)^2*(affineInterpolation v (-21/40) (-483565/10^6))) 0
    ((apexC v : ℂ)/(u : ℂ)+affineInterpolation v 0 (-156/10^6))
    (affineInterpolation v ((6/19)*cStar^4+(17/19)*cStar^2-20/19) (-870102/10^6))
    (affineInterpolation v (-(15/38)*cStar^4-(7/19)*cStar^2+6/19) (230406/10^6))
    (-(apexRatio : ℂ)*(apexC v : ℂ)/(u : ℂ)+affineInterpolation v 0 (27/10^6))
    0 (affineInterpolation v ((9/19)*cStar^4-(3/19)*cStar^2-11/19) (-589604/10^6))
    ((u : ℂ)^2*affineInterpolation v (29/50) (572038/10^6))

noncomputable def apexScaledCorrection (v : ℝ) :=
  let u : ℂ := (v : ℂ)^3
  kernelCoefficients (u^2)⁻¹ (u*affineInterpolation v 1 (999367/10^6))
    (u*affineInterpolation v 0 (-376/10^6)) (u^3*affineInterpolation v (-21/40) (-483565/10^6)) 0
    ((apexC v : ℂ)+u*affineInterpolation v 0 (-156/10^6))
    (u*affineInterpolation v ((6/19)*cStar^4+(17/19)*cStar^2-20/19) (-870102/10^6))
    (u*affineInterpolation v (-(15/38)*cStar^4-(7/19)*cStar^2+6/19) (230406/10^6))
    (-(apexRatio : ℂ)*(apexC v : ℂ)+u*affineInterpolation v 0 (27/10^6))
    0 (u*affineInterpolation v ((9/19)*cStar^4-(3/19)*cStar^2-11/19) (-589604/10^6))
    (u^3*affineInterpolation v (29/50) (572038/10^6))

private theorem kernelCoefficients_scale (s D A B E F c H I k L M N : ℂ) :
    kernelCoefficients D (s*A) (s*B) (s*E) (s*F) (s*c) (s*H) (s*I) (s*k) (s*L) (s*M) (s*N) =
      fun i => s*kernelCoefficients D A B E F c H I k L M N i := by
  funext i
  fin_cases i <;> norm_num [kernelCoefficients, div_eq_mul_inv] <;> ring

private theorem dimension_relation {d : ℕ} (hd : 0 < d) :
    (d : ℂ) = ((invSqrtDimension d : ℂ)^2)⁻¹ := by
  have hd' : (0 : ℝ) ≤ d := by positivity
  have hR : ((d : ℝ)⁻¹) = invSqrtDimension d ^ 2 := by
    rw [invSqrtDimension, inv_pow, Real.sq_sqrt hd']
  have hC : ((d : ℂ)⁻¹) = (invSqrtDimension d : ℂ)^2 := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow] using congrArg Complex.ofReal hR
  rw [← hC, inv_inv]

private theorem scaled_apex_choi {d : ℕ} {v : ℝ} (hu : v^3 = invSqrtDimension d)
    (hpos : 0 < invSqrtDimension d) :
    apexScaledChoi v =
      fun i => (invSqrtDimension d : ℂ)*choiCoefficients 1 apexRatio (apexC v/invSqrtDimension d : ℝ) i := by
  have huC : (v : ℂ)^3 = (invSqrtDimension d : ℂ) := by exact_mod_cast hu
  have hn : (invSqrtDimension d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  funext i
  unfold apexScaledChoi
  rw [huC]
  fin_cases i <;> norm_num [choiCoefficients, Complex.ofReal_div, hn] <;>
    field_simp [hn] <;> ring

private theorem scaled_apex_correction {d : ℕ} (hd : 0 < d) {v : ℝ}
    (hu : v^3 = invSqrtDimension d) (hpos : 0 < invSqrtDimension d) :
    apexScaledCorrection v =
      fun i => (invSqrtDimension d : ℂ)*apexCorrection v (invSqrtDimension d) d i := by
  let u := invSqrtDimension d
  have huC : (v : ℂ)^3 = (u : ℂ) := by exact_mod_cast hu
  have hn : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold apexScaledCorrection apexCorrection
  dsimp only
  rw [huC, ← dimension_relation hd, ← kernelCoefficients_scale]
  congr 1 <;> try ring <;> field_simp [hn] <;> ring

private theorem apex_correction_real {d : ℕ} (v u : ℝ) (i : Fin 17) :
    star (apexCorrection v u (d : ℂ) i) = apexCorrection v u (d : ℂ) i := by
  fin_cases i <;> simp [apexCorrection, kernelCoefficients, Complex.star_def, map_div₀]

private theorem apex_correction_contract {d : ℕ} (hd : 0 < d) (v u : ℝ) (p : Four d) (y : Pair d) :
    ∑ i : Fin d, realAtSite (pTerms (apexCorrection v u d)) 1 p ((i,i),y) = 0 :=
  kernelCoefficients_contract hd _ _ _ _ _ _ _ _ _ _ _ p y

/-- The 21 retained small blocks, with the empty zero-sum blocks omitted by their dimension. -/
def ApexBlocks (v : ℝ) : Prop :=
  (∀ k b, (zeroSmall (apexScaledChoi v) (apexScaledCorrection v) k b).PosSemidef) ∧
  (∀ k b, (k ≠ 1 ∨ (b ≠ 0 ∧ b ≠ 1)) →
    (constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) k b).PosSemidef) ∧
  (((constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) 1 0).submatrix keep0 keep0).PosSemidef) ∧
  (((constSmall (apexScaledChoi v) (apexScaledCorrection v) (v^3) 1 1).submatrix keep1 keep1).PosSemidef)

theorem apex_feasible_of_blocks {d : ℕ} (hd : 6 ≤ d) {v : ℝ}
    (hv : v^3 = invSqrtDimension d) (hc : 0 ≤ apexC v) (h : ApexBlocks v) :
    CovariantFeasible d (apexRatio*((apexC v/invSqrtDimension d)/((d : ℝ)-apexRatio+apexC v/invSqrtDimension d))) := by
  have hD : 0 < d := by omega
  have hu : 0 < invSqrtDimension d := by
    exact inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hD))
  let u := invSqrtDimension d
  let J := choiCoefficients 1 apexRatio (apexC v/u : ℝ)
  let P := apexCorrection v u (d : ℂ)
  have hJ := scaled_apex_choi hv hu
  have hP := scaled_apex_correction hD hv hu
  have hp (i) : star (P i) = P i := apex_correction_real v u i
  have hk : ∀ p : Four d, ∀ y : Pair d, ∑ i : Fin d, realAtSite (pTerms P) 1 p ((i,i),y) = 0 :=
    apex_correction_contract hD v u
  apply feasible_of_coefficient_forms (by omega) apexRatio_range.1.le apexRatio_range.2.le
    (div_nonneg hc hu.le) P _ hk
  apply psd_of_representative_forms hd J P
  intro k b
  apply representatives_psd_of_blocks J P hd k b
  · have hcEq := constSmall_eq hd hJ hP
    rcases h with ⟨_,hfull,h0,h1⟩
    by_cases hk' : k = 1
    · subst k
      by_cases hb₀ : b = 0
      · subst b
        apply constantForm_one_rep0_psd J P hd hp hk
        rw [hv, hcEq] at h0
        exact WernerStage12.posSemidef_of_pos_smul (pow_pos hu 3) h0
      · by_cases hb₁ : b = 1
        · subst b
          apply constantForm_one_rep1_psd J P hd hp hk
          rw [hv, hcEq] at h1
          exact WernerStage12.posSemidef_of_pos_smul (pow_pos hu 3) h1
        · have hC := hfull 1 b (.inr ⟨hb₀,hb₁⟩)
          rw [hv,hcEq] at hC
          exact WernerStage12.posSemidef_of_pos_smul (pow_pos hu 3) hC
    · have hC := hfull k b (.inl hk')
      rw [hv,hcEq] at hC
      exact WernerStage12.posSemidef_of_pos_smul (pow_pos hu 3) hC
  · have hz := h.1 k b
    rw [zeroSmall_eq hd hJ hP] at hz
    exact WernerStage12.posSemidef_of_pos_smul hu hz

private noncomputable def apexV (d : ℕ) : ℝ := invSqrtDimension d ^ (1/3 : ℝ)

private theorem inverse_sqrt_nonneg (d : ℕ) : 0 ≤ invSqrtDimension d :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem apexV_cube (d : ℕ) : apexV d ^ 3 = invSqrtDimension d := by
  unfold apexV
  rw [← Real.rpow_mul_natCast (inverse_sqrt_nonneg d)]
  norm_num

private theorem apexV_tendsto : Tendsto apexV atTop (𝓝 0) := by
  have hu : Tendsto invSqrtDimension atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hr := (Real.continuous_rpow_const (q := (1/3 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hu
  change Tendsto (fun d : ℕ => invSqrtDimension d ^ (1/3 : ℝ)) atTop (𝓝 0)
  simpa [Function.comp_def, one_div, Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0)] using hr

private theorem apexV_pos {d : ℕ} (hd : 0 < d) : 0 < apexV d := by
  apply Real.rpow_pos_of_pos
  exact inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hd))

private theorem apexC_zero_pos : 0 < apexC 0 := by
  have h0 : 0 < cStar := (by norm_num : (0 : ℝ) < 43772432606/10^11).trans
    WernerStage12.cStar_isolation.1
  by_contra! h
  exact (not_le_of_gt h0) (apex_value ▸ mul_nonpos_of_nonneg_of_nonpos apexRatio_range.1.le h)

private theorem apexC_nonneg (v : ℝ) (hv : 0 ≤ v) (hv₁ : v ≤ 1) : 0 ≤ apexC v := by
  have hc : apexC v = (1-v)*apexC 0+v*(437/640) := by simp [apexC]
  rw [hc]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hv₁) apexC_zero_pos.le)
    (mul_nonneg hv (by norm_num))

private noncomputable def apexW (d : ℕ) : ℝ :=
  let v := apexV d
  let u := invSqrtDimension d
  apexRatio*((apexC v/u)/((d : ℝ)-apexRatio+apexC v/u))

theorem apex_scaled_tendsto : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)*apexW d) atTop (𝓝 cStar) := by
  let U := invSqrtDimension
  let C := apexC ∘ apexV
  have hU : Tendsto U atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Continuous apexC := by unfold apexC; fun_prop
  have hC : Tendsto C atTop (𝓝 (apexC 0)) := (hc.continuousAt.tendsto.comp apexV_tendsto)
  have hN : Tendsto (fun d => apexRatio*C d) atTop (𝓝 cStar) := by
    rw [← apex_value]
    exact hC.const_mul _
  have hD : Tendsto (fun d => 1+C d*U d-apexRatio*(U d)^2) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hC.mul hU) |>.sub ((hU.pow 2).const_mul apexRatio)
  have h := hN.div hD one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (6 : ℕ), (tendsto_order.1 apexV_tendsto).2 1 (by norm_num)] with d hd hv
  have hd₀ : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hd₂ : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd'
  have hu : 0 < U d := inv_pos.mpr hs
  have hc' : 0 ≤ C d := apexC_nonneg _ (apexV_pos hd₀).le hv.le
  let D := (d : ℝ)-apexRatio+C d/U d
  have hD₀ : 0 < D := by
    dsimp only [D]
    linarith [apexRatio_range.2, div_nonneg hc' hu.le]
  have hdU : (d : ℝ)*(U d)^2 = 1 := by
    change (d : ℝ)*(Real.sqrt (d : ℝ))⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hd'.le, mul_inv_cancel₀ hd'.ne']
  have hcu : (C d/U d)*(U d)^2 = C d*U d := by
    field_simp [hu.ne']
  have he : D*(U d)^2 = 1+C d*U d-apexRatio*(U d)^2 := by
    dsimp only [D]
    rw [add_mul, sub_mul, hdU, hcu]
    ring
  have hsu : Real.sqrt (d : ℝ)*U d = 1 := mul_inv_cancel₀ hs.ne'
  change apexRatio*C d/(1+C d*U d-apexRatio*(U d)^2) =
    Real.sqrt (d : ℝ)*(apexRatio*((C d/U d)/D))
  rw [← he]
  field_simp [hu.ne',hD₀.ne']
  linear_combination -apexRatio*C d*hsu

theorem eventual_lower_of_apex_blocks
    (hBlocks : ∃ δ : ℝ, 0 < δ ∧ ∀ v, 0 < v → v < δ → ApexBlocks v)
    {a : ℝ} (ha : a < cStar) :
    ∀ᶠ d : ℕ in atTop, ∃ w, CovariantFeasible d w ∧ a < Real.sqrt (d : ℝ)*w := by
  obtain ⟨δ,hδ,hB⟩ := hBlocks
  filter_upwards [eventually_ge_atTop (6 : ℕ), (tendsto_order.1 apexV_tendsto).2 δ hδ,
    (tendsto_order.1 apexV_tendsto).2 1 (by norm_num),
    (tendsto_order.1 apex_scaled_tendsto).1 a ha] with d hd hv hv₁ hw
  have hv₀ := apexV_pos (show 0 < d by omega)
  exact ⟨apexW d, apex_feasible_of_blocks hd (apexV_cube d)
    (apexC_nonneg _ hv₀.le hv₁.le) (hB _ hv₀ hv), hw⟩

#print axioms apex_scaled_tendsto
#print axioms eventual_lower_of_apex_blocks

#print axioms apexRatio_range
#print axioms apex_value
#print axioms apex_feasible_of_blocks

end WernerStage13
