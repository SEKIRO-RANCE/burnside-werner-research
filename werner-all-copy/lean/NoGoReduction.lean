import ChoiLocal
import Stage7NoGoScalars

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem transposeRight_identity {d : ℕ} :
    transposeRight (1 : Square (Pair d)) = 1 := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨p,q⟩
  change (1 : Square (Pair d)) (i,q) (p,j) = (1 : Square (Pair d)) (i,j) (p,q)
  simp [Matrix.one_apply, Prod.mk.injEq, eq_comm]

private theorem transposeRight_swap (d : ℕ) :
    transposeRight (swapMatrix d) =
      outer (maximallyCorrelated d) (maximallyCorrelated d) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨p,q⟩
  change delta (i,q) (j,p) = (delta i j : ℂ) * star (delta p q)
  by_cases h : i = j <;> by_cases h' : p = q <;> simp [delta, Prod.mk.injEq, h,h', eq_comm]

private theorem maximallyCorrelated_length (d : ℕ) :
    star (maximallyCorrelated d) ⬝ᵥ maximallyCorrelated d = (d : ℂ) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, maximallyCorrelated, delta]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp

private theorem scaled_identity_sub_outer (d : ℕ) (hd : 0 < d) :
    (((d : ℝ) • (1 : Square (Pair d))) -
      outer (maximallyCorrelated d) (maximallyCorrelated d)).PosSemidef := by
  let u := maximallyCorrelated d
  let O := outer u u
  let P := (1/(d:ℝ)) • O
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hO : O.PosSemidef := posSemidef_vecMulVec_self_star u
  have hP : P.PosSemidef := hO.smul (by positivity : (0 : ℝ) ≤ 1 / d)
  have hOO : O*O = (d : ℝ) • O := by
    change vecMulVec u (star u) * vecMulVec u (star u) = _
    rw [Matrix.vecMulVec_mul_vecMulVec, maximallyCorrelated_length]
    apply Matrix.ext
    intro i j
    change u i * ((d : ℂ) * star (u j)) = ((d : ℝ) : ℂ) * (u i * star (u j))
    push_cast
    ring
  have hPP : P*P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hOO, smul_smul]
    congr 1
    field_simp
  have hC : (1-P)ᴴ * (1-P) = 1-P := by
    rw [conjTranspose_sub, conjTranspose_one, hP.isHermitian.eq,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPP]
    abel
  have hh := (posSemidef_conjTranspose_mul_self ((1 : Square (Pair d))-P)).smul
    (show (0 : ℝ) ≤ d by positivity)
  rw [hC, smul_sub] at hh
  have he : (d : ℝ) • P = O := by
    dsimp [P]
    rw [smul_smul, mul_comm, one_div_mul_cancel hdn, one_smul]
  rwa [he] at hh

def imageScalar (d : ℕ) (a t b c : ℝ) : ℝ := ((d : ℝ)*a-t)*b+a*c

theorem image_scalar_nonneg (d : ℕ) (hd : 2 ≤ d) (a t b c : ℝ)
    (hL : |t| ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ b+(d:ℝ)*c) :
    0 ≤ imageScalar d a t b c := by
  have ha : 0 ≤ a := (abs_nonneg t).trans hL
  have ht : t ≤ a := (le_abs_self t).trans hL
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have haux : 0 ≤ (d:ℝ)^2 - d - 1 := by nlinarith [sq_nonneg ((d:ℝ)-2)]
  have hsum : (d:ℝ) * imageScalar d a t b c =
      a*(b+(d:ℝ)*c) + (a*((d:ℝ)^2-d-1) + (d:ℝ)*(a-t))*b := by
    unfold imageScalar
    ring
  apply nonneg_of_mul_nonneg_right _ hd0
  rw [hsum]
  exact add_nonneg (mul_nonneg ha hM)
    (mul_nonneg (add_nonneg (mul_nonneg ha haux) (mul_nonneg hd0.le (sub_nonneg.mpr ht))) hb)

theorem npt_image_scalar (d : ℕ) (hd : 2 ≤ d) (a t b c : ℝ)
    (hL : |t| ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ b+(d:ℝ)*c)
    (hnpt : IsNPT (choiAction (familyChoi d (a : ℂ) (t : ℂ) (b : ℂ) (c : ℂ))
      (outer (maximallyCorrelated d) (maximallyCorrelated d)))) :
    imageScalar d a t b c < (d:ℝ)*t*c := by
  let p := imageScalar d a t b c
  let q := t*c
  let U := outer (maximallyCorrelated d) (maximallyCorrelated d)
  have hp := image_scalar_nonneg d hd a t b c hL hb hM
  have hdim : 0 < d := by omega
  have hpt : transposeRight (choiAction (familyChoi d (a : ℂ) (t : ℂ) (b : ℂ) (c : ℂ))
      (outer (maximallyCorrelated d) (maximallyCorrelated d))) =
      (p : ℝ) • (1 : Square (Pair d)) - (q : ℝ) • U := by
    rw [family_image]
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun (transposeRight_identity (d := d)) i) j
    have hf := congrFun (congrFun (transposeRight_swap d) i) j
    change (((d:ℂ)*(a:ℂ)-(t:ℂ))*(b:ℂ)+(a:ℂ)*(c:ℂ)) *
        transposeRight (1 : Square (Pair d)) i j -
        ((t:ℂ)*(c:ℂ)) * transposeRight (swapMatrix d) i j =
      (p:ℂ) * (1 : Square (Pair d)) i j - (q:ℂ) * U i j
    rw [he,hf]
    push_cast [p,q,imageScalar]
    rfl
  by_contra! hh
  have hU : U.PosSemidef := posSemidef_vecMulVec_self_star _
  have hqq : ((p : ℝ) • (1 : Square (Pair d)) - (q : ℝ) • U).PosSemidef := by
    by_cases hq : 0 ≤ q
    · have he : (p : ℝ) • (1 : Square (Pair d)) - (q : ℝ) • U =
          (p-(d:ℝ)*q) • (1 : Square (Pair d)) + q • ((d:ℝ) • (1 : Square (Pair d)) - U) := by
        rw [smul_sub, smul_smul, sub_smul]
        rw [mul_comm q]
        abel
      rw [he]
      exact (PosSemidef.one.smul (sub_nonneg.mpr (by simpa [p,q,mul_assoc] using hh))).add
        ((scaled_identity_sub_outer d hdim).smul hq)
    · rw [sub_eq_add_neg, ← neg_smul]
      exact (PosSemidef.one.smul hp).add (hU.smul (neg_nonneg.mpr (le_of_not_ge hq)))
  obtain ⟨v,hv⟩ := hnpt
  rw [hpt] at hv
  exact (not_lt_of_ge (Complex.nonneg_iff.mp (hqq.dotProduct_mulVec_nonneg v)).1) hv

theorem no_go_normalized_parameters (d : ℕ) (hd : 2 ≤ d) (a t b c : ℝ)
    (hL : |t| ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ b+(d:ℝ)*c)
    (hneg : imageScalar d a t b c < (d:ℝ)*t*c) :
    0 < a ∧ 0 < t ∧ 0 < c ∧ 1/(d:ℝ) < t/a ∧ t/a ≤ 1 ∧
      (b = 0 ∨ WernerStage7NoGo.boundary d (t/a) < c/b) := by
  let D : ℝ := d
  have hD : 2 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hDp : 0 < D := by linarith
  have ht0 : t ≤ a := (le_abs_self t).trans hL
  have ha0 : 0 ≤ a := (abs_nonneg t).trans hL
  have hp := image_scalar_nonneg d hd a t b c hL hb hM
  have htc : 0 < t*c := by
    exact pos_of_mul_pos_right (hp.trans_lt (by simpa only [mul_assoc] using hneg)) hDp.le
  have ht : 0 < t := by
    by_contra! htn
    have he : D*(imageScalar d a t b c - D*t*c) =
        (D^2-1)*a*b+(a-D*t)*(b+D*c) := by
      dsimp [D,imageScalar]
      ring
    have hh : 0 ≤ (D^2-1)*a*b+(a-D*t)*(b+D*c) := by
      have h1 : 0 ≤ D^2-1 := by nlinarith
      have h2 : 0 ≤ a-D*t := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hDp.le htn).trans ha0)
      exact add_nonneg (mul_nonneg (mul_nonneg h1 ha0) hb) (mul_nonneg h2 hM)
    rw [← he] at hh
    linarith [nonneg_of_mul_nonneg_right hh hDp]
  have ha := ht.trans_le ht0
  have hc : 0 < c := pos_of_mul_pos_right htc ht.le
  have hlim : (D*a-t)*b < (D*t-a)*c := by
    change ((D*a-t)*b+a*c < D*t*c) at hneg
    linarith
  have hda : 0 ≤ D*a-t := by
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ D by linarith) ha.le
    linarith
  have hdt : 0 < D*t-a :=
    pos_of_mul_pos_left ((mul_nonneg hda hb).trans_lt hlim) hc.le
  refine ⟨ha,ht,hc,?_,(div_le_one₀ ha).mpr ht0,?_⟩
  · change 1/D < t/a
    rw [div_lt_div_iff₀ hDp ha]
    nlinarith
  · by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right
      have hbp := lt_of_le_of_ne hb (Ne.symm hb0)
      have he (x y : ℝ) : (x-y/a)*a = x*a-y := by field_simp
      have hdte : (D*(t/a)-1)*a = D*t-a := by field_simp
      have hden : 0 < D*(t/a)-1 := pos_of_mul_pos_left (hdte.symm ▸ hdt) ha.le
      change (D-t/a)/(D*(t/a)-1) < c/b
      rw [div_lt_div_iff₀ hden hbp]
      apply lt_of_mul_lt_mul_right _ ha.le
      calc
        _ = ((D-t/a)*a)*b := by ring
        _ = (D*a-t)*b := by rw [he]
        _ < (D*t-a)*c := hlim
        _ = _ := by rw [← hdte]; ring

end WernerStage7
