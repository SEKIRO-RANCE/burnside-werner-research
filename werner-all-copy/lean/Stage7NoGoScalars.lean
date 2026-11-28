import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WernerStage7NoGo

noncomputable section

def cubic (d ell : ℝ) : ℝ := d^2 - d*(d-2)*(d-3)*ell +
  (d-2)*(-d^2+3*d-3)*ell^2 + (d-1)*(d^2+2*d-4)*ell^3

private def cubicDerivative (d ell : ℝ) : ℝ := -d*(d-2)*(d-3) +
  2*(d-2)*(-d^2+3*d-3)*ell + 3*(d-1)*(d^2+2*d-4)*ell^2

private theorem cubic_bernstein (d lo hi u : ℝ) :
    cubic d (lo+(hi-lo)*u) = cubic d lo * (1-u)^3 +
      (cubic d lo+(hi-lo)/3*cubicDerivative d lo)* (3*u*(1-u)^2) +
      (cubic d hi-(hi-lo)/3*cubicDerivative d hi) * (3*u^2*(1-u)) + cubic d hi*u^3 := by
  unfold cubic cubicDerivative
  ring

private theorem cubic_lower_one (d lo hi ell : ℝ) (hlo : lo ≤ ell) (hhi : ell ≤ hi)
    (h0 : 1 ≤ cubic d lo) (h1 : 1 ≤ cubic d lo+(hi-lo)/3*cubicDerivative d lo)
    (h2 : 1 ≤ cubic d hi-(hi-lo)/3*cubicDerivative d hi) (h3 : 1 ≤ cubic d hi) :
    1 ≤ cubic d ell := by
  by_cases he : lo = hi
  · rwa [le_antisymm hhi (he ▸ hlo)]
  · have hab : 0 < hi-lo := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) he)
    let u : ℝ := (ell-lo)/(hi-lo)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo) hab.le
    have hu' : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_iff₀ hab).mpr (by linarith))
    have hell : ell = lo+(hi-lo)*u := by
      dsimp [u]
      rw [mul_div_cancel₀ _ hab.ne']
      ring
    rw [hell, cubic_bernstein]
    have h0' := mul_le_mul_of_nonneg_right h0 (pow_nonneg hu' 3)
    have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3*u*(1-u)^2 by positivity)
    have h2' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 3*u^2*(1-u) by positivity)
    have h3' := mul_le_mul_of_nonneg_right h3 (pow_nonneg hu 3)
    have hid : (1-u)^3 + 3*u*(1-u)^2 + 3*u^2*(1-u) + u^3 = 1 := by ring
    linarith only [h0', h1', h2', h3', hid]

theorem small_dimension_cubic (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 6)
    (ell : ℝ) (hell : 1/(d : ℝ) ≤ ell) (hell' : ell ≤ 1) : 0 < cubic d ell := by
  apply lt_of_lt_of_le zero_lt_one
  by_cases h : ell ≤ 1/2
  · apply cubic_lower_one _ _ _ _ hell h
    all_goals interval_cases d <;> norm_num [cubic, cubicDerivative]
  · apply cubic_lower_one _ (1/2) 1 _ (le_of_not_ge h) hell'
    all_goals interval_cases d <;> norm_num [cubic, cubicDerivative]

def boundary (d ell : ℝ) : ℝ := (d-ell)/(d*ell-1)

def normalizedMargin (d ell beta x : ℝ) : ℝ :=
  (1-ell*(1+beta))*x^2 + (1+beta)*(1-x)^2 + (d-2)/4

/-- Negative two-coordinate quadratic value for the normalized coefficient region. -/
theorem two_coordinate_negative (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 6)
    (ell beta : ℝ) (hell : 1/(d : ℝ) < ell) (hell' : ell ≤ 1) (hbeta : boundary d ell < beta) :
    ∃ x : ℝ, normalizedMargin d ell beta x < 0 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d:ℝ) := by linarith
  have hellpos : 0 < ell := (by positivity : 0 < 1/(d:ℝ)).trans hell
  let D : ℝ := d
  let t := D*ell-1
  let a := (D-1)*(1+ell)
  let z := a/t
  let H := 1+(1-ell)*z
  let x := z/H
  have ht : 0 < t := by
    dsimp [t, D]
    have := (div_lt_iff₀ hdpos).mp hell
    nlinarith
  have ha : 0 < a := by
    dsimp [a, D]
    exact mul_pos (by linarith) (by linarith)
  have hz : 0 < z := div_pos ha ht
  have hH : 0 < H := by
    dsimp [H]
    have := mul_nonneg (sub_nonneg.mpr hell') hz.le
    linarith
  have hz0 : 1 + boundary d ell = z := by
    unfold boundary
    dsimp [z, a, t, D] at *
    calc
      _ = ((↑d*ell-1)+(↑d-ell))/(↑d*ell-1) := by rw [add_div, div_self ht.ne']
      _ = _ := by congr 1; ring
  have hnum : 0 < cubic d ell := small_dimension_cubic d hd hd' ell hell.le hell'
  have hidentity : (4*H*t^2) * normalizedMargin d ell (boundary d ell) x = -cubic d ell := by
    unfold normalizedMargin
    rw [hz0]
    have hcollapse : 4*H*((1-ell*z)*x^2+z*(1-x)^2+((d:ℝ)-2)/4) =
        4*z*(1-ell*z)+((d:ℝ)-2)*H := by
      dsimp [x]
      field_simp [hH.ne']
      dsimp [H]
      ring
    calc
      _ = (4*z*(1-ell*z)+((d:ℝ)-2)*H)*t^2 := by rw [← hcollapse]; ring
      _ = _ := by
        dsimp [z, H, a, t, D, cubic] at *
        field_simp [ht.ne']
        ring
  have hneg0 : normalizedMargin d ell (boundary d ell) x < 0 := by
    have hpos : 0 < 4*H*t^2 := by positivity
    by_contra! hge
    have h := mul_nonneg hpos.le hge
    linarith [hidentity]
  have hzell : 1 < ell*z := by
    have haux : 0 < (1-ell)+(D-1)*ell^2 := by
      apply add_pos_of_nonneg_of_pos (sub_nonneg.mpr hell')
      exact mul_pos (by dsimp [D]; linarith) (pow_pos hellpos _)
    dsimp [z]
    rw [← mul_div_assoc, lt_div_iff₀ ht, one_mul]
    dsimp [a,t] at *
    nlinarith
  have hx1 : 1 < x := by
    dsimp [x]
    rw [lt_div_iff₀ hH, one_mul]
    dsimp [H]
    nlinarith
  have hslope : (1-x)^2 - ell*x^2 < 0 := by
    have hdiff : x - 1 < ell*x := by
      have hzH : H*x = z := by dsimp [x]; rw [mul_div_cancel₀ _ hH.ne']
      have hxH : 0 < H * (ell*x-(x-1)) := by
        calc
          _ = ell*(H*x) - H*x + H := by ring
          _ = 1 := by rw [hzH]; dsimp [H]; ring
          _ > 0 := zero_lt_one
      nlinarith only [(mul_pos_iff_of_pos_left hH).mp hxH]
    have hsq : (x-1)^2 < (ell*x)^2 := by
      exact (sq_lt_sq₀ (by linarith) (by positivity)).mpr hdiff
    have hsq2 : (ell*x)^2 ≤ ell*x^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hellpos.le (sub_nonneg.mpr hell')]) (sq_nonneg _)
    nlinarith only [hsq, hsq2]
  refine ⟨x, ?_⟩
  have hdiff : normalizedMargin d ell beta x - normalizedMargin d ell (boundary d ell) x =
    (beta - boundary d ell)*((1-x)^2-ell*x^2) := by unfold normalizedMargin; ring
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hbeta) hslope
  linarith

structure ParameterForm where
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ

def ParameterForm.eval (f : ParameterForm) (ell beta : ℝ) : ℝ :=
  f.a + f.b*ell + beta*(f.c+f.e*ell)

def sevenOuter : ParameterForm :=
  ⟨399033/32768, -8367891/1048576, -1427695/1048576, -1024753/262144⟩

def sevenInner : ParameterForm :=
  ⟨226011912391/17179869184, -171391135557/17179869184,
    -75924825647/68719476736, -291514728569/68719476736⟩

private def boundaryNumerator (f : ParameterForm) (x : ℝ) : ℝ :=
  (7*x-1)*(f.a+f.b*x)+(7-x)*(f.c+f.e*x)

private def boundaryDerivative (f : ParameterForm) (x : ℝ) : ℝ :=
  7*f.a-f.b+7*f.e-f.c+2*(7*f.b-f.e)*x

private theorem quadratic_upper (f : ParameterForm) (lo hi ell : ℝ)
    (hh : lo < hi) (hlo : lo ≤ ell) (hhi : ell ≤ hi)
    (h0 : boundaryNumerator f lo ≤ -(1/100))
    (h1 : boundaryNumerator f lo + (hi-lo)/2 * boundaryDerivative f lo ≤ -(1/100))
    (h2 : boundaryNumerator f hi ≤ -(1/100)) : boundaryNumerator f ell < 0 := by
  let u := (ell-lo)/(hi-lo)
  have hhab : 0 < hi-lo := sub_pos.mpr hh
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo) hhab.le
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_iff₀ hhab).mpr (by linarith))
  have he : ell = lo+(hi-lo)*u := by
    dsimp [u]
    rw [mul_div_cancel₀ _ hhab.ne']
    ring
  have hpoly : boundaryNumerator f (lo+(hi-lo)*u) = boundaryNumerator f lo * (1-u)^2 +
      (boundaryNumerator f lo + (hi-lo)/2*boundaryDerivative f lo) * (2*u*(1-u)) +
      boundaryNumerator f hi*u^2 := by
    unfold boundaryNumerator boundaryDerivative
    ring
  rw [he, hpoly]
  have h0' := mul_le_mul_of_nonneg_right h0 (sq_nonneg (1-u))
  have h1' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*u*(1-u) by positivity)
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  have hid : (1-u)^2+2*u*(1-u)+u^2 = 1 := by ring
  linarith only [h0', h1', h2', hid]

private theorem negative_from_boundary (f : ParameterForm) (ell beta : ℝ)
    (h1 : 1/7 < ell) (hbeta : boundary 7 ell < beta)
    (hnum : boundaryNumerator f ell < 0) (hc : f.c < 0) (he : f.e < 0) :
    f.eval ell beta < 0 := by
  have hd : 0 < 7*ell-1 := by linarith
  have hel : 0 < ell := by linarith
  have hb : (7*ell-1) * f.eval ell (boundary 7 ell) = boundaryNumerator f ell := by
    unfold ParameterForm.eval boundary boundaryNumerator
    field_simp [hd.ne']
  have h0 : f.eval ell (boundary 7 ell) < 0 := by
    by_contra! hge
    rw [← hb] at hnum
    exact (not_lt_of_ge (mul_nonneg hd.le hge)) hnum
  have hdiff : f.eval ell beta - f.eval ell (boundary 7 ell) = (beta-boundary 7 ell)*(f.c+f.e*ell) := by
    unfold ParameterForm.eval
    ring
  have hs : f.c+f.e*ell < 0 := add_neg hc (mul_neg_of_neg_of_pos he hel)
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hbeta) hs]

/-- The two fixed seven-dimensional Rayleigh polynomials cover the entire coefficient interval. -/
theorem seven_coefficient_negative (ell beta : ℝ) (hl : 1/7 < ell) (hh : ell ≤ 1)
    (hbeta : boundary 7 ell < beta) : sevenOuter.eval ell beta < 0 ∨ sevenInner.eval ell beta < 0 := by
  by_cases hlo : ell ≤ 61/100
  · left
    apply negative_from_boundary sevenOuter ell beta hl hbeta
    · apply quadratic_upper sevenOuter (1/7) (61/100) ell (by norm_num) hl.le hlo
      all_goals norm_num [boundaryNumerator, boundaryDerivative, sevenOuter]
    all_goals norm_num [sevenOuter]
  · by_cases hhi : ell ≤ 17/25
    · right
      apply negative_from_boundary sevenInner ell beta hl hbeta
      · apply quadratic_upper sevenInner (61/100) (17/25) ell (by norm_num) (le_of_not_ge hlo) hhi
        all_goals norm_num [boundaryNumerator, boundaryDerivative, sevenInner]
      all_goals norm_num [sevenInner]
    · left
      apply negative_from_boundary sevenOuter ell beta hl hbeta
      · apply quadratic_upper sevenOuter (17/25) 1 ell (by norm_num) (le_of_not_ge hhi) hh
        all_goals norm_num [boundaryNumerator, boundaryDerivative, sevenOuter]
      all_goals norm_num [sevenOuter]

end

end WernerStage7NoGo
