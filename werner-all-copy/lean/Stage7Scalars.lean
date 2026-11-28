import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WernerStage7Scalars

/-- A loss sequence grows more slowly than every strictly growing geometric sequence. -/
def Subexponential (loss : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 1 < r → ∃ N : ℕ, ∀ n ≥ N, loss n ≤ r ^ n

/-- The four-population argument removes any subexponential loss in the replicated estimate. -/
theorem coherence_amplification {K g h a : ℝ} (loss : ℕ → ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hh : 0 ≤ h) (hKa : K ≤ a)
    (hga : g ^ 2 = a * h) (hsub : Subexponential loss)
    (hrep : ∀ n : ℕ, 1 ≤ n → K ^ n ≤ 2 * g ^ n + 2 * loss n * h ^ n) : K ≤ g := by
  by_cases hgh : g < h
  · have ha : 0 ≤ a := hK.trans hKa
    have hmul : a * g ≤ a * h := mul_le_mul_of_nonneg_left hgh.le ha
    by_cases hg0 : g = 0
    · have hzero : a * h = 0 := by simpa [hg0] using hga.symm
      have ha0 : a = 0 := (mul_eq_zero.mp hzero).resolve_right (hg.trans_lt hgh).ne'
      simpa [ha0, hg0] using hKa
    · have hgp : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
      have : a * g ≤ g * g := by simpa [pow_two, ← hga] using hmul
      exact hKa.trans (le_of_mul_le_mul_right this hgp)
  · have hhg : h ≤ g := le_of_not_gt hgh
    by_cases hg0 : g = 0
    · have hh0 : h = 0 := le_antisymm (hhg.trans_eq hg0) hh
      simpa [hg0, hh0] using hrep 1 le_rfl
    · by_contra! hkg
      have hgp : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
      let r := (1 + K / g) / 2
      have hr : 1 < r := by
        have : 1 < K / g := (lt_div_iff₀ hgp).mpr (by simpa using hkg)
        dsimp [r]
        linarith
      have hrg : 0 < r*g := mul_pos (by linarith) hgp
      have hrgK : r*g < K := by
        dsimp [r]
        rw [div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ hgp.ne']
        linarith
      have hratio : 1 < K / (r*g) := (lt_div_iff₀ hrg).mpr (by simpa using hrgK)
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 : ℝ) hratio
      obtain ⟨N, hN⟩ := hsub r hr
      let n := max m (max N 1)
      have hNm : N ≤ n := le_trans (le_max_left N 1) (le_max_right m _)
      have hn : 1 ≤ n := le_trans (le_max_right N 1) (le_max_right m _)
      have hlt : 4 < (K / (r*g)) ^ n := hm.trans_le
        (pow_le_pow_right₀ hratio.le (le_max_left m _))
      have hgpw : g ^ n ≤ (r*g) ^ n := pow_le_pow_left₀ hg (by nlinarith) _
      have hhgpw : h ^ n ≤ g ^ n := pow_le_pow_left₀ hh hhg _
      have hprod : loss n * h ^ n ≤ r ^ n * g ^ n :=
        mul_le_mul (hN n hNm) hhgpw (pow_nonneg hh _) (pow_nonneg (by linarith) _)
      rw [← mul_pow] at hprod
      have hle : K ^ n ≤ 4 * (r*g) ^ n := (hrep n hn).trans (by linarith)
      rw [div_pow, lt_div_iff₀ (pow_pos hrg _)] at hlt
      linarith

theorem coherence_from_four_populations (u v w x : ℝ) (z : ℂ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h : ‖z‖ ^ 4 ≤ u * v * (w * x)) :
    2 * z.re ≤ √(u+v) * √(w+x) := by
  have h1 : 4 * (u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg (u-v)]
  have h2 : 4 * (w*x) ≤ (w+x)^2 := by nlinarith [sq_nonneg (w-x)]
  have hl : 0 ≤ u+v := add_nonneg hu hv
  have hr : 0 ≤ w+x := add_nonneg hw hx
  have h4 : ((2 * ‖z‖)^2)^2 ≤ ((u+v)*(w+x))^2 := by
    calc
      _ = 16 * ‖z‖^4 := by ring
      _ ≤ (4 * (u*v)) * (4 * (w*x)) := by linarith
      _ ≤ (u+v)^2 * (w+x)^2 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hs := (sq_le_sq₀ (sq_nonneg (2 * ‖z‖)) (mul_nonneg hl hr)).mp h4
  have hn : 2 * ‖z‖ ≤ √(u+v) * √(w+x) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (√(u+v)) (√(w+x)), Real.sq_sqrt hl, Real.sq_sqrt hr]
    exact hs
  linarith [Complex.re_le_norm z]

theorem aggregate_bell_bound {ι : Type*} [Fintype ι]
    (P00 P11 P01 P10 : ι → ℝ) (z : ι → ℂ)
    (h0 : ∀ i, 0 ≤ P00 i) (h1 : ∀ i, 0 ≤ P11 i)
    (h2 : ∀ i, 0 ≤ P01 i) (h3 : ∀ i, 0 ≤ P10 i)
    (h4 : ∀ i, ‖z i‖ ^ 4 ≤ P00 i * P11 i * (P01 i * P10 i)) :
    ((∑ i, (P00 i+P11 i)) + 2*(∑ i, (z i).re))/2 ≤
      ((1 + √2)/4) * ((∑ i, (P00 i+P11 i)) + ∑ i, (P01 i+P10 i)) := by
  let S := ∑ i, (P00 i+P11 i)
  let R := ∑ i, (P01 i+P10 i)
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ => add_nonneg (h0 i) (h1 i))
  have hr : 0 ≤ R := Finset.sum_nonneg (fun i _ => add_nonneg (h2 i) (h3 i))
  have hsum : 2*(∑ i, (z i).re) ≤ √S * √R := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, √(P00 i+P11 i) * √(P01 i+P10 i) := Finset.sum_le_sum (fun i _ =>
        coherence_from_four_populations _ _ _ _ _ (h0 i) (h1 i) (h2 i) (h3 i) (h4 i))
      _ ≤ _ := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => add_nonneg (h0 i) (h1 i))
        (fun i => add_nonneg (h2 i) (h3 i))
  have hsq : (S-R + 2*(√S * √R))^2 ≤ (√2 * (S+R))^2 := by
    have hnorm : (√S * √R)^2 = S*R := by rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hr]
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith [sq_nonneg (S-R-2*(√S * √R))]
  have hlin : S-R + 2*(√S * √R) ≤ √2 * (S+R) := by
    by_cases hnonneg : 0 ≤ S-R + 2*(√S * √R)
    · exact (sq_le_sq₀ hnonneg (by positivity)).mp hsq
    · exact (le_of_not_ge hnonneg).trans (by positivity)
  change (S + 2*(∑ i, (z i).re))/2 ≤ ((1+√2)/4)*(S+R)
  linarith

/-- Bell fidelity after one successful bilateral recurrence on isotropic qubit pairs. -/
noncomputable def recurrence (f : ℝ) : ℝ := (10*f^2-2*f+1)/(8*f^2-4*f+5)

theorem recurrence_gain (f : ℝ) :
    recurrence f - f = ((1-f)*(2*f-1)*(4*f-1))/(8*f^2-4*f+5) := by
  have hp : 0 < 8*f^2-4*f+5 := by nlinarith [sq_nonneg (f-1/4)]
  rw [eq_div_iff hp.ne']
  unfold recurrence
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  ring

theorem recurrence_crosses (f cap : ℝ) (hf : (1/2 : ℝ) < f) (hc : cap < 1) :
    ∃ n : ℕ, cap < (recurrence^[n]) f := by
  by_contra! h
  let δ := (1-cap)*(2*f-1)*(4*f-1)/9
  have hδ : 0 < δ := div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
  have step (x : ℝ) (hfx : f ≤ x) (hxc : x ≤ cap) : x + δ ≤ recurrence x := by
    have hd : 0 < 8*x^2-4*x+5 := by nlinarith [sq_nonneg (x-1/4)]
    have hbound : 8*x^2-4*x+5 ≤ 9 := by
      have hx : 0 ≤ x := by linarith
      nlinarith [mul_nonneg hx (show 0 ≤ 1-x by linarith)]
    have hnum : (1-cap)*(2*f-1)*(4*f-1) ≤ (1-x)*(2*x-1)*(4*x-1) := by
      have hcx : 0 ≤ 1-x := by linarith
      have hfx' : 0 ≤ 2*x-1 := by linarith
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) hcx)
        (by linarith) (by linarith) (mul_nonneg hcx hfx')
    have hh : δ ≤ recurrence x-x := by
      rw [recurrence_gain, le_div_iff₀ hd]
      calc
        δ * (8*x^2-4*x+5) ≤ δ*9 := mul_le_mul_of_nonneg_left hbound hδ.le
        _ = (1-cap)*(2*f-1)*(4*f-1) := by dsimp [δ]; ring
        _ ≤ _ := hnum
    linarith
  have grow : ∀ n : ℕ, f + (n : ℝ)*δ ≤ (recurrence^[n]) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      have hfn : f ≤ (recurrence^[n]) f := by
        have : 0 ≤ (n : ℝ)*δ := by positivity
        linarith
      linarith [step _ hfn (h n)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((cap-f)/δ)
  have := (div_lt_iff₀ hδ).mp hn
  linarith [grow n, h n]

end WernerStage7Scalars
