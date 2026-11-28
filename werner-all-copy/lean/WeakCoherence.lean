import FilterTensor
import BlockCoherence
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def WeakBranchCoherence (T : Square Qubit) : Prop :=
  ‖T (0,0) (1,1)‖ ≤
    Real.sqrt (population T 0 0 * population T 0 1) +
    Real.sqrt (population T 1 0 * population T 1 1) +
    2 * Real.sqrt (population T 0 1 * population T 1 0)

private noncomputable def scale (r : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.sqrt r else Real.sqrt r⁻¹

noncomputable def scaleAlice {k : ℕ} (r : ℝ) (A : LocalFilter k) : LocalFilter k :=
  fun i x => (scale r i : ℂ) * A i x

private theorem scale_alice_apply {k : ℕ} (r : ℝ) (A B : LocalFilter k) (x y : Qubit) :
    krausBranch (scaleAlice r A) B x y =
      ((scale r x.1 * scale r y.1 : ℝ) : ℂ) * krausBranch A B x y := by
  rw [kraus_entry, kraus_entry]
  simp only [scaleAlice, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [star_mul, hstar]
  ring

private theorem scale_alice_diag {k : ℕ} (r : ℝ) (hr : 0 < r) (A B : LocalFilter k)
    (i j : Fin 2) : population (krausBranch (scaleAlice r A) B) i j =
      (if i = 0 then r else r⁻¹) * population (krausBranch A B) i j := by
  rw [population, scale_alice_apply]
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
  have hh : scale r i * scale r i = if i = 0 then r else r⁻¹ := by
    by_cases hi : i = 0
    · simpa only [scale, hi, ite_true, ← pow_two] using Real.sq_sqrt hr.le
    · simpa only [scale, hi, ite_false, ← pow_two] using Real.sq_sqrt (inv_nonneg.mpr hr.le)
  rw [hh]
  rfl

private theorem scale_alice_off_diag {k : ℕ} (r : ℝ) (hr : 0 < r) (A B : LocalFilter k) :
    krausBranch (scaleAlice r A) B (0,0) (1,1) = krausBranch A B (0,0) (1,1) := by
  rw [scale_alice_apply]
  have hx : scale r 0 * scale r 1 = 1 := by
    simp only [scale, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one]
  change ((scale r 0 * scale r 1 : ℝ) : ℂ) * _ = _
  simp [hx]

private theorem population_nonneg {k : ℕ} (A B : LocalFilter k) (i j : Fin 2) :
    0 ≤ population (krausBranch A B) i j :=
  (Complex.nonneg_iff.mp ((rho_copies_psd k).mul_mul_conjTranspose_same (A ⊗ₖ B)).diag_nonneg).1

private theorem diagonal_tensor {k : ℕ} (A B : LocalFilter k) (n : ℕ) (i j : Fin 2) :
    population (krausBranch (filterTensor A n) (filterTensor B n)) i j =
      population (krausBranch A B) i j ^ n := by
  rw [population, kraus_tensor_entry]
  have h := ((rho_copies_psd k).mul_mul_conjTranspose_same (A ⊗ₖ B)).diag_nonneg (i := (i,j))
  have h' : ((population (krausBranch A B) i j : ℝ) : ℂ) = krausBranch A B (i,j) (i,j) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp h).2
  rw [← h', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma scaling_infimum (u v K h : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : ∀ r : ℝ, 0 < r → K ≤ r*u + r⁻¹*v + 2*h) :
    K ≤ 2 * Real.sqrt (u*v) + 2*h := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    by_contra! hn
    let r := (v+1) / ((K-2*h)/2)
    have hr0 : 0 < r := div_pos (by linarith) (by linarith)
    have hb := hr r hr0
    have hrb : r * ((K-2*h)/2) = v+1 := by
      exact div_mul_cancel₀ _ (by linarith)
    have hb' : r * (K-2*h) ≤ v := by
      have heq : r * (r⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
      have hle := mul_le_mul_of_nonneg_left hb hr0.le
      simp only [hu0, mul_zero, zero_add, mul_add, heq] at hle
      linarith
    linarith
  · by_cases hv0 : v = 0
    · rw [hv0, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
      by_contra! hn
      let r := ((K-2*h)/2) / u
      have hr0 : 0 < r := div_pos (by linarith) (lt_of_le_of_ne hu (Ne.symm hu0))
      have hb := hr r hr0
      have hrb : r * u = (K-2*h)/2 := div_mul_cancel₀ _ hu0
      rw [hrb, hv0, mul_zero, add_zero] at hb
      linarith
    · let g := Real.sqrt (u*v)
      have hg : 0 < g := Real.sqrt_pos_of_pos (mul_pos (lt_of_le_of_ne hu (Ne.symm hu0))
        (lt_of_le_of_ne hv (Ne.symm hv0)))
      have hg2 : g * g = u*v := by dsimp [g]; rw [← pow_two, Real.sq_sqrt (mul_nonneg hu hv)]
      let r := g / u
      have hr0 : 0 < r := div_pos hg (lt_of_le_of_ne hu (Ne.symm hu0))
      have hc1 : r * u = g := div_mul_cancel₀ _ hu0
      have hc2 : r⁻¹ * v = g := by
        apply (mul_right_inj' hr0.ne').mp
        rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
        dsimp [r]
        field_simp
        nlinarith
      have hb := hr r hr0
      rw [hc1, hc2] at hb
      change K ≤ 2*g + 2*h
      linarith

private lemma sqrt_scale (c x y : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((c*x)*(c*y)) = c * Real.sqrt (x*y) := by
  rw [show c*x*(c*y) = c^2*(x*y) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hc]

private theorem scaled_weak {k : ℕ} (A B : LocalFilter k)
    (hweak : ∀ A B : LocalFilter k, WeakBranchCoherence (krausBranch A B)) :
    let T := krausBranch A B
    ‖T (0,0) (1,1)‖ ≤
      2 * Real.sqrt (Real.sqrt (population T 0 0 * population T 0 1) *
        Real.sqrt (population T 1 0 * population T 1 1)) +
      2 * Real.sqrt (population T 0 1 * population T 1 0) := by
  let T := krausBranch A B
  apply scaling_infimum _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  intro r hr
  have h := hweak (scaleAlice r A) B
  unfold WeakBranchCoherence at h
  simp only [scale_alice_diag r hr, scale_alice_off_diag r hr,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true] at h
  rw [sqrt_scale r _ _ hr.le, sqrt_scale r⁻¹ _ _ (inv_nonneg.mpr hr.le)] at h
  rwa [show r * population T 0 1 * (r⁻¹ * population T 1 0) =
    population T 0 1 * population T 1 0 by field_simp] at h

theorem strong_branch_of_weak
    (hweak : ∀ k : ℕ, 1 ≤ k → ∀ A B : LocalFilter k, WeakBranchCoherence (krausBranch A B))
    (k : ℕ) (hk : 1 ≤ k) (A B : LocalFilter k) : branchCoherence (krausBranch A B) := by
  let T := krausBranch A B
  let K := ‖T (0,0) (1,1)‖
  let a := Real.sqrt (population T 0 0 * population T 1 1)
  let h := Real.sqrt (population T 0 1 * population T 1 0)
  let g := Real.sqrt (Real.sqrt (population T 0 0 * population T 0 1) *
                      Real.sqrt (population T 1 0 * population T 1 1))
  have hp := population_nonneg A B
  have hp' := (rho_copies_psd k).mul_mul_conjTranspose_same (A ⊗ₖ B)
  have hd : (T.submatrix (fun i : Fin 2 => (i,i)) (fun i : Fin 2 => (i,i))).PosSemidef :=
    hp'.submatrix _
  have hKa : K ≤ a := Real.le_sqrt_of_sq_le (by
    simpa [K, a, population, ← Complex.sq_norm] using psd_2x2_coherence _ hd)
  have g2 : g^2 = a*h := by
    dsimp [g,a,h]
    rw [Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_mul (mul_nonneg (hp 0 0) (hp 0 1)), ← Real.sqrt_mul (mul_nonneg (hp 0 0) (hp 1 1))]
    exact congrArg Real.sqrt (by ring)
  have hKg : K ≤ g := by
    apply WernerStage7Scalars.coherence_amplification (fun _ => 1) (norm_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hKa g2
    · intro r hr
      exact ⟨0, fun n _ => one_le_pow₀ hr.le⟩
    · intro n hn
      have hkn : 1 ≤ n*k := Nat.mul_pos (by omega) (by omega)
      have hh := scaled_weak (filterTensor A n) (filterTensor B n) (hweak (n*k) hkn)
      simp only [kraus_tensor_entry, norm_pow, diagonal_tensor] at hh
      have sage (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
          Real.sqrt (x^n * y^n) = (Real.sqrt (x*y)) ^ n := by
        rw [← mul_pow]
        clear hh hkn hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Real.sqrt_mul (pow_nonneg (mul_nonneg hx hy) _), ih, pow_succ]
      change K^n ≤ 2*g^n + 2*1*h^n
      simp only [mul_one]
      dsimp [g,h]
      simpa only [sage _ _ (hp 0 0) (hp 0 1), sage _ _ (hp 1 0) (hp 1 1),
        sage _ _ (hp 0 1) (hp 1 0), sage _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] using hh
  unfold branchCoherence
  apply (pow_le_pow_left₀ (show 0 ≤ K from norm_nonneg _) hKg 4).trans
  rw [show g^4 = (g^2)^2 by ring, g2, mul_pow]
  dsimp [a,h]
  rw [Real.sq_sqrt (mul_nonneg (hp 0 0) (hp 1 1)), Real.sq_sqrt (mul_nonneg (hp 0 1) (hp 1 0))]

theorem mainA_of_weak
    (hweak : ∀ k : ℕ, 1 ≤ k → ∀ A B : LocalFilter k, WeakBranchCoherence (krausBranch A B)) : MainA :=
  mainA_of_branch_coherence (fun k _ => rho_copies_psd k) (strong_branch_of_weak hweak)

end WernerStage7
