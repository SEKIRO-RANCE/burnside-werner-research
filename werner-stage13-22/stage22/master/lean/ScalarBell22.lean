module

public import ScalarCoherence22
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

namespace WernerStage7Scalars
end WernerStage7Scalars

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage8.Square WernerStage8.Pair WernerStage8.Index
  WernerStage8.LocalFilter WernerStage8.Qubit

namespace WernerStage22

open WernerStage8 (Index Pair Square LocalFilter Qubit rhoCopies rhoW krausBranch separableOutput
  bellNumerator bellBound MainA)
open WernerStage7 (population branchCoherence)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {d : ℕ}

/-- Scalar coherence inequality for one product filter. -/
@[expose] def BellWeakBranch (T : Square Qubit) : Prop :=
  ‖T (0,0) (1,1)‖ ≤
    Real.sqrt (population T 0 0 * population T 0 1) +
    Real.sqrt (population T 1 0 * population T 1 1) +
    2 * Real.sqrt (population T 0 1 * population T 1 0)

def wordGroup (n k : ℕ) : Index d (n*k) ≃ (Fin n → Index d k) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    change x (finProdFinEquiv ((finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)) = x i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv x := by
    funext i j
    change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = x i j
    rw [Equiv.symm_apply_apply]

def filterTensor {k : ℕ} (A : LocalFilter d k) (n : ℕ) : LocalFilter d (n*k) :=
  fun x p => ∏ i : Fin n, A x (wordGroup n k p i)

def pairGroup (n k : ℕ) :
    (Index d (n*k) × Index d (n*k)) ≃ (Fin n → Index d k × Index d k) where
  toFun x i := (wordGroup n k x.1 i, wordGroup n k x.2 i)
  invFun x := ((wordGroup n k).symm (fun i => (x i).1), (wordGroup n k).symm (fun i => (x i).2))
  left_inv x := by
    rcases x with ⟨x,y⟩
    simp
  right_inv x := by
    funext i
    change (wordGroup n k ((wordGroup n k).symm fun i => (x i).1) i,
      wordGroup n k ((wordGroup n k).symm fun i => (x i).2) i) = x i
    simp

theorem rhoCopies_group (α : ℝ) (n k : ℕ) (p q : Index d (n*k) × Index d (n*k)) :
    rhoCopies d (n*k) α p q = ∏ i : Fin n, rhoCopies d k α (pairGroup n k p i) (pairGroup n k q i) := by
  change (∏ i : Fin (n*k), (rhoW d α) (p.1 i,p.2 i) (q.1 i,q.2 i)) =
    ∏ i : Fin n, ∏ j : Fin k, (rhoW d α)
      (p.1 (finProdFinEquiv (i,j)),p.2 (finProdFinEquiv (i,j)))
      (q.1 (finProdFinEquiv (i,j)),q.2 (finProdFinEquiv (i,j)))
  let g (i : Fin (n*k)) := (rhoW d α) (p.1 i,p.2 i) (q.1 i,q.2 i)
  calc
    _ = ∏ i : Fin n × Fin k, g (finProdFinEquiv i) := (Equiv.prod_comp finProdFinEquiv g).symm
    _ = _ := Fintype.prod_prod_type (fun i : Fin n × Fin k => g (finProdFinEquiv i))

theorem kraus_entry {α : ℝ} {k : ℕ} (A B : LocalFilter d k) (r s : Qubit) :
    krausBranch α A B r s = ∑ q : Index d k × Index d k, ∑ p : Index d k × Index d k,
      A r.1 p.1 * B r.2 p.2 * rhoCopies d k α p q * star (A s.1 q.1 * B s.2 q.2) := by
  change (∑ q : Index d k × Index d k, (∑ p : Index d k × Index d k,
      A r.1 p.1 * B r.2 p.2 * rhoCopies d k α p q) * star (A s.1 q.1 * B s.2 q.2)) = _
  simp only [Finset.sum_mul]

theorem kraus_tensor_entry {α : ℝ} {k : ℕ} (A B : LocalFilter d k) (n : ℕ) (r s : Qubit) :
    krausBranch α (filterTensor A n) (filterTensor B n) r s = (krausBranch α A B r s) ^ n := by
  let κ := Index d k × Index d k
  let f (q p : κ) : ℂ :=
    A r.1 p.1 * B r.2 p.2 * rhoCopies d k α p q * star (A s.1 q.1 * B s.2 q.2)
  let e := pairGroup (d := d) n k
  have hprod (q p : Index d (n*k) × Index d (n*k)) :
      filterTensor A n r.1 p.1 * filterTensor B n r.2 p.2 * rhoCopies d (n*k) α p q *
        star (filterTensor A n s.1 q.1 * filterTensor B n s.2 q.2) =
      ∏ i : Fin n, f (e q i) (e p i) := by
    rw [rhoCopies_group]
    change ((∏ i : Fin n, A r.1 ((e p i).1)) * (∏ i : Fin n, B r.2 ((e p i).2))) *
      (∏ i : Fin n, rhoCopies d k α (e p i) (e q i)) *
      star ((∏ i : Fin n, A s.1 ((e q i).1)) * (∏ i : Fin n, B s.2 ((e q i).2))) = _
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    change _ * starRingEnd ℂ (∏ i : Fin n, A s.1 ((e q i).1) * B s.2 ((e q i).2)) = _
    rw [map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [kraus_entry, kraus_entry]
  simp only [hprod]
  change (∑ q, ∑ p, ∏ i : Fin n, f (e q i) (e p i)) = (∑ q, ∑ p, f q p) ^ n
  have hsumq : (∑ q, ∑ p, ∏ i : Fin n, f (e q i) (e p i)) =
      ∑ q : Fin n → κ, ∑ p, ∏ i : Fin n, f (q i) (e p i) :=
    Equiv.sum_comp e (fun q : Fin n → κ => ∑ p : Index d (n*k) × Index d (n*k),
      ∏ i : Fin n, f (q i) (e p i))
  rw [hsumq]
  calc
    _ = ∑ q : Fin n → κ, ∑ p : Fin n → κ, ∏ i : Fin n, f (q i) (p i) := by
      apply Finset.sum_congr rfl
      intro q _
      exact Equiv.sum_comp e (fun p : Fin n → κ => ∏ i : Fin n, f (q i) (p i))
    _ = ∑ q : Fin n → κ, ∏ i : Fin n, ∑ p : κ, f (q i) p := by
      apply Finset.sum_congr rfl
      intro q _
      exact (Fintype.prod_sum (fun i : Fin n => fun p : κ => f (q i) p)).symm
    _ = ∏ _i : Fin n, ∑ q : κ, ∑ p : κ, f q p :=
      (Fintype.prod_sum (fun _i : Fin n => fun q : κ => ∑ p : κ, f q p)).symm
    _ = _ := by simp

private noncomputable def scale (r : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.sqrt r else Real.sqrt r⁻¹

noncomputable def scaleAlice {k : ℕ} (r : ℝ) (A : LocalFilter d k) : LocalFilter d k :=
  fun i x => (scale r i : ℂ) * A i x

private theorem scale_alice_apply {α : ℝ} {k : ℕ} (r : ℝ) (A B : LocalFilter d k) (x y : Qubit) :
    krausBranch α (scaleAlice r A) B x y =
      ((scale r x.1 * scale r y.1 : ℝ) : ℂ) * krausBranch α A B x y := by
  rw [kraus_entry, kraus_entry]
  simp only [scaleAlice, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [star_mul, hstar]
  ring

private theorem scale_alice_diag {α : ℝ} {k : ℕ} (r : ℝ) (hr : 0 < r) (A B : LocalFilter d k)
    (i j : Fin 2) : population (krausBranch α (scaleAlice r A) B) i j =
      (if i = 0 then r else r⁻¹) * population (krausBranch α A B) i j := by
  rw [population, scale_alice_apply]
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
  have hh : scale r i * scale r i = if i = 0 then r else r⁻¹ := by
    by_cases hi : i = 0
    · simpa only [scale, hi, ite_true, ← pow_two] using Real.sq_sqrt hr.le
    · simpa only [scale, hi, ite_false, ← pow_two] using Real.sq_sqrt (inv_nonneg.mpr hr.le)
  rw [hh]
  rfl

private theorem scale_alice_off_diag {α : ℝ} {k : ℕ} (r : ℝ) (hr : 0 < r) (A B : LocalFilter d k) :
    krausBranch α (scaleAlice r A) B (0,0) (1,1) = krausBranch α A B (0,0) (1,1) := by
  rw [scale_alice_apply]
  have hx : scale r 0 * scale r 1 = 1 := by
    simp only [scale, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one]
  change ((scale r 0 * scale r 1 : ℝ) : ℂ) * _ = _
  simp [hx]

private theorem population_nonneg {α : ℝ} {k : ℕ} (hρ : (rhoCopies d k α).PosSemidef) (A B : LocalFilter d k) (i j : Fin 2) :
    0 ≤ population (krausBranch α A B) i j :=
  (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (A ⊗ₖ B)).diag_nonneg).1

private theorem diagonal_tensor {α : ℝ} {k : ℕ} (hρ : (rhoCopies d k α).PosSemidef) (A B : LocalFilter d k) (n : ℕ) (i j : Fin 2) :
    population (krausBranch α (filterTensor A n) (filterTensor B n)) i j =
      population (krausBranch α A B) i j ^ n := by
  rw [population, kraus_tensor_entry]
  have h := (hρ.mul_mul_conjTranspose_same (A ⊗ₖ B)).diag_nonneg (i := (i,j))
  have h' : ((population (krausBranch α A B) i j : ℝ) : ℂ) = krausBranch α A B (i,j) (i,j) := by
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

theorem weak_branch_pos_smul {r : ℝ} (hr : 0 < r) (T : Square Qubit) :
    BellWeakBranch ((r : ℂ) • T) ↔ BellWeakBranch T := by
  unfold BellWeakBranch population
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    sqrt_scale r _ _ hr.le]
  rw [mul_left_comm (2 : ℝ) r, ← mul_add, ← mul_add]
  exact mul_le_mul_iff_of_pos_left hr

@[expose] noncomputable def scalarWordCopies (R : Square (Pair d)) (k : ℕ) :
    Matrix (Index d k × Index d k) (Index d k × Index d k) ℂ :=
  fun p q => ∏ i : Fin k, R (p.1 i,p.2 i) (q.1 i,q.2 i)

theorem word_matrices_scale {α r : ℝ} {R : Square (Pair d)}
    (hR : R = (r : ℂ) • rhoW d α) (k : ℕ) :
    scalarWordCopies R k = ((r ^ k : ℝ) : ℂ) • rhoCopies d k α := by
  rw [hR]
  ext p q
  simp [scalarWordCopies, rhoCopies, Finset.prod_mul_distrib, ← Complex.ofReal_pow]

theorem weak_branch_of_scaled_words {α r : ℝ} {R : Square (Pair d)}
    (hr : 0 < r) (hR : R = (r : ℂ) • rhoW d α) {k : ℕ} (A B : LocalFilter d k)
    (h : BellWeakBranch ((A ⊗ₖ B) * scalarWordCopies R k * (A ⊗ₖ B)ᴴ)) :
    BellWeakBranch (krausBranch α A B) := by
  rw [word_matrices_scale hR, Matrix.mul_smul, Matrix.smul_mul] at h
  exact (weak_branch_pos_smul (pow_pos hr k) _).mp h

private theorem scaled_weak {α : ℝ} {k : ℕ} (A B : LocalFilter d k)
    (hweak : ∀ A B : LocalFilter d k, BellWeakBranch (krausBranch α A B)) :
    let T := krausBranch α A B
    ‖T (0,0) (1,1)‖ ≤
      2 * Real.sqrt (Real.sqrt (population T 0 0 * population T 0 1) *
        Real.sqrt (population T 1 0 * population T 1 1)) +
      2 * Real.sqrt (population T 0 1 * population T 1 0) := by
  let T := krausBranch α A B
  apply scaling_infimum _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  intro r hr
  have h := hweak (scaleAlice r A) B
  unfold BellWeakBranch at h
  simp only [scale_alice_diag r hr, scale_alice_off_diag r hr,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true] at h
  rw [sqrt_scale r _ _ hr.le, sqrt_scale r⁻¹ _ _ (inv_nonneg.mpr hr.le)] at h
  rwa [show r * population T 0 1 * (r⁻¹ * population T 1 0) =
    population T 0 1 * population T 1 0 by field_simp] at h

theorem strong_branch_of_weak {α : ℝ} (hρ : ∀ k : ℕ, 1 ≤ k → (rhoCopies d k α).PosSemidef)
    (hweak : ∀ k : ℕ, 1 ≤ k → ∀ A B : LocalFilter d k, BellWeakBranch (krausBranch α A B))
    (k : ℕ) (hk : 1 ≤ k) (A B : LocalFilter d k) : branchCoherence (krausBranch α A B) := by
  let T := krausBranch α A B
  let K := ‖T (0,0) (1,1)‖
  let a := Real.sqrt (population T 0 0 * population T 1 1)
  let h := Real.sqrt (population T 0 1 * population T 1 0)
  let g := Real.sqrt (Real.sqrt (population T 0 0 * population T 0 1) *
                      Real.sqrt (population T 1 0 * population T 1 1))
  have hp := population_nonneg (hρ k hk) A B
  have hp' := (hρ k hk).mul_mul_conjTranspose_same (A ⊗ₖ B)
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
      simp only [kraus_tensor_entry, norm_pow, diagonal_tensor (hρ k hk)] at hh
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

theorem mainA_of_branch_coherence {α : ℝ}
    (hρ : ∀ k, 1 ≤ k → (rhoCopies d k α).PosSemidef)
    (hcoh : ∀ k, 1 ≤ k → ∀ A B : LocalFilter d k, branchCoherence (krausBranch α A B)) :
    MainA d α := by
  intro k hk m A B _
  let T (i : Fin m) := krausBranch α (A i) (B i)
  let z (i : Fin m) := T i (0,0) (1,1)
  have hPSD (i : Fin m) : (T i).PosSemidef := (hρ k hk).mul_mul_conjTranspose_same _
  have hpop (a b : Fin 2) (i : Fin m) : 0 ≤ population (T i) a b :=
    (Complex.nonneg_iff.mp (hPSD i).diag_nonneg).1
  have hrev (i : Fin m) : (T i (1,1) (0,0)).re = (z i).re := by
    have hh := congrArg (fun M : Square Qubit => (M (0,0) (1,1)).re) (hPSD i).isHermitian.eq
    simpa [Matrix.conjTranspose_apply, z] using hh
  have hbell : bellNumerator (separableOutput α A B) =
      ((∑ i, (population (T i) 0 0 + population (T i) 1 1)) + 2 * ∑ i, (z i).re) / 2 := by
    unfold bellNumerator separableOutput
    simp only [Matrix.sum_apply, Complex.add_re, Complex.re_sum]
    change ((∑ i, population (T i) 0 0) + (∑ i, (z i).re) +
      (∑ i, (T i (1,1) (0,0)).re) + (∑ i, population (T i) 1 1)) / 2 = _
    simp only [hrev, Finset.sum_add_distrib]
    ring
  have htrace : (separableOutput α A B).trace.re =
      (∑ i, (population (T i) 0 0 + population (T i) 1 1)) +
      ∑ i, (population (T i) 0 1 + population (T i) 1 0) := by
    unfold separableOutput Matrix.trace
    simp only [Matrix.diag_apply, Matrix.sum_apply, Complex.add_re, Complex.re_sum,
      Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    change (∑ i, population (T i) 0 0) + (∑ i, population (T i) 1 0) +
      ((∑ i, population (T i) 0 1) + (∑ i, population (T i) 1 1)) = _
    ring
  rw [hbell, htrace, bellBound]
  exact WernerStage7Scalars.aggregate_bell_bound _ _ _ _ z (hpop 0 0) (hpop 1 1)
    (hpop 0 1) (hpop 1 0) (fun i => hcoh k hk (A i) (B i))

theorem mainA_of_weak_scalar {α : ℝ} (hρ : ∀ k : ℕ, 1 ≤ k → (rhoCopies d k α).PosSemidef)
    (hweak : ∀ k : ℕ, 1 ≤ k → ∀ A B : LocalFilter d k, BellWeakBranch (krausBranch α A B)) :
    MainA d α :=
  mainA_of_branch_coherence hρ (strong_branch_of_weak hρ hweak)

#print axioms mainA_of_weak_scalar

end WernerStage22
