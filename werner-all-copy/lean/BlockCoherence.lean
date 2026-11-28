import Proofs
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder

namespace WernerStage7

set_option backward.isDefEq.respectTransparency false

def sesq {ι : Type*} [Fintype ι] (M : Square ι) (x y : ι → ℂ) : ℂ :=
  star x ⬝ᵥ M.mulVec y

theorem psd_2x2_coherence (M : Square (Fin 2)) (hM : M.PosSemidef) :
    Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  have hm := (Complex.nonneg_iff.mp hM.det_nonneg).1
  rw [Matrix.det_fin_two] at hm
  have h₀ := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).2
  have h₁ := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).2
  have h₁₀ : M 1 0 = star (M 0 1) := by
    exact (congrFun (congrFun hM.isHermitian.eq 1) 0).symm
  have hre : (star (M 0 1)).re = (M 0 1).re := rfl
  have him : (star (M 0 1)).im = -(M 0 1).im := rfl
  rw [h₁₀, Complex.sub_re, Complex.mul_re, ← h₀, ← h₁,
    mul_zero, sub_zero, Complex.mul_re, hre, him] at hm
  rw [Complex.normSq_apply]
  linarith

theorem block_scalar_coherence {ι : Type*} [Fintype ι]
    (A B C D : Square ι) (h : (fromBlocks A B C D).PosSemidef) (x y : ι → ℂ) :
    ‖sesq B x y‖ ≤ Real.sqrt ((sesq A x x).re * (sesq D y y).re) := by
  let V : Matrix (Fin 2) (ι ⊕ ι) ℂ := fun i j =>
    if i = 0 then Sum.elim (fun k => star (x k)) (fun _ => 0) j
    else Sum.elim (fun _ => 0) (fun k => star (y k)) j
  let P := V * fromBlocks A B C D * Vᴴ
  have hP := h.mul_mul_conjTranspose_same V
  have hn : (1 : Fin 2) ≠ 0 := by decide
  have hentry₀₀ : P 0 0 = sesq A x x := by
    simp only [P, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      ite_true, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      zero_mul, star_star, star_zero, mul_zero, Finset.sum_const_zero, add_zero,
      sesq, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hentry₀₁ : P 0 1 = sesq B x y := by
    simp only [P, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      ite_true, hn, ite_false, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      zero_mul, star_star, star_zero, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero, sesq, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hentry₁₁ : P 1 1 = sesq D y y := by
    simp only [P, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      hn, ite_false, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
      zero_mul, star_star, star_zero, mul_zero, Finset.sum_const_zero,
      zero_add, sesq, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound := psd_2x2_coherence P hP
  rw [hentry₀₀, hentry₀₁, hentry₁₁, ← Complex.sq_norm] at hbound
  exact Real.le_sqrt_of_sq_le hbound

private theorem sesq_add {ι : Type*} [Fintype ι] (A B : Square ι) (x y : ι → ℂ) :
    sesq (A+B) x y = sesq A x y + sesq B x y := by
  simp only [sesq, Matrix.add_mulVec, dotProduct_add]

private theorem split_outer {ι : Type*} (v w : ι → ℂ) :
    outer (v+w) (v+w) = outer v v + outer w w + outer w v + outer v w := by
  apply Matrix.ext
  intro i j
  change (v i+w i) * star (v j+w j) =
    v i * star (v j) + w i * star (w j) + w i * star (v j) + v i * star (w j)
  rw [star_add]
  ring

private theorem mapped_gram {ι η : Type*}
    (C : Square ι →ₗ[ℂ] Square η) (hp : CompletelyPositiveOnTwoBlocks C) (x y : ι → ℂ) :
    (fromBlocks (C (outer x x)) (C (outer x y)) (C (outer y x)) (C (outer y y))).PosSemidef := by
  apply hp
  convert posSemidef_vecMulVec_self_star (Sum.elim x y) using 1
  ext (i|i) (j|j) <;> rfl

theorem weak_coherence_of_split {ι η : Type*} [Fintype η]
    (C : Square ι →ₗ[ℂ] Square η) (hp : CompletelyPositiveOnTwoBlocks C)
    (u v : ι → ℂ) (x y : η → ℂ) (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h10 : 0 ≤ p10)
    (hR : let w := u-v
      (fromBlocks (C (outer w w)) (C (outer v w))
        (C (outer w v)) (C (outer v v))).PosSemidef)
    (ha0 : (sesq (C (outer v v)) x x).re ≤ p00)
    (ha1 : (sesq (C (outer v v)) y y).re ≤ p01)
    (hb0 : (sesq (C (outer (u-v) (u-v))) x x).re ≤ p10)
    (hb1 : (sesq (C (outer (u-v) (u-v))) y y).re ≤ p11) :
    ‖sesq (C (outer u u)) x y‖ ≤
      Real.sqrt (p00 * p01) + Real.sqrt (p10 * p11) + 2 * Real.sqrt (p01 * p10) := by
  let w := u-v
  let A := C (outer v v)
  let B := C (outer w w)
  let T := C (outer w v)
  let S := C (outer v w)
  have hA : A.PosSemidef := (mapped_gram C hp v v).submatrix Sum.inl
  have hB : B.PosSemidef := (mapped_gram C hp w w).submatrix Sum.inl
  have ha0n : 0 ≤ (sesq A x x).re := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
  have ha1n : 0 ≤ (sesq A y y).re := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg y)).1
  have hb0n : 0 ≤ (sesq B x x).re := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg x)).1
  have hb1n : 0 ≤ (sesq B y y).re := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg y)).1
  have ba := (block_scalar_coherence A A A A (mapped_gram C hp v v) x y).trans
    (Real.sqrt_le_sqrt (mul_le_mul ha0 ha1 ha1n h00))
  have bb := (block_scalar_coherence B B B B (mapped_gram C hp w w) x y).trans
    (Real.sqrt_le_sqrt (mul_le_mul hb0 hb1 hb1n h10))
  have bt := (block_scalar_coherence B T S A (mapped_gram C hp w v) x y).trans
    (Real.sqrt_le_sqrt (mul_le_mul hb0 ha1 ha1n h10))
  have bs := (block_scalar_coherence B S T A hR x y).trans
    (Real.sqrt_le_sqrt (mul_le_mul hb0 ha1 ha1n h10))
  have hr : C (outer u u) = A+B+T+S := by
    have hu : v+w = u := by dsimp [w]; abel
    conv_lhs => rw [← hu, split_outer]
    simp only [map_add, A, B, T, S]
  rw [hr]
  simp only [sesq_add]
  calc
    _ ≤ ‖sesq A x y‖ + ‖sesq B x y‖ + ‖sesq T x y‖ + ‖sesq S x y‖ := by
      have h₁ := norm_add_le (sesq A x y + sesq B x y + sesq T x y) (sesq S x y)
      have h₂ := norm_add_le (sesq A x y + sesq B x y) (sesq T x y)
      have h₃ := norm_add_le (sesq A x y) (sesq B x y)
      linarith
    _ ≤ _ := by rw [mul_comm p01 p10]; linarith

end WernerStage7
