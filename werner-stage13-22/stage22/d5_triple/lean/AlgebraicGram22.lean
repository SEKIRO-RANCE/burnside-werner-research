module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

public section

open Matrix
open scoped ComplexOrder

namespace WernerStage22

local instance : IsProperStar ℂ where
  eq_zero_of_star_mul_self_eq_zero h := (mul_eq_zero.mp h).elim (star_eq_zero.mp) id

private theorem gram_under_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (M : Matrix ι ι ℂ)
    (h : ∃ G : Matrix κ κ ℂ, M.submatrix e e = Gᴴ * G) :
    ∃ G : Matrix ι ι ℂ, M = Gᴴ * G := by
  obtain ⟨G,hG⟩ := h
  refine ⟨G.submatrix e.symm e.symm, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, ← hG]
  ext i j
  simp [Matrix.submatrix_apply]

private theorem zero_diagonal_column {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {i : ι} (hi : M i i = 0) :
    ∀ j, M j i = 0 := by
  classical
  let e : ι → ℂ := Pi.single (M := fun _ => ℂ) i 1
  have heStar : star e = e := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne hj]
  have he : star e ⬝ᵥ (M *ᵥ e) = 0 := by
    rw [heStar]
    dsimp only [e]
    rw [Matrix.mulVec_single_one, single_one_dotProduct]
    exact hi
  have hzero := hM.dotProduct_mulVec_zero_iff.mp he
  dsimp only [e] at hzero
  rw [Matrix.mulVec_single_one] at hzero
  exact fun j => congrFun hzero j

private theorem gram_block {ι : Type*} [Fintype ι]
    (ih : ∀ A : Matrix ι ι ℂ, A.PosSemidef → ∃ G : Matrix ι ι ℂ, A = Gᴴ * G)
    (M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (hM : M.PosSemidef) :
    ∃ G : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ, M = Gᴴ * G := by
  classical
  let a := M.submatrix Sum.inl Sum.inl
  let b := M.submatrix Sum.inl Sum.inr
  let d := M.submatrix Sum.inr Sum.inr
  let x := (M (.inl ()) (.inl ())).re
  have hBlock : M = fromBlocks a b bᴴ d := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact (congrFun (congrFun hM.isHermitian.eq (.inr i)) (.inl j)).symm
    · rfl
  have ha : a = (x : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    have hx := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := .inl ()))).2
    simp [a, x, Complex.ext_iff, hx]
  have hx : 0 ≤ x := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := .inl ()))).1
  by_cases hz : x = 0
  · have ha0 : a = 0 := by rw [ha, hz, Complex.ofReal_zero, zero_smul]
    have h00 : M (.inl ()) (.inl ()) = 0 := congrFun (congrFun ha0 ()) ()
    have hb0 : b = 0 := by
      ext i j
      cases i
      have he := congrFun (congrFun hM.isHermitian.eq (.inl ())) (.inr j)
      simpa [b, zero_diagonal_column hM h00 (.inr j)] using he.symm
    obtain ⟨G, hG⟩ := ih d (hM.submatrix Sum.inr)
    refine ⟨fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 G, ?_⟩
    rw [hBlock, ha0, hb0, hG]
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    let r : ℂ := (Real.sqrt x : ℂ)
    let C := r • (1 : Matrix Unit Unit ℂ)
    let Q := r⁻¹ • b
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hx').ne'
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hrStar : star r = r := by simp [r]
    have hrSq : r * r = (x : ℂ) := by
      change (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ)
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hx]
    have haPD : a.PosDef := by
      rw [ha]
      exact PosDef.one.smul (Complex.zero_lt_real.mpr hx')
    let : Invertible a := haPD.isUnit.invertible
    have hInv : a⁻¹ = (x : ℂ)⁻¹ • (1 : Matrix Unit Unit ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hxC, one_smul]
    obtain ⟨G, hG⟩ := ih (d - bᴴ * a⁻¹ * b)
      ((Matrix.PosDef.fromBlocks₁₁ b d haPD).mp (hBlock ▸ hM))
    have hC : Cᴴ = C := by
      simp only [C, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hrStar]
    have h00 : C * C = a := by
      dsimp only [C]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hrSq, ← ha]
    have h01 : C * Q = b := by
      dsimp only [C, Q]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hr, one_smul]
    have h10 : Qᴴ * C = bᴴ := by
      simpa only [Matrix.conjTranspose_mul, hC] using congrArg Matrix.conjTranspose h01
    have h11 : Qᴴ * Q = bᴴ * a⁻¹ * b := by
      dsimp only [Q]
      rw [Matrix.conjTranspose_smul, star_inv₀, hrStar, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← mul_inv, hrSq, hInv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    refine ⟨fromBlocks C Q 0 G, ?_⟩
    rw [hBlock, fromBlocks_conjTranspose, fromBlocks_multiply, hC]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      h00, h01, h10, h11, ← hG]
    abel

private theorem gram_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosSemidef) :
    ∃ G : Matrix (Fin n) (Fin n) ℂ, M = Gᴴ * G := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin n))).trans finSumFinEquiv).trans
        (finCongr (Nat.add_comm 1 n))
    exact gram_under_equiv e M (gram_block ih _ (hM.submatrix e))

theorem algebraic_positive_gram {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) : ∃ G : Matrix ι ι ℂ, M = Gᴴ * G :=
  gram_under_equiv (Fintype.equivFin ι).symm M (gram_fin _ _ (hM.submatrix (Fintype.equivFin ι).symm))

end WernerStage22
