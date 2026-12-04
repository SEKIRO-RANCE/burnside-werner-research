module

public import RectangularAllCopies22
public import ScalarBell22
public import ScalarPurification22
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

namespace WernerStage13
end WernerStage13

open Matrix
open scoped BigOperators ComplexOrder Kronecker Complex.SMul

namespace WernerStage22

open WernerStage7 (choiAction outer sesq transposeInput PowerIndex tensorPower wordPower choiShuffle population)
open WernerStage8 (Square Pair Index Qubit LocalFilter rhoW IsState IsNPT MainA MainB swapMatrix
  normalization normalization_pos werner_state_valid_and_npt tensorPower_pair_word)
open WernerStage13 (rectangularProductChoi)

attribute [local instance] WernerStage7.powerIndexFintype
set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage7.Pair WernerStage8.Square
  WernerStage8.Pair WernerStage8.Index WernerStage8.Qubit WernerStage8.LocalFilter

set_option backward.isDefEq.respectTransparency false

private theorem sesq_reindex {ι η : Type*} [Fintype ι] [Fintype η]
    (e : ι ≃ η) (M : Square η) (x y : η → ℂ) :
    sesq (M.submatrix e e) (x ∘ e) (y ∘ e) = sesq M x y := by
  change (∑ i, star (x (e i)) * (∑ j, M (e i) (e j) * y (e j))) =
    (∑ i, star (x i) * (∑ j, M i j * y j))
  calc
    _ = ∑ i, star (x (e i)) * (∑ j : η, M (e i) j * y j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∑ j, M (e i) (e j) * y (e j)) = ∑ j, M (e i) j * y j from
        Equiv.sum_comp e (fun j : η => M (e i) j * y j)]
    _ = _ := Equiv.sum_comp e (fun i : η => star (x i) * (∑ j : η, M i j * y j))

private theorem branch_entry {d n : ℕ} (S : Square (Index d n × Index d n))
    (A B : LocalFilter d n) (r s : Qubit) :
    ((A ⊗ₖ B) * S * (A ⊗ₖ B)ᴴ) r s =
      sesq S (productKet (fun p => star (A r.1 p)) (fun p => star (B r.2 p)))
        (productKet (fun p => star (A s.1 p)) (fun p => star (B s.2 p))) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sesq, dotProduct,
    Matrix.mulVec, Pi.star_apply, productKet, star_mul, star_star, Matrix.kroneckerMap_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem word_branch {p d : ℕ}
    (L M : Square (Fin p × Fin d)) (hL : L.PosDef) (hM : M.PosSemidef)
    (Q : Square (Pair p × Pair d)) (u : Pair p → ℂ)
    (hP : (rectangularProductChoi L M + Q).PosSemidef)
    (hD : (rectangularProductChoi L M - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (rectangularProductChoi L M - Q) (i,a) (j,b) * star (u j) = 0)
    (n : ℕ) (A B : LocalFilter d n) :
    let R := choiAction (rectangularProductChoi L M) (outer u u)
    BellWeakBranch ((A ⊗ₖ B) * scalarWordCopies R n * (A ⊗ₖ B)ᴴ) := by
  let R := choiAction (rectangularProductChoi L M) (outer u u)
  let e := wordPower (Fin d) n
  let e₂ := e.prodCongr e
  let S := (tensorPower R n).submatrix (choiShuffle n) (choiShuffle n)
  let x (i : Fin 2) (r : PowerIndex (Fin d) n) := star (A i (e.symm r))
  let y (j : Fin 2) (r : PowerIndex (Fin d) n) := star (B j (e.symm r))
  have hKeys (r : Qubit) : productKet (x r.1) (y r.2) ∘ e₂ =
      productKet (fun u => star (A r.1 u)) (fun u => star (B r.2 u)) := by
    funext t
    simp [e₂, x, y, productKet]
  have hWords : S.submatrix e₂ e₂ = scalarWordCopies R n := by
    unfold scalarWordCopies
    change (tensorPower R n).submatrix (WernerStage8.copyShuffle d n)
      (WernerStage8.copyShuffle d n) = _
    exact tensorPower_pair_word (d := d) R n
  have hEntry (r s : Qubit) :
      ((A ⊗ₖ B) * scalarWordCopies R n * (A ⊗ₖ B)ᴴ) r s =
      sesq S (productKet (x r.1) (y r.2)) (productKet (x s.1) (y s.2)) := by
    rw [← hWords, branch_entry, ← hKeys r, ← hKeys s, sesq_reindex]
  have h := rectangular_weak_all_copies L M hL hM Q u hP hD hQ hk n (x 0) (x 1) (y 0) (y 1)
  let T := (A ⊗ₖ B) * scalarWordCopies R n * (A ⊗ₖ B)ᴴ
  change ‖T (0,0) (1,1)‖ ≤
    Real.sqrt (population T 0 0 * population T 0 1) + Real.sqrt (population T 1 0 * population T 1 1) +
      2 * Real.sqrt (population T 0 1 * population T 1 0)
  simpa only [T, population, hEntry] using h

theorem rectangular_werner_main {p d : ℕ} (hd : 2 ≤ d) (α s : ℝ)
    (hα₀ : -1 ≤ α) (hα₁ : α < -(1 : ℝ)/d) (hs : 0 < s)
    (L M : Square (Fin p × Fin d)) (Q : Square (Pair p × Pair d)) (u : Pair p → ℂ)
    (hL : L.PosDef) (hM : M.PosSemidef)
    (hP : (rectangularProductChoi L M + Q).PosSemidef)
    (hD : (rectangularProductChoi L M - Q).PosSemidef)
    (hQ : (transposeInput Q).PosSemidef)
    (hk : ∀ i a b, ∑ j, (rectangularProductChoi L M - Q) (i,a) (j,b) * star (u j) = 0)
    (himage : choiAction (rectangularProductChoi L M) (outer u u) =
      s • ((1 : Square (Pair d)) + α • swapMatrix d)) :
    IsState (rhoW d α) ∧ IsNPT (rhoW d α) ∧ MainA d α ∧ MainB d α := by
  obtain ⟨_, hstate, hnpt, _, _⟩ := werner_state_valid_and_npt d hd α hα₀ hα₁
  have hn := normalization_pos hd hα₀
  have hr : 0 < s * normalization d α := mul_pos hs hn
  have hscale : choiAction (rectangularProductChoi L M) (outer u u) =
      ((s * normalization d α : ℝ) : ℂ) • rhoW d α := by
    rw [himage, rhoW]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    have hc : (normalization d α : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let z : ℂ := ((1 : Square (Pair d)) + α • swapMatrix d) i j
    change (s : ℂ) * z = ((s : ℂ) * (normalization d α : ℂ)) * ((normalization d α : ℂ)⁻¹ * z)
    rw [mul_assoc (s : ℂ), ← mul_assoc (normalization d α : ℂ), mul_inv_cancel₀ hc, one_mul]
  have hA : MainA d α := by
    apply mainA_of_weak_scalar (fun k _ => rho_copies_posSemidef hstate.1 k)
    intro k _ A B
    exact weak_branch_of_scaled_words hr hscale A B (word_branch L M hL hM Q u hP hD hQ hk k A B)
  exact ⟨hstate, hnpt, hA, mainA_implies_mainB hn hstate.1 hA⟩

end WernerStage22
