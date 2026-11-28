import Stage7Seed
import Stage7LegacyLifting

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage7

private theorem werner8_pt_entry (p q : Pair 8) : transposeRight werner8Pair p q =
    (23/1448 : ℂ) * ((-3/23 : ℂ)*WernerStage4.phi p q+WernerStage4.unitEntry p q) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [transposeRight, werner8Pair, swapMatrix, delta, WernerStage4.phi, WernerStage4.unitEntry,
    Matrix.one_apply, Prod.mk.injEq, eq_comm]
  split_ifs <;> norm_num

/-- The repository's exact partial-trace form is the expectation of the transposed state. -/
theorem werner8_Q_expectation (k : ℕ) (X : Square (Fin (8^k))) :
    let Y := X.submatrix (wordIndex 8 k) (wordIndex 8 k)
    let ψ : Index 8 k × Index 8 k → ℂ := fun x => Y x.1 x.2
    star ψ ⬝ᵥ ((transposeRight (rhoCopies k)).mulVec ψ) = (23/1448 : ℂ)^k * (Q_dk 8 k (-3/23) X : ℂ) := by
  let Y := X.submatrix (wordIndex 8 k) (wordIndex 8 k)
  let e := WernerStage4.unzip (d := 8) (k := k)
  let ξ : Index 8 k × Index 8 k → ℂ := fun x => Y x.1 x.2
  let H : WernerStage4.Word 8 k → WernerStage4.Word 8 k → ℂ :=
    fun a b => ∏ i, ((-3/23 : ℂ)*WernerStage4.phi (a i) (b i)+WernerStage4.unitEntry (a i) (b i))
  have hEntry (a b : WernerStage4.Word 8 k) :
      transposeRight (rhoCopies k) (e a) (e b) = (23/1448 : ℂ)^k * H a b := by
    change (∏ i, transposeRight werner8Pair (a i) (b i)) = _
    simp only [werner8_pt_entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, H]
  have hf : WernerStage4.form (WernerStage4.vector Y) H = (Q_dk 8 k (-3/23) X : ℂ) := by
    have hH : H = (fun a b => ∏ i, (((-3/23 : ℝ) : ℂ) *
        WernerStage4.phi (a i) (b i)+WernerStage4.unitEntry (a i) (b i))) := by
      unfold H
      funext a b
      push_cast
      rfl
    rw [hH, WernerStage4.form_Q] <;> rfl
  change (star ξ ⬝ᵥ ((transposeRight (rhoCopies k)).mulVec ξ)) = _
  rw [← hf]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ b, star (ξ (e a)) * (transposeRight (rhoCopies k) (e a) (e b) * ξ (e b)) := by
      rw [← e.sum_comp (fun p => ∑ q, star (ξ p) * (transposeRight (rhoCopies k) p q * ξ q))]
      exact Finset.sum_congr rfl (fun a _ => (e.sum_comp _).symm)
    _ = _ := by
      unfold WernerStage4.form
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hEntry]
      change star (WernerStage4.vector Y a) * ((23/1448 : ℂ)^k * H a b * WernerStage4.vector Y b) =
        (23/1448 : ℂ)^k * (star (WernerStage4.vector Y a) * (H a b * WernerStage4.vector Y b))
      ring

theorem seed_from_negative_Q (k : ℕ) (hρ : (rhoCopies k).PosSemidef)
    (X : Square (Fin (8^k))) (hr : X.rank ≤ 2) (hQ : Q_dk 8 k (-3/23) X < 0) :
    ∃ A B : LocalFilter k, 0 < (krausBranch A B).trace.re ∧
      (krausBranch A B).trace.re / 2 < bellNumerator (krausBranch A B) := by
  let Y := X.submatrix (wordIndex 8 k) (wordIndex 8 k)
  have hrY : Y.rank ≤ 2 := (Matrix.rank_submatrix_le _ _ _).trans hr
  have h := werner8_Q_expectation k X
  have hn : (star (fun x : Index 8 k × Index 8 k => Y x.1 x.2) ⬝ᵥ
      ((transposeRight (rhoCopies k)).mulVec (fun x => Y x.1 x.2))).re < 0 := by
    rw [h, show (23/1448 : ℂ)^k = (((23/1448 : ℝ)^k : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (pow_pos (by norm_num) _) hQ
  exact seed_from_negative_rank_two (rhoCopies k) hρ Y hrY hn

end WernerStage7
