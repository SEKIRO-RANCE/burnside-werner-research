module

public import D5TransferImports20
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace WernerStage7
end WernerStage7

namespace WernerStage8
end WernerStage8

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace WernerStage22

local instance : IsProperStar ℂ where
  eq_zero_of_star_mul_self_eq_zero h := (mul_eq_zero.mp h).elim (star_eq_zero.mp) id

set_option allowUnsafeReducibility true in
attribute [local reducible] WernerStage7.Square WernerStage7.Pair WernerStage7.Qubit
  WernerStage8.Square WernerStage8.Index WernerStage8.LocalFilter WernerStage8.Pair WernerStage8.Qubit

set_option backward.isDefEq.respectTransparency false

private theorem psd_eq_zero_of_trace_re_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (htrace : M.trace.re = 0) : M = 0 := by
  classical
  have hd (j : ι) := Complex.nonneg_iff.mp (hM.diag_nonneg (i := j))
  have hs : (∑ j : ι, (M j j).re) = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htrace
  apply Matrix.ext
  intro i j
  have hdj : M j j = 0 := Complex.ext
    (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun k => (hd k).1).mp hs) j) (hd j).2.symm
  let e : ι → ℂ := Pi.single (M := fun _ => ℂ) j 1
  have hx : star e ⬝ᵥ (M *ᵥ e) = 0 := by
    dsimp only [e]
    rw [← Pi.single_star, star_one, Matrix.mulVec_single_one, single_one_dotProduct]
    exact hdj
  have hz := hM.dotProduct_mulVec_zero_iff.mp hx
  dsimp only [e] at hz
  rw [Matrix.mulVec_single_one] at hz
  exact congrFun hz i

private theorem seed_from_negative_rank_two_algebraic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix (ι × ι) (ι × ι) ℂ) (hR : R.PosSemidef) (X : Matrix ι ι ℂ) (hr : X.rank ≤ 2)
    (hn : let ψ : ι × ι → ℂ := fun x => X x.1 x.2
      (star ψ ⬝ᵥ ((WernerStage7.transposeRight R).mulVec ψ)).re < 0) :
    ∃ A B : Matrix (Fin 2) ι ℂ,
      let T := (A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ
      0 < T.trace.re ∧ T.trace.re / 2 < WernerStage7.bellNumerator T := by
  obtain ⟨u, v, hx⟩ := WernerStage7RankTwo.factor_rank_two X hr
  let A : Matrix (Fin 2) ι ℂ := fun i j => star (u i j)
  let B : Matrix (Fin 2) ι ℂ := fun i j => if i = 0 then -v 1 j else v 0 j
  let T := (A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ
  let s := WernerStage7.singletVec
  have hT : T.PosSemidef := hR.mul_mul_conjTranspose_same _
  have he : (A ⊗ₖ B.map star)ᴴ.mulVec s = fun x : ι × ι => X x.1 x.2 := by
    funext x
    rw [hx x.1 x.2]
    simp [A, B, s, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, WernerStage7.singletVec, WernerStage7.singletInt]
  have htrace : (star s ⬝ᵥ ((WernerStage7.transposeRight T).mulVec s)).re =
      T.trace.re - 2 * WernerStage7.bellNumerator T := by
    simp [s, WernerStage7.singletVec, WernerStage7.singletInt, dotProduct, Matrix.mulVec, Matrix.trace,
      Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, WernerStage7.transposeRight,
      WernerStage7.bellNumerator]
    ring
  have hs : T.trace.re - 2 * WernerStage7.bellNumerator T < 0 := by
    rw [← htrace]
    change (star s ⬝ᵥ ((WernerStage7.transposeRight ((A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ)).mulVec s)).re < 0
    rwa [WernerStage7.transposeRight_local_filter, WernerStage7.local_filter_quadratic, he]
  have ht : 0 < T.trace.re := by
    by_contra! hntrace
    have hz := psd_eq_zero_of_trace_re_eq_zero hT
      (le_antisymm hntrace (Complex.nonneg_iff.mp hT.trace_nonneg).1)
    simp [hz, WernerStage7.bellNumerator] at hs
  exact ⟨A, B, ht, by linarith⟩

open WernerStage8 (Index LocalFilter Q_dk Square bellNumerator krausBranch normalization
  rhoCopies transposeRight werner_Q_expectation wordIndex)

/-- A negative rank-two expectation gives a positive-trace Bell seed. -/
theorem seed_from_negative_Q_algebraic {d : ℕ} {α : ℝ} (hnorm : 0 < normalization d α)
    (k : ℕ) (hρ : (rhoCopies d k α).PosSemidef) (X : Square (Fin (d ^ k)))
    (hr : X.rank ≤ 2) (hQ : Q_dk d k α X < 0) :
    ∃ A B : LocalFilter d k, 0 < (krausBranch α A B).trace.re ∧
      (krausBranch α A B).trace.re / 2 < bellNumerator (krausBranch α A B) := by
  let Y := X.submatrix (wordIndex d k) (wordIndex d k)
  have hrY : Y.rank ≤ 2 := (Matrix.rank_submatrix_le _ _ _).trans hr
  have hn : (star (fun x : Index d k × Index d k => Y x.1 x.2) ⬝ᵥ
      ((transposeRight (rhoCopies d k α)).mulVec (fun x => Y x.1 x.2))).re < 0 := by
    rw [werner_Q_expectation d k α X, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hnorm) _) hQ
  exact seed_from_negative_rank_two_algebraic (rhoCopies d k α) hρ Y hrY hn

end WernerStage22
